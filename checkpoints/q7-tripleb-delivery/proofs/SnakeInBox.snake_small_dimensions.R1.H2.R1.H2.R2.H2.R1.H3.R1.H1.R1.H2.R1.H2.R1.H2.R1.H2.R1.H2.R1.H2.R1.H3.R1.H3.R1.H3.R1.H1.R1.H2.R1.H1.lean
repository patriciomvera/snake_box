import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1025fd3f8)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe6dc638a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdcdb224a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbfd782ee)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x128649276)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd5da4346)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x108e0a264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xeddd4254)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb6d66234)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1398c2)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11018f) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12789e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfcdf225c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xc758723e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13065927a)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239464869)) (.fork (leaf 0x12622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd259d338)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x105603262)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe9dcc252)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x138840)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10e18d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12e82c)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12c651278)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbbd702de)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x124e42274)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba354668c5)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xcad8e240)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c54869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x101147) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe7dc838e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7)) (.fork (leaf 0x1762744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf7de825a)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e80c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11e23445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd7da8248)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x109e0c416)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x111197) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12b826)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x122e3e272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17e2ec4f89b)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x114621440)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfe5f525e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x120810)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12a824)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb4d62234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11ee36270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1111a7) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfb5ef3dc)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d84a)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744688b) (leaf 0x142854))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdbdb024a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12266)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x126645274)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe5dc4250)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c668cb)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x134e6227c)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x102dfe3fa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe75c738c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12d8aa)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12964b276)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124818)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f821) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b414)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xee5d53a8)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb7d68236)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11518f) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722a452889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2043e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc7d8830e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123816)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19422825) (leaf 0x105e04406)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xeadce252)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11a804)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11de34270)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xfadee25c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d653278)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12589a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x20230440841)) (.fork (leaf 0x1c629451883) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1338b6)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x125643484)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16228448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214427811) (leaf 0x128820)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de39c678c7)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1368bc)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13466127c)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x103e003fe)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1298a2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2023e440879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13c8c8)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623c45883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x112a23)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf05d9256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb9d6c236)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a844)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc024e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3945a8a5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e22442)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xc9d8c240)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd55a3246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x132834)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xecdd2254)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb5d64234)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11fe38270)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe0dba372)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11d88a)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x13b846)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625449883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe65c5388)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x117e2826c)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x102dfe260)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c7250)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdcdb2362)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x20238460881)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10960b264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xee5d5254)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11b806)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12163b272)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe25bd24e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622a452889) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x13a26c4681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfcdf23e2)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc758730c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x130e5a27a)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239454869)) (.fork (leaf 0x14622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda19422825) (leaf 0x105e04262)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb355f2bc)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1388c0)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12e8ac)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12ce52278)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12581a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x133836)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x125643274)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be35c678c7)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xcb58f240)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x133e604be)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 7 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x107147) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x420740c815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x103e00260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x101153) (leaf 0x129822)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b452825) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf85e925a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e88c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13c848)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13623445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd85a9248)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10a60d264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12363f272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe35bf37c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114e2226a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfedf625e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x120890)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x132e5e27c)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd4da2246)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x107607262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12a8a4)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb5563234)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2d44e895)) (.fork (leaf 0x15229c52889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x111e1c268)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6604c)) (.fork (leaf 0x10f19b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf025c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11f88e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d8ca)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdbdb035e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10ce12422)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc7c881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x126e46274)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe65c5250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac668cb)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11762744c)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x122894)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1035ff260)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc8250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc738e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b3364)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x85)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf75e725a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1922a444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x124898)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x109e0c264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeedd63aa)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb8569236)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11462126a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc8589310)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13e84c)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x106605262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeb5cf252)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb4561234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11e635270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe05b924c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3345688d)) (.fork (leaf 0x1101a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11161b268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10815f) (leaf 0xfb5ef25c)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12de54278)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdb5af24a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10c611266)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbd5732e4)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1288a0)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x116e2626c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12222408809)) (.fork (leaf 0x14227c4d81f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x121812)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1346614c0)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe95cb252)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb255d2b8)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x143856))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf95eb25a)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12be50278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf0dda256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe3dc037e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11562326a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11620c05803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xca58d240)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1328b4)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xed5d3254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb6565234)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x139842)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12781e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13583a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6b056)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfc5f13e0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2744888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbf57723a)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe6dc6250)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11862926c)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4781f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1025fd260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5646b81b9125206d2768c48f1da20af44664f1385a2237c3b387609cb323743a18e590e8d3c46134826f1cf13c3e6ab8d669d933b245d54f0d9d922ea2785cec9174d3c267648ba49e0f3b245d14e9d9d3a2b0a782ce9d15813c0e74e8abe9e033a7455e4eff9d3a2aea754cea915693bf67548ab29df73aa45584ef99d522aba77bcea915593a6e74d8a969deb3a6c54a4ef39d362a4a778ce9b15213bbe74d8a8e9ddb3afc5434eeb9d4e28ba774cea714593b9e7538a2a9dcb3a9c5144ee39d662832756cead13f93b8675689fa9d5f3abc4f74ea39d5e27b275cc9df1d723a8c4e84edf9d72273276ec8cb094d3b6e465845e9db3231c2274ed7918e113276ac8c708953b4e46482069da3124424788cd008202da767c51f0a4223b2766ce7f090e1c8c23f4ecb81b6233a764cb9f1d062e82763ca990a962a6a762c5d70bb2176c2ee8e7b0e221c4c4764ec382f2234a760c7d70fb239da6c8c8db049236441284e9f91a216144a985829d33128c46f4e9b95163a045464ea995522aac752c12d11a53a8654c892315353a7655b8e8915713aae26488d89d7b29dc53a8a49123a292a75bca5f0186298275fcebf14e2297c5308eb11d7e3ad47538a711d6e287c5178a411d7e3a9c7598a711d6e29cc52b8a591492292c51e8a2d1d7a2872758ca33123628d275bca6114be28544888a169d7f3afc75b8ea714623ad45118eb114263ab45018eab1d3a3a847528ea91d363a646b28d6313253a6674c89a09d373a6c4d74ea99d5226e2752cea5138d3a8675089d69d3b3a744f34eab9d5627d275bcea71d6a3acc7568eaf148a291c5198a35145e287c5108a15142e283c4fe89ef1d6e3a8c74f89cf13a2272c4df8e0313793ade4ef89d913b6033c75b4ebf9d4e3ad47598a5b14ba29245258ebb148228bc5108ebd941a28144868a069d77292c5248a33122e28d275cceb9137639f44de4eb99d3e26fa75bc4fd119d3a9e5128e87144d3ad67598eb114213ace7598eb51d4e3a8c74f89e113c6276c4e789d1139626fc70089bc9d6b3abc4f84eb39d5a27fa758ceb11d5e3aac4f94eb19d5a2802757c9e91d0a27aa756c9f71cfe27e2755ce9d1d4e279274ecea11d3a2752750cea51d422712752cea91d4a26da754cea91d56358c6b089909d573a644cf4ea99d3626b2753ce9d1d46274a74ecea11d3a270a750cea51d4226d2752cea51d4e35846af898e9d4f3a644ce4ea59d3626aa751ce9d1d3e270274ecea11d3a26ca750cea11d46357c6ae898c9d473a644cd4ea19d3626a274fce9d13623a7c7508d5b1ab22622750ce99132d3a7e74d89a49d3b3a7474f8d5d1ab6262a74fce9913313a764d38e9b9192268a74cc8c513293a5e004895100153a56004894f00153a4e004894d00153a46004894b00153a3e004894500153a36004893500153a2e00288fd000d3a2600288fb000d3a1e00288f9000d3a1600288f7000d3a0e00088f500053a0600088f3000539fe00088f1000539f600088ef000539ee46588c711d139e646488c511cd39de46388cb11c939d646288c911c539ce00588c3001139c600588c1001139be00588bf001139b600588bd001139ae00588bb001139a645b800a9ccf216c0054e6590b2002a731c857001539863dd800a9cbf1ee40054e5d8ce6001a72dc671000d396633780069caf19b40034e558cd6001a729c6430005394632080029c9f18fc0014e4d8c7a000a725c63b0005392631b800a9c8f18d40054e458c66002a721c56d000d39062b580069c7f15a40034e3d8ace001a71dc565000d38e62b180069c6f15840034e358abe001a719c55d000d38c62ad80069c5f14dc0014e2d8a6a000a715c4b9000d38a625b80069c4f12d40034e258966001a711c4b1000d388625780069c3f12b40034e1d8956001a70dc47d0005386623c80069c2f11dc0034e1588ea001a709c473000d384623880069c1f11bc0034e0d88da001a705c46b000d382623480069c0f119c0034e05885a000a701c42b0005380621480029bff001c21380049bfb001c21280049bf7001c21180049bf3001c21080049bef001c20f80049beb001c20e80049be7000c20d80009be3000c20c80009bdf000c20b80009bdb000c20a80009bd7000c20980009bd3000c20880009bcf10340044de5881600226f1c3fb001137861d580089bbf0b740044ddd85b600226edc2d90011376610b80049baf08540024dd5842600126e9c2110009374610780049b9f08340024dcd83da00026e5c1eb000137260f480009b8f079c0004dc583c600226e1c1e1001137060ef80089b7f04e40024dbd826e00126ddc135000936e609980049b6f04c40024db5825e00126d9c10d000136c604980049b5f02440024dad811e00126d5c08d000936a604580049b4f02240024da5810e00126d1c0850009368603b80009b3f01d40004d9d80e600026cdc0710001366603780009b2f01ac0024d9580d200126c9c0670009364603280049b1f018c0024d8d80c200126c5c05f0009362602e80049b0f016c0024d8580b200126c1c0270001360601280009aff008c0004d7d804200026bdc01f000135e6002801d000d35de002801b000d35d60028019000d35ce0028017000d35c60028015000d35be0028013000d35b60008011000535ae000800f000535a6000800d0005) (ReplayFast.packedGroup 6 0x3a9e16582cd119e3ad625085089d67236c7078e170d613afe1738387063d3ba673e842e9dd7236c33d88350d753a6e46a85ad12da16a2754c5430b493a7646b85510bb21732750c7230e3e39da833d0671d423a747548ef5154e3a6c7758ee91d7e3acc75a8ea7150e29d45448a331d763adc51a8a3314ee29d45028a07015213744664eb7941a288475b8a35146629dc53a8a15142e030427988ce9d6f28bc50e8a2d1486295c75b8a6c9dd33ba451e8eed1d7a294a775ceed1d7a3bac52b8a6f1d7e2a22750cac5159d419e5718ae120ce2b447508ad2a0cf3bd45518efd1e0a3abe5628acc9deb3bd47578ead14de419c7758a589d5f2a147568a6914be29845418a77123e29d2756d06714aa294c75d90699dce28e2833cee71dd228fa773cee720ce41a47568eaf20ca3ae2834d0591415419e8288a1aa0cb419446789d908ba276a832c9d91ffe276a831cb911d1a2e4a830cbcb1d162f3282fcbd920be2f641148bdaa0bf236c33f8bda9f0f3e1c4678c9905a2326a7c3cc991f0e326a82eccfb1fe233f27f0cfe11a4e0f946924fe19fc22382771cd471d2a352282dcd4f1d2e3542775cee914863bac8288eb5143d3ba6774905b20b23b8a82dd0511439416650288d51ece281a82bc8df177a19a45df5055835e235a829c5490b49414650a8f77142d413e53a8a77209b14bc2948e7aa097302c60f8c211822304c602894117f9412621b84e8a08f39ec7438e78a08b10f42c350438c9e1aea820c7950f1e23b281fc3e510be0f7281ec5db0bb23d0a819ce83044240ca81dc6ed0dce395481cc4591cf540ae37d902aa06f20ec4105035909a20c4412503383ea07ba818c82712fa2082817c5ab11a940b666e836119bd40ae3808e7aa05320dc4125027897a10dc21750258cf620d441250238df2236a810d01b0bce3e2a80fc74111b940762d188d4a03717ac2f78f42a0330a0413d8e78a02f0f64470501591c2226c3e88866a0271f243e58e76a0231604468500f8cf60af446d500d8a2e39ea805c8db04a23644193831f1bb236e473c50098c16182430788cd11a200f405c5007807a2342802c129035d400e344868f1ced400604d88ce9fff015c4694ffd86a20d4c73c4ffb85fa0bec73a4ff99f0e233a7fbc74311b93fd646c86010a0217ea7f9c8350d0220827f8c395107e236a7f7c353022e0c8a7f6c353022e0c927f5c349124e0d0a7f4c8d70246070c0d84fe79692071c5a54fe58a6214cc4764fe3890a13a26bfc5950b2223b26bec5930b3223b26bdc02b005a35ec46888cd11b2184425f85fa9af7233c01688d1005623346c68d7b1afa234c6bf8fbb01c2235c46c86250c2218027f0cd251a4e21fc46e4fdf8c2217ea7eec7750ee239ea7edc92502fd3f66401880511d93f5e3ad88de9fab1f543e98e769fa72bfc5894fd18f561e027e7c4950b9d3f36332876112c21d6a7e5c0df119d3f263a588dc9f8f1d844b1875e9c5323347148e2509cd3f164698f8f124e3d227e1cf8b0d693f062a085389f7f343c7488d109f7b337466f8807101239ea7ddc8cf1f7307540704fb781c2233a7dace7b0c9e1d2a74cc8cf121e036a7bbcf771d32233a7d4cc3518953eb66528e8f194d3e566988f949f3f174c46b4d7f805a234401588cd1afa35ec6bf8d8f1b1a3e7c7d68fa89f670ea41054fa991a6234446688cf01b6077446c86111ef53e8e7d18d3a9f2b3e8c69c4f878f6a237a729ce531f0d3e7646886111f5f23442c08e390afd3e9e7d388da9f5b3eb446c8611097e18a43024f9f805a23440178f9f1f5e00ac6c78d7f1af623647ce8f949f3f3ebc6c78d7f1af63e7c7d44fb18cb61d7a7d7c8cf01aa363c6bf8d7b11a63e3c4938f489f5b234c7c789271e913eae66e835519bd3ea6469839d1e913e9e36186cd0d693e9646d86b312f21ac27d1cd351d2634da7d0c94305613e7e015802d11b23e7646888cd0c2212fc31485fc9f3720f433d88229f231cc47c84f9991b61bd442086b49f133e244664f979d4a06a47b04f9591b619ec41e8f4910aa208a7c9c8df0f4a1d7a7c8c72f1ced3e3e0c188d29f1b38a471d8e7a9f171bcc37a88ec9ee33dc446d4f8989d225942734f879c5a39da7c2c891113223b27c1c8df0ebe26043ac4f81969207045a54f7f82560e740c24f7d8dca25e43714f7b8c022362796cf2d11b93de633d88229eef020c46b84a511bd3dd646886111ed93dce1eb88e09ee319dc7b7c6490d653db64688443107a15fa7b5c21f043239d27b4ce7b1e86196c3754f67892223727b2c31f064e36e41a88e789ec7234c095839d1d853c9e1158f269ec3235c44f85ca9ebf04ac19f4f5d91c23d6e43e88689eb3235c08f81b89eaf162c2c88f2a9eab3a0429f85389ea7237c33287569ea31d7c4bb875c9e9f067c46b4f4d8e8225fc3a14f4b91be1da444987589e9305f44694f478bca3d0a7a2c6e712ea1baa7a1c6f70de239ea7a0c69110a21b8a79fc8db08821bdc35b4f3d89da233279dc2f11e730fc41e94f378f421e9c4764f3587ea22ac46b4f2b8ece3caa799c7870f0623b2798c2bd05563cbe14182851ce93cb672c87471e571dac73d4f2989de2332793c2231ce93c9646b83f11e4702040d74f2187e20fcc2e74f1f8922123c46680bf1e3b039478dc0e71cf13c66447887d07b53c5e38b871b1ced)) (q (ReplayFast.packedGroup 6 0x3c0a82fcf0720be41845d89057178141868308bcea0bf417c5ee4ec997023b22786cb7f1e193c2e5be8f0aa0c72de47844f07a3763c1c8318b77213e2e1a831d063172946ee5b091b9969a46de59b91b5964246ce58891b195fa3bbe5748ef7a35e2b5277fca7b20a146be82e91af1dfe3bdc54e8a791ddd46be5628ac6a0bb298c771ca3714993b964e58ee4a0b727247724f0f9e1e416c7718d4ca0b7416c6aa4f0f9e1e41747718d4aa0bb416c6a94fbf9f7e343482e8d029f7f3efc68b5065a0ca342c82e8d00a0cb3efc68a4edf9dbe342482e8cfe9dbf3efc6894ea39d463e1c6514ea39f5a32ba770cee11f0e3282770cfad1959416682c8f87193941667d68ca89de33bc482c9057179141668308bd69de3417c5f24ef99df23bc482b8bc69de341845ea4ef9a0be2f8a77dcefb1df2415c5e24ef9a0c22f4a77dd05f17c13c0e7818efb20ae2f0a77dd06117a13c0e82f8bde9d933b24781909f171d3c0e8318b9c9e1b3c34781909f17193c0e8318b9a9e173c2c781909f17153c0e8318b989e133c24781909f17113c0e8318b969e033c047818ef315423bea780cac5159541468288f011df23bc454f5051958a2b22772cee520a241647708ea31dbe41928d6c445216e23328d5cc8f057e32328d4c7b111bd410e2eb88db0bb617742ec8e7b2082410a8d3c8db119a00f405c80b7048e242c80c51a59d02051c092810ea3473a0c34386630c89468673f848108fd3fe641e8f78a33f467c1688ff8a33f1ddc157519d9d020b94089810ea33739fc04b808100f1466684788d8a04f39f48134fc19d023f028cbce8303ea0b8c0f751958f4a1ec43d7900105613a5e74b88b89fc723342618fe2a327226c44f88a11ebe235a8c8c4051045463e75d862a9e9f226c47088a9114e3d3c1e94f3b9e7623828c6c3971d220d5c13983ac9d9b134c766518b919a13ac4ae8f28a31323542d6895f0b55461e74483530242061c08b813aa30b23841ed894307ad3a6674c8fcaa30717f446c51819d0e02528bfc3db11c145f61e988e0a2f70f7447051798ba2235a8bbc5cd11ad45d62d488d4a2e7169c46a51718b5a23528b7c5cf11ad3a367468638a2db161c468516b9d0619128b4ce9110b93a4e74988aea2cf3a2c33a51659d2a10228b1c0bb1199458627488cca2bf139c466515d89d623328adc5ff11b145662fd88d8a2af3a1c25d51558e9223728a9c75f11bd45463ac88dea29f1d8446f514d8e8a237276ecf771db9452e74181eea2931d1c46e51479d0a11ea8a2ce8f0f79450e35d88daa2831ae446d513f9d02043a89ece7f00f144ee05f88cca27302dc46651378172233289ac0bd119944ce12488daa26339f4014512f82fe234a896c24711b544ae74883aca25305ec469512782de2342892c16911a1448e742806ca2430594468511f82d6234288ec16d11a1446e75288cb0aa944667408538a22f06cc46b5115836a235a889c1b111ad444674681e4a21f06dc46b510d84a2236a885c24f11b5442612588daa20f15f446851058b0a2342881c6b111b544062bf88d0a1ff1acc46d50fd9d2a22d287dc6b711b543e63ae88dea1ef1d5c46f50f590d62382879c86f11c143c674b88b8a1df219c47050ed8c022362875c5a511a943a643688e0a1cf21a447050e581b2233a871c0d7119d43861ea88e0a1bf14344674f519ea2237a86ece7f08fd436e28888cea1b3142446750d78a1e233a86ac50b119d434630188d8a1a717f446c4eb18bf22362834ce97081d3ab61ab835b11d542de020803f11b611244684ef39de642dc53f8a8114ee29d475e8ead216e29fc75e8a7514ee2a0428c8a6114ca293c8348a331d5628d2756c8cd01da297c5328a4f20d228cc0518a34a16f42dc7568a6114be3ac47568a5f21a642dc868906914a228dc772905120b23b8475190651dbe272448189caa1a73ab452f90b7119a292c52790d120d13ac65248a4f1d6241a2868ca33013a28d27eecc651fba319a867c5fb11b143360b388d0a197029c0528e74a1930b0c3c282aca18f165c79550c591a6051c0928ec2a187233c0ea804f01ad3dfe1758e749b2f365c6c58f7ea183037446750bf919a026c07580b8a17b365473c50bb904e25ec40f5065a0ca2772756cead14d13f867f08d2aa1733f8469450b79d5a29aa82cd059141141468288a18a16b237432a87990e8542ce46a848d215d42c635a88daa15f23542ed85a8a15b237415e82c311b619543a550ab982209c460950a99692177c5a550a791aa17642a285aca14b31943b68c66a147236c1248dd5049542867458e78a13f2e1475d8b82a13b2d5c5ac8b4916962cf44998b34a137304437c8c12a133172c46b509785522454159509591c2206c4345093849a236a848c8cd016e244c05a508f89a217e2846c6090bf5422e0958346a113236c12889010499421e79783dea10b235c0db9055068e369c7fe4fff9ffe11744675083906e40c2840c8db091a1e6483fcf43208639ea83ec18111a541ee75d862111a6233c1d180551d8541e609388d2a0ef21dc43988eca0eb121c46e5073855e24ec15450718ed21d94476506f8e321c7479ccf3911c141b60fb8351064541ae46680bf120202ea7b0c8d709423d8275cc39f02820dfa776c68508761aca75bc8b108a13aee46c8ebb03ba234a75dc629119d) (q (ReplayFast.packedGroup 6 0x4aba995c8d10a8a163c882532991ba488446281faa64f218441053259e0a3bca991cb1f164d4c8607388cea63f1f5c98a531d9692178c5a5531ba2de38d484c4e9790a63a5a98cc83d10414c5e7e48e271fed4c56324916aa6270e944695311a4424a42987d113068e0d3c7fe834d037e23aa986c231045a39d28c0c07f23014c2e37389730dd14c2622c86e6a60f236c220884925594c1629f8e76a60701248945301999a3eac8fd8cd519ca4af2969d2d311bd4bfe6469229191d4bf65d69221175d4aee1a792baa5f7453c71090f6a5f319543f652f7969217b45a54f61913e12847b08e3522dd4b962eb92e4a5eb39ec83f864f25e7255c8a0527391ae17649394eeb91b6195477552f19ece123c89c52ef94ee29d408081071cf138f671e902ea5db404c81252eb873223aa974ce7b1e564b9e32d8762a5cb177447652e398ba31ca970c07b22794b7e6398c84a5bb0b2c46752db9cfe39d296cc05324814b5e7078e0721a94b5646f865b229e396c37652d3a59a4b4679590f8a59f3d0c73d865b0dd94b3646f896309324a7a965d1011c224412964c831107623b2963ccc5258b335467252c38596425a960c66710a21bb295fcd05074a341a95ed1c9238e3e8c8e58f051f2a3bca95dc34d11d54ae67068e1721a94ade330864b0f9245aa95ac5db1cf54ace157893d05554ac65938b3ca55f236c220883d255b42c44b890faa557121c86e52a98bb645ba953c8db1e8639ec3288eea9c6338c48c452a58a8a43aa951c34d07320d1a950c5db093245ba94fc8df1e5639ec32d914ea53b120c86e529b888242c494cce1920214a5e21a8ee89d9f20e476752959c8638dc8bc52938caa4a4687f8e1322853ed646e8f2d1e5612347da528f9e5639ec3279154a51b0e2475c528b91ba19544468ff6a51323343cb8443119a123c3099160a50f121c8b95285911e2372712d0eb1c4a40ba928d25111ad42d646e888d21694a0e04f80a11ce94a0691088dca4ff36bc6d69134a4fb21344168828a4f70bfc18b917aa4f3236c1c6803d2265445688b8925222949de04f80a1246949d60cf819d244d49ce2a89178a4e3214c878526f9dd23b02936ce651cce208a935c84d105e20a2893c8d1224a2484893526982160424475526788723ba2932c1431ce9498e21d8ee8a4c30b941718e74a4bf1f6c17c88e0a4bb049c89f525ba21224dc88552599cf63d0c32e86eca4af151c8b952558f861f1473b52538c12181283fd07f11b538ae46e848d22ea38ac8a45251892a176c927cf9f12de45ba8d1c7c3234549363ff88011cf5492e0a08fdf11a1492675d915a9fb7234c7ed8f48a48f20dc4155245844a028491651a38c9a468a7bfc2e91efd490e0e781d711d5490601880a1027e44c291fc19f033a39d291ecebb1d6148ee30f860722b548e60e6915aa46f049489f523585ee0bd473a5233a24224ac8665231830e062c73c522f907a40c2916c033029244c2915c4cb21b948a63cc88dca44f08cc11a8e74a44b1f343e78e76a44719848b5522183f2195c46d521f91ba1e147fb521d8e1e09c446d4edf99c23b7a90dccbf19a5486665f8ccea0b332d46489058a42f31ac63e51bda37a316a90acc3f18b5484e61f8c54a423305c616505fa0be3002907cbed180141865f68c06a0c7418c830520d969e2d8a8d9cb4f16d146ee8d88b389e0f2c8c59c4f0396462cfa777ceef162546be8d78af09e132b5c57851bfa35e2baa8e2cad715d5470e8e191c518fd470e8e091c318d947068de91c118ad46f68de91bf188146f684f91bd185d427e82b909f1831415e82f90571805417e82f8f091e063c1c5da505fa0be2fba784d1b91e1246ec5bd51b9a36e46e45b251b7a36a46dc5a851b5a36246d459d51b1a36246cc59251b19dde46c458a4eef9dee3bbc5804ef7a35e3bdc57651af9dfe46bc56c508d91b2050484688d09ad335ac6b48e7d00a23dac014520ba3520b52823c2810dfe1c2413d90469f2f3ddc75d8f969d2b185474a8795108e222c45a52098f6e1192903c8ad0ab1481645684a8a40722cc3174fe1916617d2771c8b30aad417645984609dcf101c0fe4ef59dea3b9a828cef514ca414482e8a7c9dff3bd477f8ee314cd3efe7df8fe0a39b3efc8e651c9a3924732900ccdb19d547fe66c8ceaa3fb336c67451fb99b233a28fcccbb199547de65d8cc8a3eb322475151f398c631e28f8cc6118f147be6318c76a3db318463b51eb986a31328f4cc371895479e6068c22a3cb303c61151e3981a30928f0cc0f1849477e7788bf89d932dbc76451dd96e23b228edcb4716b547665a28b5aa3af2d1c5ae51d596362cba833d0671619474e8338b0a9dcf299477f4ef59dea3b9c51d4ef5946e2942787cd3f1e1d3bce69e8f0e9dfb34fc6a14f059a7a350a8e8d1d115e93abe8e88af2a0cf47448338af69e033c0456d51d1a3a23abc7828efd1de63bd455251d19e022b7a8e7cf0115b93c3e6a08f0e9f4734cc7d14fe19a463f828e6cd211fc142e668f90b8a397347485c4fbf99f23efa8e4ccf71f7d419667a9064a38f33cc8324edf99e23b7a7c3ccef1dbd3a8e64b8ea29dc332547704fad99263eb47c38c9e9f5b3eb465551c598d2470e62991c1987a46fe61591bd982a427e5ff9057a0be2faa778cbbb1de13be65dc8ef89df72edc77d50619766) (ReplayFast.packedGroup 6 0x221c87e5453a7964b7e62e92df1dc15146809864d22d5513e4269070a89b3ebc7a1544b9826304413f9449a136236aa23cc111282304a90bd2171d8d511626a84d31fa9510e3ea881ea8831eac3c487809e83199c7a0543f91b23ac44b390eca87b03b429488cca50b4a1446a543b86a6048c9965439893e4a729d9d3b3119950de78b92aaa86b08a433f88daa8674aec07f81051ff950c646b8b33215250be59e8b52a7372344221939aa7af233452593d6a85b32148e58ee12857471c963d3cb258d3e067f38f8111d5460678e9180a8530cfc6e98346a84f235430990a6a84b1ca43968e76a8471cb424f90dca0f741e483d4ead81d203ac7568f1c9c430e14710509d96b242745998b3ca63b10dc7745343a6864c7473d542196924edc5a5541f870e236aa0ec1190a962342a0dc097013239d2a0cc87d11b9505e6398ce5190a33547709415a7963312a09c60d108643f2a08c48b1cf5503e1ce833ea81b0e741a3540b89aa134c73b5409a1c6244c87254079eee43da92ec14724b9501646c84d527e5500e79588dea8032354089811511a2182487553ff913e21c29fecfdf11b14fce9f988d8a7f7188484c53f980963a629fbc60b091e45829face851cf14fce30491589d7f21f443853eba7d6234a910c64924423afc46d53f18cca45aa88bc8d7221e243c88b512f91a644bc483907ca643135c99093b2a7df20f441553ed8cbe3f5a9f5c04927d3075476153e78f82226c4385321898e134499088cca7cb2334304860f11a200dc89b53e391a2046488f53e18c12183c89253df9d9636948714e5b97fa306c60e909b17d2483a948d1432522396c73d53dd91c20fe446f872b21d136ae89c8dab226d403628a900ca7b703a407588eaa7b323442a4883722014e2666691fb23923e8c66a8ce5238e472c7ca9388a7af3bd477f937b14bd498e267845b24c54f564698121030e44ba9e9ce891cf541663c9879f11d947d646e887d26d94dae46e936b22994d3646c84c7219d4afe95f934c9e033b9457388d311a22b4c99a8f0115de2c0a980d2bf26014af695f92bca35746ac8fa4ec79d8e46ac82c4edfa57e3b7a7c3d2bf1f0d3eb68d58faca39f3b948e75063a5fa418a77dd2fd1df546de77292ff236e2da277cd2fd1df1477e97e91de9d5f3b9475753d19dca3c028d7d2ff1dca46ba8e8cee523a1415e77292fd25fe415a82fd2ff1dca4bf482f51bb9dca4bfc8dd51b59dca4bfc8da51c1a5fe4bf477291c0a13f4bfc77292fd213e30b28dfd2ff1dca46fa8dccee525fe46e29e7d2ff1dca46dc5b14eef9dca4bfc7774ef79dca4bfc77b4eff9dca4bfc77f4ef59dca4bfc77a51b19dca4bfc8d88b3ea3ab474c8ea51bd9dca4bf497f91bca3934afc8e44fbfa57e3efa8e6d2bf2399419695f9064a38f4afc8e351f99d8e47e28fbcec723ed3b868d58ee09d4746ac6458ea2a79b3b1c65b53cb9d8e32e29e4c4c3098a39da9e3c79f21f94f1691088dca7870fdc1cd82cf03b2100c83453c18986131476053bf825244fa9dec12b221d4ebe46e8e77275e19247fb53bba13a2c7459353b9905a20cc47653b78be217b473d53b591aa176c74d53b3a26a23fc8b153158cc64c529d8d14d12e245229d7c7250e4e39da9d6c39d024e3b0a9a8c87926a14eae467809b21814ea6894892d1f1d4e9e608904718254e9646d803324b53d9e7b388d4a74708841138e74a74312647eb539f94ee146453a539d91a210dc9cdc61322014e6666e938319bd4e5e97f8ee515ce3bba9cac7a50f014e4e095907ca72342ac6028be717e14e3e57c93350b2623429c6d2bf19ae4d2c90091cd238e419e7d191cb1f2a4e229c3c6770cfa39da99dc67b1049474e77291d326762b9482d938720cd4cee7579066a0b74cd45684ec79962497c6594ee595322a6c7728ec711a93b9608c88d0a57f4afc46952ffa5fe3b948d6905aa5ff234497f8ee526762334223905aa5ff236c82d80431dc94bf697e88dca35746ac97f88daa7174d6c46653899a8a3c3a9c3cf0123a14a3e94788dca70b133424d90dca707204c4088e7aa7030e941ce8822a6ff22743e88870a6fb0e941ce8828a6f729dc0768a749c37386c7018e76a6f339dc7ea85531ea94c4646d878526214a8695088d6a6ef234473b853f25954dd60189130a6e714fc88053719c06380486c536f91c2227c87452a991ae1254954536d91ba48842478ff6a6d725747e45369a6c6256c92b50df919e145424a90dea6cf35ec0239130a6cb0e741bf525791aa176492b536391aa17642a3902ea6c3199c3fd535fa162395c87f4e3ba1d638ec8ba52a591aa184c952535d840a452a9adc79d11b94d6601a9130a6af385c709915ea6ab177c75e5353890e43aa97ac8db1e864bd29a8c7c121e94bce9799142a60f236c37b9306a69f0fc41ef52e180fa4b82710c38111d53a5e44c8e96a5ab43dc96a914f1c4239ea9a6ccd724024af49a5cfab19c94d26323916aa68f3344671534595f2065c57d5343969217845a55341a44e33b299fcae72389414646a85db091a3af646a917312d645d27e7c8d71e8640f47e74ef59dea3af4828533d861e0d1a99dd05b216e3b9299ccbf118094cde57c858f15f54cd657c818f15f54cce4688e79246200dc8935331a28a23b2997c3f907e243a2996c34312720d1a94cc4412532)))) (q (q (ReplayFast.packedGroup 6 0x43ac7c69174a46f044c91b556591ba193caa153bb91ae2cd45a093baa73f23849cf917caac748a446d55619b2639e2a62cc6f2989557e15e954eaabb505466a555b8d0e1a3473b5265828a4992aacd20d20c5555e8d6804311a155565a481c31695554e158893f055d5546165809b0559553e165809b05615536aa488cf14c24dec77b516b9cee50948b5554ba0064c2a9ebc28705513bfeaa48eff27ad55265198eab1469551e5948b3d2a1955169e68c08aa8723743cb848f203d50b6639942caa831a043428e76a73f251c80b4eff9dfe3bd49cf8a60aa7f23743c28fc8aa7b051c0a48f2eaa770b1415c82ac9b1b36346ca90929de30adc778553991b2182c867553798224064609504b983e412c6088c132a1e2fc437f94212a6b3c2c5a98b66aa6730449e98c12a98b519466054b9a15e52e2786c113063d54b646e848f2a593c2ea738f0a9d8f539c7634ec9a9ce476c5a18ec916ae477c5b591e71e1a3ea49e691ed181251bc60f91fb1866531495e5063a9ce418aa98d4e71e194776a7391dcaa5f539c7645057a9ce415a82fd4e720bd427ea73909eaa5b237443e8ff6a8831304a20552b84e24422883cd7f220d54a67bf838706fd549e8ba90eb22be38247c654c991aa123ca645525814e013c8984d9d9b3a368482a552382560d2a963c8e110fa1c6487a51e997e2302c82591e1186647a462391ed18ba51bc63991fb29124b1c95e4f5b91c21c847ad5521897e182c302551f8f96520a991cb57213a42a4991551d8f96420aa8dc8d5207a4622a8cc8db1e8641fc22092ac9c4f389c39e87392521545e7f887df24be0c7a9dbd3b711a9545646f88a7093e5332a89caf90b2e2beaa88c8df0cb61d9c7e352f7a5ee2352a87cc110e12304aa86cb55163a3c1aa2dd2cb28b64412a85c32d19994f9e43c93e6aa1345b44ab9104aa0f0c7ca0ed41d11a954166fc8dfd251d540e6d68e78aa03071c8875411a8222372a7fce8b1cf553f68389144a95f237c79594af09323d42a7dcdb9064d5046a088f2ca9f352a487554b191ba1d9ca5854f78256503aa7ad31310a23d7aa34c07f28d1468624991a0a9e7154c88c54f19fd6234aa77c3a31ebd53b6466852d087e457aa75c8d7112a53a62ee9176a9cf2dd4a548b72a3a347445738aeea9cb33741aa8cdea4cf131493354e391aa21f4247941d0c1643aaa70c51d0a4639eaa6fc4bf119d5376330845b1ced536e100914aa9b3234430493d8a9af236c1c381f522655356a5a82050dc53d7e1f88f5ea9a7132c2678e76a9a306340c488eaa1bb121486e54cf91da17744429174a99b237c87b897f22a1532e46a887d1d79532646a887d0c2652326c3cd871b2644a2a63c5770af243aaa62cc4719ca530e62e8cd518e65224a0a54c195a63c244688b03160a4cd457291c4a97f1fe466654bda2924ec4a5dc2bf11b552e671d8e7aa96f31bc63890a518a2484aa5ac66911bd52ce33388dea963194c9b554af91be3cac73d865f229d3bc615d88eaa387338c8324ee58c423ac28ebc8831d25476e8ed91d716922d2c5a08b3512662cca97fc7850e421e02711c8d510f638928aed15d1c4645828fcc4cb099e3b0277dceab22b14dce22d930aa61f4c3c46b5375a6ea234473e91311cee42dc9b953cb864644748668d8f1ff946ae8d593ca9d473a8c9e551f79d4647da785cf0b1df53abe7578b06a3a3474458453cba79647e297ed3cb198d3eb67d68c6b19053b1e76392fd25fe3b948e14ef99df24bf47788bfaa95b3be45fb53cd9df22fd27d6cfad27993b866438ee0a957237c45583f911ad52a6a5488d50c36073446654a991a2185c46a52818c124562a28cdf128a150de6f794369be737cc3eb9003250245aa8c0cd77230138ae71588d4a94f1c8475f548f8f2e523aa3ed47d11a951ee38c947aa443193491053e58c164f929eec3f127b94c5633b9314a75b051c9d65369a6d223527b0cf6111ad4c7e340931ea56f1a0495b54a5870e3fc4818523ba4762362915c487245548b6115922c9ddb3bb446d508b87e2422a9bccdf326f151b6027946ca7a71bfc80c870927a54976179925ca7634ec446e53a9a752234a74bc7ad1d2d4ab695688da9bb337446ec8340a94714fc88c525ba4b6236a8d1c71f23454e3e9c78afa9e13473c78454a1919e01fc860549f8d2a1a4c73b535f907a4d7aa4ec655106a43faa4dc7af119d526643e90e8a92f227c874549585e639d2a49d14b1ce9523e247948ea92310fc8a0548f8caa22343a6548d8a7e43aa7e3cfc711bd522e32a88daa6a3238438c889b26a1514ea298cc4a91332147704f5d91c21f647ae5487871e0d34193536fa6de2382a26d44d25594dbe38c887d26dd521646f8719113e43e2a3fc71928fd520e2a19118a903222c87e547f9d8251eaa3ec53b0bb245c2a3dc87d27fd51e69bc8e76a8ef0bb41778e74a8eb10c47745473890e508aa38c2cb05694de66f78deb26f13aae0518eab11993f2e46790c1120e3f2aa37d1ab23ed51b604c813f26e951ae77b8eef1fa64cd45725469919e43044848fb6a48f1efc4289246a8cf31bca32d3cd19023eb2a31c61122b1518657c819915f5517e0788519119d445688a88d6a8bb188430250c795f22bec99b90c6a8b7390473d54599aee35d453b8a7525de03c4466939f119d515e31088cea8ab) (q (ReplayFast.packedGroup 6 0x438a9fac1c327e95a5e5a48b4b284207140e190a09b37366c89c5695a91250549c65667904e599cb3856938d1659c2847c621211d44960c49124ad234bf466a4edb9ffe3b6ab47d68f200659c2b47c4c321ba16cc8ad568d98221c0c609520daca24832b45c323128e0c72b44cc111826543cadd568799aa3b84a0a55dfabbe458272dc8d315ce4cd48da566595a623444698ae7266a5992a23d5b1288e396ab42cc052cd95a0eb40809b28ad5a067558eb0aadb4f34ab6567f820650cab3ecc7328de5224a0a9388acf72daca9856798c16456ab3bc8db007a57f2b3ad013104d59ce58195acacd359a489956719046260c40f5385890e4e12b37d4352bf959b660d95b0acd73a24a70566984ae44b2b33d4351fe257f2b2fcb532cbd59968e28fd2acc74f34785956cacc342dc01e90feab931e5cae4565f980a2d9c7858bf0ac6758cc66f565d998251946378c591886596ead89537183559668f98c7328de52249625643983e47b4ad5946f188e47ec62e9642acaf3f4c5945655a176545c41156538fd21f9c7fb56519fa63c1ab27cff11045436e24a90daa64b4c94b26cf872c9742e47ca5649a41a418c90795332421591e62c9645983656c46215643a82e4af2b20ce8b209d58dea0a8d1b2c6d58fe6218cc118b2519ab1ec87910e158ee5b38f0aac733f4c5948b3ca127236c01d826f212558de66a8ce52c6b471c833510b81f623aa886c8db221a241488551b9a372418a962d1fb282a4b1495e563386d20dac73c55c99e865722b18c7bf10a24092b17cf2b259e39ec7a189730c9e459ab16c39d11a558ae26887ab2c2d44960e49124ac53154ca41522d809e02649165627a9a639dc22d8ee8ac4b1f4c98a55c3a2ea45cca5495c2ac17195441a960aac47074c7655621a8da3cbab0fc53b0a9e4462b0ec19d246d40862a28609220a38fc8c4501ba0364082b0dd05d08a54dfe43e937e9ad300cc6b456198c122352b0bc7850d061e02b0ac88b110a23b2b09cf2f055142b615e8835111a42d485684872a82389ab08ce7724571274915560f8a865502b06c7d111363afab05c5470fd958269079210ac0f19249f85605a202386c87556038c2a43f2b00ce7708764402affc76b276157f646d82bd226557ee32987eca813502446755f991c221f487355f78d0620aaafacf1d1d3157ce8018f46abe30e74469505391aa223482955ef9692559c5a555eda352454aaf5ce1522bd4a9646a8613254a38ae7158e7aa31710f428b918aabd319649a453ef8cf64fba7d7c8d1088620f47d75589864e0c8c9429588abcf195480f53a191be1dac9d055e591aa2234af1c54921d557868f6946eabbf383c79e55dd858e0adc15655db891e3aa64468ea8abb34d6c3c482aaabaf1e248b055d5893e4372ae9cf430d79565e25f84c72b2d57469ad87890559488e3269222a38747eca0a91c2ab9f4194833528b891e4a2aae6d46f23f5572eab38e78a1bf20d433d882aa7cf1c649f350f18f6643c284fc715213d470e66a8cc119ca33448e19066a1b737f46fd900d21b6256486f547588ae51d473b55c9a55a10fc83f55c79d0e39eaacfc81d21cd51063459440ab4b569473d4d7b9af6567a82fd05f24215716704915eab87507488e55c18bb6176494755bf8dd2256437655b5ab6a237aadec97f203d56ee37f8e7aab6b199cada55b991c20f841f3917aab6f176c2ec92e50dfa39eaadac8df0f5e56ce25088a7299951ae8e68ce31f46419499291cba3963e528f4c3e107c623aaab7d285111a0c7aab6d56d2ade47a2980d56f25fa4c02aa4cb0f2a9251aa763d56d2a922c3c7634ec9aada55bc7645389aade4e2295fd56f257d4e36ab7938ca72f2c3caa49396a38355bc98052bdaade4af2908d56d242146deaa48b0f236d47aeab691ea9f5355b47d451afaa9246ba82fd549161e417a8ddd549161e46ea8dad549161e46d2a73d56d161e5524a7391c0a37f55248df51b9aa922c3c8dc53cfaa922c3c9e74eefaa922c3c7774ef7aa923bda77ad5491de93f4e5878fd2a3632c3caa491b0a3ab2c3c8ea51d3961e474c58d8b30a37b55b4587954929ce46f27d1d56f1f453e56ab78f94ab6355b461855af961e2c62ad6cb0f162d56aeab68c32ab5301fc88955a78f2e111c8b0528b8f2e4a2a84fc68b213d569632e925912b21ba2ad1c7af08b24b3aad0d3570dc93d1e3d7845b0dc5541e74d95069caf4d5c7958e7b1cae4552810d0211e8e3e2aacfc04522615676470917b12624382acdc8a92999566625f900d09e1565e46782cb0551565671d8f2cab2739647c6559185562464159558f8382444a95ac5d92569439603f90e4ab1b044c89f5507a2ea46249429506aa4f381ca93558b806a5492ac4d41d21d5561e86582a8a13f1e242639394a4f3236c15e9278a0af2c3cab6954920ae4844ab8909ea0cf55bc8e69066ab0b20dc4105583a6260e7440f5581961e55248df8fd320b63bba8d9d1b31e1555fe468803d11a2044c1c990ccaafb20d43e38820aaf736fc73c55798c42494aabbc6552a7d55d608e8111227d55ce46d8393225955c6a238bfcaadf34b4a558d2eaadb237461388df0e3a30a2ab5cb43213955a64678ffd27be0b1c16792ba9e533cf44aa8f289c7b390c71e55678bbe071446b4eb391b63acc70b897b22814c1621b93049f1b) (ReplayFast.packedGroup 6 0x52a46ca8dab1ffa3d9473c83af1ba1469e46b83f12db252a48048dab234e36547fe8e7925823742a78c1c9257537466e894f0accf59c4b33868f202559a646d82bd007a0e4cb344ddf81ca36546ef80e92d85412e3b59152ad1f2364b4788d50c163aac8ac571ba50a4daab47c8d911be427c63d8be916be2b4c9e891d123a62344b4788d5163a2cac8ed8efd091e182c46b83f1166a236c852931319da5c6c65e82e107263fbc4698ae7124e0e8c99a961d15de2ff4b3993bb164e59ec59e93cd1812478482595ab2e3a346c88696fb274630e4ad791ef28de5c844678a5f097e3bd486996651d76551c82a910f2c76369c6278bf118ba30146399489282a59749c6510d91a20b8446d83932e3a2fa45af8ad327a2474458e8b2b15ce2bbc46993352ce64eecb3d93cd23a6476c77e83a317fa30248f095ab166a2c9c59e839918f6235c4a183fd1bca4434b3b8f81203a5b64805501d94922d4c80e8eff2c7659945f88f07180a5564b8f572191ae0754792571fa41e56c2b8ec3b729c60c7a80ec399124e0b8446b83f107fa3794b8c91852a164a141f091e92d16490ca0e901d221d402e46782e111ae0fc44a183fd1bca0ed40cf819d287e5624a838ebb06520cac95d81c12296444c73a807f20163d9280ec1c12039402e80580f3008a0a3474c571b891e182cb3886891f2b3aa4b53510d91b60adc1588ddb221950466fd8df528215a3e5af8be911b6236446f90a5262633b456993d123a2474c46895d511aa182c24796d72152298477a8f0911a659941d1933517fa59cc84f8b2d165231ec8ed8b43213a3bf4b3d93cd1812478458e8f0320962d4cad5963b17e23014b478cbd05c20e4c7d595892a0e3fbca8585d9274e59b4b8a91ef28de47ec854860b16be4294a1f91590b6e1314599947f1e0e346caac91c9241e3e8c9088f94ab9b16c42d755d589865752b8ccfab197a5c54b8c91ef2b995c667d58d1b23923e8c78791cb238e339466a9415291231cc6278c5cac6b4bf466a8fab19ca4804b1a57179e5e41ca8f5c28326b93be673d8f2b22ad51d62628de928e93e863c48fa0a1b7436c467561f8faa587a8eed1dd1df154bea978ef8a3bf47748ef4efdaa5e477a7d1cfa31df93c167d18f04ab5756ac8f55715ab563122ad7d5ab188d3abe75795aea3a34744ad7553196da54c2ad6cb052b594a9672c92a49caf395c46e57139dca2362ae4d5c911b5565e7559596ab873af4ae1549b8f0a46a43cc8797055e233404d949aacf359e446c508fa11e2362b37c67b2cdd5a96b5288d8a317462c46652238e2e488aad3d5a7119954166ff9504a8a337b4a2854379bd250da990c4c7264223326f9cdf11be546066ba91809d670b7c0a0838926c95b5eb6b88d8a70b1c8c9c2561d85de58728b2c3fd22c958a63e296289ad302646b4528ba5162372794cf291199383e7078eb2a4c719f493153ada75a234a98fc725263d3f063e285531f813b4ea5a8ed2a0c700dc073818b0092448ab73d6e720c55c461b183651e395bae7ea96eaae1f3d1cb08570d8f0a4e52b11c8cf27b6588c4754e31aa82208ab31cb6b16ce54c4b3153f9919e039c9fc569d94ee29d4b4e92eea8af026ca2b90d0a09b23348af9505209938d671a8e30a7f7235c25093faae171c448a25709a41e4844622570783fe452ab82cf1d1d955c0e98592c11ffe46a48715701a9524562b7fc08121c55bf6a16958b844e562a754cea911a95bee0ce819f27455be609f813d1ce94f3e9e79062aabf086c15e955f12865542ac5c13f2b1558ceb198cdca1cb233ca2f90e4adef1a2c40f56f596be58eaa16c2852859574682a8da7221d3e8615f8fa12ba150b679794772c3956eeadd96e09f2b3c3c6228f9518be50b2b79cb5323655b06b609546ade3313c62c56e19e564934b708e7a9e17191c8aa51b7a36e3c2a9fbd3f711995bbe3d292c0abe7199caf954c19dfe5304ad68ad311a2551c5a995491f0229dc07d8a74addb1ea4b0b53ed914e4ad479593ecadd75504b038e76adcb1e5c41c96e4a91f3caca4756e98ed645527e9cfd31e055b9e58e93ceadcb1864a4056e3a38e42e2b70c65f0ca6459ab6fc67b2c4e1a7c9c056dd808a39d288fc8d106060c2488ed11d11fe447a780cf012b595b6ea6095acadb343b44b49158ac4b208c85d962528861fdcb13869f2b7d56c660e95b0adaf12fc3109678adab402487656d39d7643b2b65cf1d2d955b46918911ead1f2354305848f111a43ac74d85432d1d5b3e4708ec12bf15b36a0a91c0ad973d9c9d956c9a4be0b84afc56c781d65b0ab62d41d205d5b0e17091e91ec95b06b4f8b52ad7f0af41294e2b9cb238ec71556bd91a62b9c99a9056a78f20e430c93c6ad7741b473c56b9a7464d62b3ed1ed18ba59f2992cfa326495ade13b827d1cf15ad69e9910cad6729dc07b8a74acd729dc53a966b25dd42e67df8f871f4642e477e8f951e1d5ac6193892106415abe9428ff6a2cb0e441f182c103964592b56c2ef28ee4c349205237827a48dab55c03d07260af49d18252ad534f6c76556a78c164f248ac4ee5a9a63b928a0c64f0de24502885ca7501f2442aac9d2852b255a9630590d0ad473f5485d56a1a4e639eaa67d4cf11a95a7e8548b34a41b4834831569d9d165382b4dcb491696572e0e195caac3b04f4b0e569983aa))) (q (ReplayFast.packedGroup 6 0x58ae9f28f64a7ff317c6394ff5ad1e3e2484d8bfd1fea2f9c5af8ad327a247448e9971d2a362c7459591db1dfa479c59a867b11aa236446f90a5262633b44688c391f52234c99a93ff245658acb128c7b199a5c6430596d8ae33292c77f8f092ce64eec593967b167a4f346048c1f2e3259b46028bf12c765994a8653ffaa36235cb8e88d111b25a3c7fa8be711aa3e249ff83b511a658741cc9335124e426c5fe8b5f15a64f448e891d3163a2cac8ed8efd23ce30e47d483e10cf64c4c4118d1b166a250c1fe8fab05c232f446f90a519da37944678a6103aa5c8477a8c4f1e1247b4b3993bb164e59ec59e93cd1812307cad78c5d18e647dca608ff11a3632f4305848f213e31eca44941523fa47247d18f0f2396471c6728cd52a165622a60c8cd1496026c9ed94c12c762fc4602966d188631646378ee1282a4e34660946518f60a7415287a51d9651b4a498fff29aa39d29ffc8d12e3a0b84b478f8921362ff47fa8be716be2b4c9e891d123a6546c58e8b2b23b63bf48f38d1b166a23547d58cbd11b2237c8528ced2d62542c9ff96d92c56182c63d8a4b1dfe3c2446993352ce64eecb3d93cd1812307cad596652a8e58ec5f88c052cda5c548f7946f23f647247d18f0f2396471c6728cd5282a52246398c4f18b94ffe989867b11ae0b844a183f11ee6067c0ce88d12d62542c1a8832910463fc47f78d1b1f5632f467688cf27fe2b4c5308ef51e12426c5fe8be716be4f448e891d3163a2cac8ed8efd23ce2cd485288d1213e31ec46993352ce64eecb3d93cd1812307cad596652a8e58ec5f88c052cda5c548f7946f23f647247d18f0f2396471c6728cd5282a52246398c4f18b94ffe4668f1d0136234c0ea949305323a64a5080491ff9524ea369492aa375a3c7c4867b11aa5c741708cbd1fea2f9c46c88df11a2546c1db887d27fe58343eb87d92d623334772835106a638a463d8ad314c23bd478490a921362ff45af8fab214a33b49e891d123a62344b538b1d119a292c59592ef2a9a476caa495ad1dfa2c9c8f38b43213a3c0cb3d8b53279a58ec6048bf1183e3014ad5966d2e2a47bc4698ae7266a46d4aac920f2422311462f8c7323ee47eca44941519aa33948e38fbf1f463c3cb258f8719c63344660946518de313c62c551bae3a30e4b478f8921362ff47fa8be716be2b4c9e891d123a62c7459591db1dfa479c7d4951b14963bfc78488d52152236433d88df214a4c4c67688d11bbe48ac847962518f6333446993352ce62c9c5a1909d2cf64f346048c1f2e3259b46028bf12c762d4cb328f029bbf2344b8e968f1f12546c46688d51872426c5fe8ff517ce2d7c56993d123a2474c58e8b2b23b63bf48f38fa914963bfc7848d1b215232f446f90a519da233c530954d26f65524ad68b2916864274781967b16a64f34b1d8c0917e2307c60295af2cda47bc6218c5f18e647dc469933515ce377aa2fd30b1c0e4ab2714d40b2e1955cea5a8fea9bbf46d4aac920f242248546378ee1282a4e346608fad189e484a8d3d0412289546e46c88d52d1e3e2433d971d05c23fd498988df0c16123cb72951b250a42cc71d95c91e863fc441791a6aa37236446a8f8911be5a3cb72860b2e3a4c4c33d82e1104659547f8882f283a546c8d34f898746234ab57d061213659b285ccce321715c76b4793130cf659c27fad68f11b2237c4688ff52d1e4c4c41a867b10453fd646a839305c2250c1fe93131bca42ec7fa82e1072623544a183fd262637943cb971d0c16123cb72867b10461a9c41786a10d5e5abc1d188d2ad5f4c2c84f8fff234e235c1f896af290e5ac418f918506525074089819f2df640cc8c4943f1cea3aec7c492832db25aac9ac82bd119e377c0a6814b05623edc16381a12ae53e261aa8fff091e1e5c1c98f8922c2457c4678eab1c1238a4467828d28bd38a61588e2926b20b1cb17814d02964aec2f680f922213fd6466803d057a19ec41186ab0d4e20e441786a11fea4c2c7ff8dd10d423fd49858fff0d562354b63922b0f5e188425095bf08b25b6475894dd0cb6181c27a8e2f256a175445288970ea64cc2b63c8cd11aa5a0c15e803d07260b841fe8de5119e234c1cc96c7226e44d480496d503923d9c75d958927563b2a6e8c8d707e2374491595bf2c4a234ca5a961d20663fac94196d9295240249788dab28665abc0818f649ba31a9c35588cd057a00f41c983fd1bca233c04d8dd12d5e3d9c9d988d307325b1a6e8c8cd119e026c17094872d625b1c1a791371d3207246e84da786525622886c8d72b1639d4b61c19f2e41374616388eaa7570b1c95d4ff58746234aab9d1112575469e46a848f0c161e5cac4943f2a0e0d5430e86230bba176c2ec88ed20e258bc3d1852d2289517e74c8ff728be03dc9428f64ab53559cad488d6a4e3229493856c781ca03a407396c6aa7f1e14a9f966992be4552b47c8d511a2236cb4788cd007a236498988df057a59a48d388d111b25a3c46688d511b60af41fe803d1bca55ccb4788cd11a2236c01e93132ce20e4cb37557385c20e4cab996771bc20a646ef88cd057a00f404d91351ece44dc0e4900907265b547fa95891d764eac95d8da304fa3ff28d3c8cf24561ebcb3382e1072655cc7f796772cde0a8c8d388cd11b60e4cb3b82a3007a0b847f782bd2ae61884b6c96d52b6a) (q (ReplayFast.packedGroup 6 0x110c9e2883d1f4943f643a90fc9ddb237c77691ad11b61a0c47087191baa1f5c3ec8e289bab3d6c46a4eeda20646b447088df0e320e7c77688cf00aa075496182cb1baa50246e4932901025e52776d7730c122352b31d1df2cc5440e46a91ad11be4dbc46b5539ada6438abcad795051137766e38dc904ce0d141588ddd257546b611791aca5e74f146e381f525e54c4673c8f11009a099a979c8db0f0a4bca8d6c2e7080a46b2a39c4d328e55dfe833934720c93bce8c4910525963bca8d6c8d5235a5dfc1cf9311126e0dfca9e9538aeff4d0c4665539873e4c4449b837f03ea23540a386092a725dcc4675347999a3eac9a355f5a2aa16847e457b59d2623b2988c8df235a236c41e87850e2a23549e28683262243fc22188cd2f6a1514b3457b58e2a5bb446a839f0c12233c02a87850e2a233c46a93c50596026cb3497b51d1257d446b51ad91aa18241cf91ad126e5dfc1bf88cd2a7a565c8ac51ada51a237c46a8609278a236c41e91ad27361e5c22185450a7e40448818e1911b61e5c7768f172cd146b646688df235a5ec446751ad91b64a3446a8609278a0e7c9619551050e54f4161837f062646b42a296690882404470c9102a35b54f414388d50c124b2c88091ad2a4a3cbcbda97b311ad59a67da8f2b2cd15ed646a901d231237fca82859f1f695ece0ce91a4af6323543049772ac233c5cb08578382925e0a979c8db04ce19e437c92f2af5f36d46de912ea5e74bcc46d57ad9d4a3b0abd5c60921d95ea62c69070af4f0d7c89557a591ae0754bc957a3a67e5e8682d9672af3f1874876579d82425032a9cc2bd2a7135fe6bf9010a58708bc9614ee79dce0822bcdd49f0f015e6616482aca48f1a2c9235797820a448abcacee705155e4e46b83f12f2304ac82a578f87e2548a9dec8d707e24ef2bc6c60922b15e2e593942fa85e58eabc4c38d1d714cfe784933f2b595e1e74890709d6b188475a5705919e3754b8255f5919e3754afa4e2187ce38826eacdcf1baa099aa34c8cf01ca51a2bc2c12106a64cb2b7fc8cf0292051c73a90cb2dfd561e1659586aa5307d4a949783828e39d2922c05324895dfe20282e7126e0dfc0a4814703ea5dfabc0c05505961be413351a78b2a35fc70a8e1920e2469abbfd2831e615df63049772aef71c6446f5779906a1efc41553ab963a2c9c9d588d4aeef43a44c390e6aeeb233c07294a0aee745644b490ecaee30af49d19194a687182c2639158acbb597446a51e397fa479c8f18c111826543c60486ff279a4d0cbb7cb532a61573644685432b9a547abb6d1871cf15dae92f881eaed33bd477f8a612dae292abb3c23d04860aaab6ed3cd2db95d96b0d8edaaec758a473b57619bee151ca6e575f906a19ec4125211919a1314908575d81ee39e2badc4bf2d494dc63e59013119e18849b85759807a0af489b524fa49e235ab99d73311a95d5e4668a4b2a995d56b14949f2ce15d4e4bf9542aea3307cad5551b98b2546aba7d559215223529f1c8d523764f8aa7cd09b17d14f8e8549558a24f449c9f194f8a917522c87f574d8caa1af2ba5cbfd21365822ba4c1c9226d5d1eab294b8ae8b0af4ac85743a7925a92ba0c2b9058e0abab9fc2b925755cf6b1d8f0f964e50c2ae0d5c11df147ae11691eaaa5b1e5ca964f9f892a3e7a7d1cfa31e1d5cee3418822a383346caa391c0ae7341c4b9bd0f912e63f5ab76c4d12dd95cd646a85d90a7645cab8fd71f11a95cce247860b2a0d5cc6942887d2b395cbe9168f30a217442c53b572d911a57fab4fd1b32d3e46dab5fc03d2d7d56967a195a4abff1234aff5291a62e4a447e4572b8ed612049d84fd189a23f4292ccf4324b211647a2572998de3b82b93c09b28e15c96a568c08ae47067c8cd571f891e182c71d500b92c63e7aa9cd0cb28e15ba624596e8ac5b58b4a9c501da56a4622b2ec48f0c1643aa9d5cf032d8142469b1925729523d9c8485331a4ae3caa717c64d27e149e646d822524f1537695a85ae9de738fc7954f059e0a3bcab63d3e321d54d3646c860b2699546e6398c6f2912546a6e8d4312c75377e53b94e114e94dc646784a10f5e4dc4b135211919a1e5c21c93f6a13b25cc9d05549891a12648ab5547866e0ccc8be54d592924382aedc8d50c16576aa85d2411e6153063e49222aa1b05347e2571981da4022b12cef523894dcea5a8f92adbb3024792cc1f2b5d452e6279212ac573cbc79c571d9986334467391c71f7e3c14b8e8ef2aa734c4ca9c867b2ce1588604d96210555595601e82bd227154e6468953911b600f49899671072659baa43c8cf29c24ad422c90d4a4d329dc9348a74ad0f31bcb438ce4a41f1f2c29e854d223156c6b3695b12a1e483ca1095589feb3b84751553991b2233498988d5091e182cb3886892a723aa49e4551ba8ca4c026f2c3731bc93e266618cd119ce471c7df8fa31e1e5c76b258f871f56338ab47cbe72d5d37966f288d111be4c4c46c968f2e3a0b8446a8f890cf6546c7fa83b710fa0f34b5883290656521c1db867b29c65952a43d48724565b7aa43c2e12d620d4c46783fd119a3ab404d88d707e2445c1a794871286208cb2a8ff1283a044cb158291051a0ae48a58e9911d607440df8f252dba3d92b15d3b31ece36b4b1590eaa63f198498f56df8cf64c4c85d87d70fb23b0446996df26e5) (ReplayFast.packedGroup 6 0x2c9c9dd8b432645578e46a86132bc55fc63d2868b0cce1b8abf7d4a922b15fb675582a8a9771e64a5d57eb919e39d4865805127bd589e8019626afd33164a448c6f282a519466a8cc119ca4d1cbf3d06520cd4336a0e94a9216e15c486656c195f24d140b893dea3633bfc8e78aef2ce62ca48d896c111a9449689288d0afcb3394bf1d1c720cd41f6469907d285248c27b0c8d70c423d828c1c61f23055f863cc9290afbf4e1c91154918dee5242acccdf9087e5662b4fd1b52d3d5f7659a93cead33233c0409698a23b447446857db859e0b1ca6857d99cea489ca92504d919e29849bd91beae0b46a47bb84f9119e026c0768fcaae972f9cba5538b85864e2aa07c2f1281d4d1657c8afb11a64d14b8257d59eee14148714db59b7e36d488950c591c21cac80a57b58cf62144bda559b91be199cacd57b58cce1ebc3715077a0ee5ed2710c8cf1ffa4aec02481d301e63b2ab00c68728155dfe6668cc319a2339cbbf5635999a58d2a2ac78728a93be675294b5067d5f5eaa094511ced525e6668cc319a2339c8e68f0523964d1c83252d191be4c6c96857cd845e5f32bbdc61d1d1946b6972870d1d893dce1f88f72af9b5f3447088d5235a497cafc871911bd46b6be688e111aa46b4bbd975ca35b235430491ad22b136367fe97c584060d228d6c8d50c1246b475597c5119a12fc24788cf00aa0b2c6c697c5119a12fc46782cb1d565f3446a839f292e237a6c6d37511b60e1cb6995391b1a36947fe90532b114dd646687970886457aa4bc8cf00aa238443e8719292e526446b94ab0256075474c978528524392be2ceab11aa46b4be28eab11aa1824be688e1073e4dd446b812b11be1c64a4c83f923265e14a14940d296a0814beb97cd11c2235446f871923f257e2bebc8cf00aa075478e94691d323eec7fe929523523ddc0408e851f065e0c795883d2fad5f1646d8387211209a4bbe88cf2f9a235430482cb2f8a5b4ca4c8f1d29565e129bad7cd11c2235443e97c5292e237aae0cec127dd5c3633c970c9ca3110c8084e2d91b61e5c2218e2d0c923942716c611279238b48804e519ca243fabe2d7cd2ef62382a0fd35b2b214b0e20292c2add73c5cb7557cdaf9a507c4668611098e4562a7dd4fb063d5f3ea5496d2a83f507c46780552f9a0b9c1cf84050596026c94688d50c125b4c07697cf283e233c202809b0596235430496d301da0b9c94680552f9a43b4a9e908d2f8a3aec3be877f0ef2236ca04883d1eee4a6ca4a95c111bd5f3e1bf8ff1070e236c3c2868325365254a9c8f771d9a5f3c14388df1f6a59a44af86490c9e4dd477c8f2f0b3a3a04b0057cf85ce1014946839f06fe0e1c7f888db0f0a1824341929b119e03b446f87850e2a5702bebd32b1e9157067da96692e62257c32795c111ad38a62a294dca83f5f3426882e7073e101446a908d283e237abe6c2e7073e101494697cd06fe0e1c46d8e29073e0b9c20297cd06fe0e1c7f8928d11be5f5c467805525865544165809b050e0a1414182c30572235430496d301ca03a407380b12f9e39d47108667218a375446d90ed1d763d2499597d4a18b431446b4e2185ce3ff4093834707da3882714c8cd0c22110c3cb8faf1c52233430884bf22b138a646782cb1c520a1c46f88d52512123c755904d2da7233c02a96d31d955f5e46a86092ee53f0e46d867b1f855f5633d9518af9b1014be6860911a95f36be69773119d5f4e263924aaf5b3aecbd64f359e6a237abe6d53d2f9a4b0c46657d19b9a5e0abe7c09922615f36a9e95972495507e38a837f2dda507abe5c6210c0955e62689578ad0f3164b4391c6af933ea48f657c7857a3cbcb9357c5857a54f4b9357c383b641a2be0c20304d2099a94ac14124620612721ce4320164a52bdfd28305555ef62439052af7718242a49104af731234a6e529ba536236abdbc43b25595ece30e9070aaef1c5444087692aed43160ea90c49c5f1f0c71757b1a65644a2bcac87d1f694a4e94988da9aff1da46bf4dc98a7e5842810d02111a956cead988de9bab237c45393a0a5e73ddcbc9549591aa15148828e3f231154a62a2901c9bbb3a1c7fe4dcb891e414a9ced39d1ced46b611791acaebb238443e9776a1cb233c872975ca1af435c4b490d4adff1e5c2218fa4a20718449224e29ab2e4562a4bd49711c13bb6095940ca35b46b447088df0e323bb492f95f911a93bb677681f503ee38a44668611220646b446f96ff1c5223343089772adff238438c901511c21c6409596ff10fa2352b7fd0e907f25e148ac88cf03aa01541cf8eab05965bfc76593df2ac20612922d3c922b15c160c98e789baf375cb824f2383aa3c8a714d1ad11c2237c38c8e291136526446a4e299dda440c7149245119e075402a82cb281202046e5839f1bba54a26e5cdcb292938a6bbe88d49ddb3bb41ba8e289aff1d9479584411afd5c166e783409c534f1471488db119a1e5c221883d1f4938a68d688e111be1c64714889b29322352714ce291dda37748815499a93223826eecddd0256233c0ea8055073e0ffc201809b05963a64b8292f301d63754bc24ddd8256233c0ea8055073e0ffc201809b05963a64b8280e901d65e146ee8dd4ac8f5194b238c6ea65341c487c4ee79dce4ca2714d7730c1223526eac3eb2dfe588c0c881849ddb236c77688cd0f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x58d2756cead06b20d749ed55738df209ec46d53a983aa04ac9d44e399c7238fc2d757d3afa623627efcfdf11b13d163758f452ae562ee894814b1d85401e46694a90c12401c89c58b982460d1ac5bd5712cd962d66029871acda61c460958b3963a235459e8f03166a62c6bb49664a7eb57bc9fa57e599aa47f4bf258af8dc6399437558ad919e1ebc75a58ab91b2182c8ac58a9a956226c9cf58a785c24aec19258a583864622b7fd6ff11b54fd6854942111ae3a14aaa8e78acc72c9c8ea91db1d925fccb318b49169650849fa9430aa934ad479595491cf5581e3e99606aac31a0cbfa4dbd9b7a5582c51c4990ed61d8ac50c8d90c425eaab0cc8d92c325dca6d2cda5313f36bc88955c7a66e571c9a2589d91a60e840958d86af33086cbcc55b3855a46a4ad9589b90a2400c41250bd9b5642f492d5711ae224f6a787c8d5163a3c3ac4cce770cc245aac47c7c7311d625e46f865b29995cdeb9b88dea48b491446c589591aa21f42479174b127237c795865b0e2a6022c48d2a11e85523e78b948eb11f21ec879588da5424b3a86fd01321bd621611a8233310a489ac45c8d52026437c74d9889909a214c9725887a94614fc2dd9188b10b049c7bf546d846a51b2c41d28510c645eaac6ce8129a5365e0c5804901ce00dc6cb91229eff39d47bf958cb103236c1c6803d2145439653b90e514e94c2637b9308b0ff236c3c2948aa8770fc4170943ab0fb10ccc3dc4571dd161e6be6978911a14af6c2c93a6b033310c62f91f328de47ecc0c92bcb0ef369488a58758fa2214440f4dc191b61b8c3778ee904e23702c39c7d110a2207ac38d66d2b621bfc608586f9e8649342a887fab0db51948a5d14b18e161ae75d8eb09dcf371c7738ed2a13b237c24c876b113e1c6484e9484a02f227cb1e54c18d125302a6ac8e129aa405ab1ec7190f8e58f284ccea502564262c34cec12631619e3059248b0cb5f3446852ff8f564bfac31c1d500aa06129c9c8d3073a4e4ac18c8db3062450ac30d55711b540566f9831ea23b234408b818722393e464708f912029617e0a09364b0bb37f46fd937b1bbe233a8bcc4bf09161e5c28a95f38886184427856dfadbe2362757ceaf15f247449e88ad315a224bc57d51b19d56136276ac8db2aae3b5276bc8cd216e3b5a76cc8cd216e3b62bf0c2bd2fc135fe6bf88d0a15b42b446e53718f924dc28d3c591234d4fb69f688dea1231884758569fad3e2352be3c21b2f8d408681088d0a1cb14648725669acd223729b4d369212146de77791b6a9670b2c8d494b31ef95faebf588ce9ddf3bbc8d857d9af065f62c05ceef301556666fb9598a92b5254468529ba5362342716ce2d11a1440e88188d8ae875d0c46c57619bfe5d8280ed01d11a9515e7559456ac172234b0554759bda51d2800c7a5200137a66f495f2b00b60144675491a922236a721ce371c855df6bbe88d8ae1b1c54b865759aeb2233275aceb5119d4d0e9a188d8af130874bc45655acaa2332b74d6e911b95caeb9588dcabff57fc46e552daa5a2372b96d72d11b9439e3109520a82337f4a0856078e2e581ab06c7192c194efe17b819d277d43ce47090f31302439a8cbc219232d402e46b900b22f15f5675d97d4aaef55dc46e50d7a1ae233a96cc23125b15dcebb988d8a78f21dc9e351eb85ea47aaaeac71b2ba948ae38d922aa33f4e2c8cf585b9ae635bc9a258599af235d49a2585791b2182cbb9585585c2422a9aacf6710fa4d52c29cbe90d422f9ac28c03d2465613e75d862120a9613641a9030ad9b32f4b66584b90a2437ac24cffd211554fea9f88dca62f3a247f68e7b250a4c5a81fc8cd01ca01ec9d95233a466234279acf35207d5a3eb4788dab08f2354c0a90eaaf1b5e3446c5845af1a2362bbbd77711c1610ebc688d8b0834f147d257eb85965faac1fc34912520d12c1ec71911b960ee173928c9f3b234441e84431f3960de468883d306d554e7ff8f629b5336b46d191129b6336c46d49112a00346a43d790012aa53706aab9108acff3ff4ac450afa15e2352a43c5d9290d50cea19967f01fa3ff26f3cde71b8250cac1cc8d1306f14fc9cd5835919e0b2c02a93deb06705640ab9138b063255487d50af891242bac17c68524cd57ce42895f2addb1c54b76575baeb62362888c1d301de4442c16c8d90c165dcac15c851288a5bdabfad7f510455eb6bd69829925644a2c13c8df114e1264a665825a616380495658239d56131c1585821906e20d4468803d11b5436686c80ed0a2543d643d90f4b03f3e1446f4e2391aa15243048e22b03b21448c85197840a465ac0dc20329dd60666728cd5282a5224c0bd6f118e95ef6bde88d4b02b4a1443d959cb02701240c258119f6e3b2c46f8f772352227c39590f6b01f1dbc3b988ecaeff333497e8cd52efd603679a889f22f95f1678e8ead2f8936366c68e78a9b707c4a6d4f659cf207dc7b2580ba36258eac04c8df0f4a3f1abcece791ffa5e72c03d4071f6d60160ea9468a7fb4ff4466580391a648c473c8121225d600609581d503755ffe7ff86e2affb366473a57fb90f64894438515b91b2181c30e915aaff3072488852f3a4924bca97fc67925fd5fde7128e3d1cf53dce7b988e0aacf559c8c057f5930a2082762c8db0cf254628d6d1ad0e163b12bd1d1cf11a62b9c57797a2afe7) (ReplayFast.packedGroup 6 0x65bac8bd52f163a645acb8d67b2a5d65bec8b952ea6474c8cb3d596d965a4eeacafcf5d0fae502acb1d96332bd409e3479026b2d73bd48e750e79dea3bfc53090e7149565a65968b292ad5659e3e39082a04f116c813595f96be657c77e596585e2617acb1cae71d5d46de46b8b332152638ac2dd5ef30b6544c8db596183ee4222cafd1d323b62c74595595da3a62cb48ed5323965a2d04991595b919e29849bd91ae9d4f0ab475388deb2b32364cabc6212eb5655659988d723a647648ed90a9163e2caaca9c8511faa207aca8c21b045e558446d594fa78a407aca6c71911bd652e7408127027a0bdc801992720f9375ea5492329bb337646eb912cb29352a4bb95947b0ae23528cec12723394ff604d8eab27f95d3e8da974eae975d2c46d594597fa3014a2356cd94ee149453a52df997a47bca3792df2d993ec67d888deb28718248ac589da866234c46b81d7025662746d28ffca2c71bcc2939144a813233c0ea9408aa1354244685563a0d6558c8b15941919e0b2cc9b593f8ed63874b9b593da3fa486e66b921aa7e31a249f855c59c0e5712bd6c8d31d763a94bd65865ac3a4c3290ed21d22cd4a369469864a5ab635496a57dd91be2374b0688d4b00f3b2c8d49806a0d3076c1699068b1775074a79911911ae3a940ea98baae9f5d3cbee593b85620f2c156593991aa23443048545231238fc8b65937919e0154b4c59358c4641c2850d4592d6642848275933a56a45c2a5bd215296d4bd699b951325e93dfea7694cea4cb49947bf593180923eea98ad0bd022e48cac28d4a9283a15ccc284e4f903a3d6aa7ad4f511a560a6469819726055c2e46983a302565c2c0ea805530514eae5738eaf23a63c0459691db14963bfcb328b292ad659ec8ee91e72b56307c60494ad275658ea981c8d303aa4c0aaf3c88d2bcd3f3646f87171f9949e69e2865524f14bfe26892feaf5355649e792f72f51452e61d92152295637e30398dea4471f0c9118e4f26296356c6a86e2a2af12342ed876b22ad383e46d843f1c1e457a8aec8cd08864572928c8d70c424942a23d4472cd9517e46d86f728bd64be6c58d951d3164b646994d1028244bac95c8d522e643ac306901ab2535ef48095727857a5c9ab85c8d300aa0e8c9f451f591ba1c648fa5059840a53ba814c7bf205152463cb9490a2d31ff48b45407814a501c89e4e73a86a08bc11288db1e864b0446f4e6d844a10141bf587b886261eaa31c8d9098e518ac28d85111a139be468884508764402a1eca7714ea5164a1e95329ce339c47378e6d1ce64164b85589f9bfe4edaa50c8cf294201fcc4f5927a6260e74b38549991c21c64a4c4e9f91a220dc74f592591b61e5c9af592391ae4c4c46981d52f4a04ac0699921b0523b0ac8fc1f71cf15f96a0a97e4a00b235c1f89004a93b527446d5551857a086caa8591b82e62b9cc8d591d8f8e40c2c8dcaf931f5646646d803d071a0af411290a2b22f5fccb3d55d7919a131caeb591586220c5cafe591391aa22249b1528791aa22349435911a7164acaa18c1d5286163c67ff82651ef93b767bb8f92a813233c78797ff2811387e70f8edca3cb48fc79c57b391ae402c31197b2a8d74b94c779270a43732f47d5934b243651aa943d28711a945ae332916ab01f603c632583f84060d44c1f51e1a3c24794ab88c08adb72c74bf95909b212298477a96db2cca63c2c87d5d52dd56436165809b2c25642e0d281a721c56426c848a4b1dfe5b6cb3298f0b213235446c860b2ee5471677f91c4b20f12843d78512b1a304acc685905a78a4552bb0c60b091e2234bb05141a282236ac81c3fd080223aac80cd6b1ada5bd2c7fc233046a5bd2b8bd58b2e2d584e98692d92c2563f633d92ce9e1f01541659408acf3131cb3c53fba9564fea9f4c8d302564fa2b21d3cd23ce30247d49642af172cd458e8b5f2f155bd6b7a923f1e1d63ee5779672b1f34e8cc7bc2bd2f7d63d65af967ab1e7067ca18d4312de963c69d58b5f2c7563be31192e4ac03134c26a9601313142f689b90a3217963b64678ead1f9563ae99f8bf0abaf575c46654d791b60af4a6b573f85825cfac74c8dd0e2a3f229afc8db08864d7ac73c8d90c424342c72c7a50cc243dac5bd061316d638e5a08b56b1c3202c40788ec9ca320f472855b197fa426cb4258b7b16e56c2c6fc61d0c095e267fd9788ab8f544cae358dd82363e3a794c48f09e140368068f28b1b74e14b14949eaef31a0cbbc55f7906a57dac6cd41d2465635e026818b0309632e0958fff31963d8cb384f298c163ca29fdcea503564feac68d8d111a560c673b864b3061635670686eca637235c31084a12635634e469812731a30e8c761562bac562382c67d541104141a61d39068b19b3fc4c109132b1973ffc9898ec2b19315242c450f19146189c42790f0b11f623c470580fb01e319ac63d00330e9631642896f6af535554b4e51b7aaaa4284a104f6f8f2e3dba794c4891e514e6e46888450a924e6a94dd29b1cf5558641e9560ac834cdcb209344a6cb0e1c9b251b3870e57c41bf570783e65c1a99fd397163a3c1c77f933f275623548d991b72bde50847459344a91b523446a4f579eae5ea2842c8d702564212c61ce7b1e565592c60c6951dd15ef646a86092f7962fe46f8c4f214a31646398c6f317b5224a3296359d46)) (q (ReplayFast.packedGroup 6 0x52d435095beaf2f48c4bcb8e78a833236411299a305c2658c46994352df64e8c1138f2f04424a0c20083fd0532466c46a82bd103e4c4c845943320125b628f9cc3911ba310c62f91f3317d466e46a88cf2d32466c04088dd1f9663b417080ab1ece5e941f8980121160e640bb817527b6378c7b9941926aa449acd0cfed1ec96486c9088d2ac772c74b1d88d4ae332354859971922ad5b1e5739624ac7754d4b1d90a9166a5942975c3a125d54f869f096c6a24f23441c99126b3470fc4b7d82271e5e4e7c46a99a311a200f49d196fb0442089c79799a111aa2364cd188d104424a0c9d196fb3292548475d862111a65e4cc2b8d992ca9548646988d53346234446c9949044e548446e887d329a4e8c11092832caa36647b3803d057a44dccb196fb1e5e0894a1a977323323ac415791f9103e40c443893131fe261448b985bf2f260b848b28de721156686467919b010223747b3887d11a6235446883f1300266342ef917522e60e4cc6cd4a931b1668e46c82271e5e5bec170934f11aa4a1430499a31ef544f66cc9792b347235446c860927465bec1138f2f1d76668c7b38d991d7a16dcbc988d2b3475c8cbb988ceb2c723649d1822711ba086c11296fb04420af4cb199a311a244f4cd0913d044a4e8c73f8deb318e089c79796fb05320fc49cf59a191be2144a1a92831e5e199c6f499a1119e466c04088d51ece1824cd282af232249b441d94090f5a1e8c469998d2f561874a6754099bd2199c42894352812234a7a6c8d52f5616dc75e513d844a4e8c4288e7f286a3f5440f559b8a7e4622cb1d3a3044a214473f96a32746089c79788dd0436089473f822125065beca1a8deb318e658c8d48299273e566c46f8f77258244f434c869d11aa3d9c17097311e99658e112821b10a250d4bfa86a13342199c46f59a3b346237acd0d5bf0dd23ffcb4c88d2b3470e4c01e82bd334644b4cd093a3044e3cbc46e821b10a25bec110928325c250d4cb18667072656fc80c8281022e3ff4b455963b2c60a6446a960d07e24e7acb1c393119e64bc04099632032045c7fe968ab2c7233c428970303aa234acd3c7a525a9668ecd08cbd17d24e8c1138f2f11ba086c11296fb04424a0c73f8ced03ee08dc60899a30fa23f54cd38299054a2d7c63d88df18722ff4cb191e71f524b848528de9119e466c0408b1d14c265ac8e888d5119e346c9a288d315ce3f2c57780af01ce59cc525969b2fe62c9c826967b1fa65514a9a8f2517e247bc602946f2cda310c62f8c73291250549c68cc128ca31bc6278c58b34f1f4492f962ab34750d4cd159a58f4a502446959a390a2207acd0c22510a250d43df881eb33f20049268f2b091a4532cced4951c4a57ee73d924d2bf5666e73e9928b33300e492d5997ace6416c77a5995aca2416c7835993a46239e40c99508b3234c4c1cf8826a097237c24b904aa5f3211497c514d91ba22348a6598f963a5d3acc6c8d7247e5e92adbd5b725c940160ce9004a0934f243089048af775eec468598b9c0261facc4d8992775661e46f87af299966168e29650b30719543c29142ab6f1c14adb558f91ae0744ac755e391aa123c44695e2b3030e7494a597f864a24dc190597d967a5dba6cdd435201e1a2cac850f5a9560fc487a57dfafbe39daa17cbe911b63c94ad793a7180a6164aaa8bf12cae50ba6d0cda11b353bd677a95ad15ce5892cbdc8dd251719544469753251565e6cb591cf32df2984cab8a4aa3ab4754cb759179e0662648ed9916b2e33c0cc4c91db236e65c2cb4cf033132476c9dd9970b17762ec46951afb2d646baad7cc212b5d5c566109714ab573084ad551e1983e5c52a56d4ad23c154bea568c0aa79b4f348f0595da79a302aa98cb552a6158ee5aa963a9d5f3abc595569f9d5e2cb28e9ceaf23a547468e88b2ab13347445964f03a3a2474a9cbd3971e053c1e9cb8f069e134e5c5944eff9dfe3c228e7ceff239d3bd677a8f08b197632c4695975908a65d2c42c14131094fb62ec93ec9c1f383c46651e5a3ca2382c5cc8d71b6a62e29b2c2df26c95eaebd588d8aab7556cc4c4eef9dde5a7abb4d76911b1372e6e588d4a2c71e4c8b1593fb27e237a9f8c7d327e1579eaf388dcae4f086cb935491a922236aa6bc23329ad639639498e49e1f3c3c4675679acf22362c66c83531994ea69d488d29edf3dbc46d50078c16401aa09c8892825624e6ff9892b0971efcc2550f5a1ea2382a3acdeb28e9467609e919cb287650c46c51a18e3646828abc49922ad39c62968e70b1e34c4cc784ee79b9e3b9ab03c6812c0d37a66f58de89c87390c46b4e2f8e2e38bac4fcdf7313d5e8e470942d23c94c8e9918a4b1dfe5e8c9918a4b1dfe473c8e88b2d16be6574a97967b163a5fcaac0cb5f1dfe473c8e897a332ba54bcb3d958132d165de22086ad0d5259a2cbac549249a195444687eca72b19e49ca59739c2a59a2b32d3132115439e41e97f4a6474c8c25f8a611dea473c8e88b5f2f46657459690e72a5d5cbe11284052e5d439eb6d967aa647182c8675769898a4fca7edd2311fb5560657388d3119e29849bd9580b2ab2d7c5738eaf11ae2ccccaa97692a5e5e8c991596d9e022b9c757996d32d2439cb32545da3f25172c58cae71d5e3c04cae8b5f2a5e59eccb698b132d146066d89180a8731cc4a1c596fa3b6) (q (ReplayFast.packedGroup 6 0x51e445398271e2e400cc3b93f1229e4a7c39d971eb423346c5f491d332d62bbcccb969f23b63bf45689625119e23446668fab2b72684459991b72cf64f34aa28fa933ba47b462e946f18e647eca44941519aa3394ae79347198251946378c591886677c6028bf11ba2595cd098f089ba7237424784c30c16235cb988dd310a252349e48f17200661dcaca4dd391ae3d7c84593a902560fc46e992bb1d7a0654d07958eb4272be457d8199221568462db97311d79683e03f979cb41b236c1129364b4173cac734914ea7e31c5c9f859b1acae66c2d04ca610a0e297ad03d2411ce96816a609610b4071e44a675a01a4565baacffd61f1cf567f6428840526f25a9c3e98689103d67ee4678ffd01ea3882cfcd2611cea41e4a00913eb3ef21f424793c12b5e16d475e59f582560e8cc9059f391a215247ba568597fa5a12cf8d7ed22b167be75993ad244d67b60a09874a6ff65349bf4ed59c023b52cf5d2df33d354bcc2952b1963a4ac4cf14f298f2e3ca2c6ec18731b93dc646d8f7130724f22cf3cb35167a235cbb7953130b6679658e9650b3c758ecc2d9534a0a7182c2479052b03330ecc0c50459c16411446859e1909a20c441159df97d2236c53088cf15a22344b3698711822304ca1e91bb04f61bfcae359dd97d2236c5308ef5119e614c7928bf1287a3c246e859dba50a5232cecd9bb29b9675e11d9732b3ab2144a2156d191b60e4c851913303ea39d408996d0b3a738247038f28a82f47ec79294169dab381c76a59d18daa673e6098bfd2db967361778f0c9dab5d9476a59cb8c4646b2ce4d7012465671e7048f8cb38b0ce419e9920b387233cbea96a4b3835f7468d59bfa86a214440f59bda8ee5cc2cddc6230c3a585299fca611dea2c745938b3d11aa233c99f96f32d665a5ac75ca61119e2fa446d8f2530a650f4c755445a88a4562cdcceab22b166de467807f01ca3edacdac8d50bbe4622c98c60d2901636646a888d1d363af4c6c91729ae735cc6b888cf1e3a026cc9853958e564e526c9d25f06da3fc48184d899b12364c74c4f7987263fc47bc88dab3673c1caac8be911b6582495e9056af23235c0ea9790a09337ac6f69048ab5f65344384ff591be313c8528c5918e631bc7fa4dcb9b6e372aa01d4031db94e4679293912b5d505e62e94172fc566c659e963aafcb31748f78c7328de5224bf259af87da0f9c475563598ea31bc7d68ee12c6966b662e99ab988a62fab4accbd296e4854a328c7519825a52c3bc66331a9558e5af88d311a24cd47809657316658ea791cf2311ad5e56bca88dcafe32144bf8506b919a41ac89d9563216e522a6d7cdaf30ed66a60c5804d224550268db8b1f2fe54a6e4689925253549b67928dd117e26572794c60b1e51669679292deb18f234430492cb2fed379ea798e76aa03235c1f49500a333489c7594df38cc237ca9e7ceab0555388e8e296512ab22ff4b04943d20ad372e1a998a50a9265fab8ed6250c123eac6668bfd163a58ecb288bf1180a61c46218c5918de519497e8cd519ca5c748e392171f7e484c782964b1f0e4d1c6608cbd1b96388c4668a4b2d124dec9e796089ad735ac91f91a4a01b403446659a791be669c89392d4a72b1e349ca5521aab2616cb73533397e6418287dce0721f5452e115814926c9669ecd388dea96f52dc8a55177868225241a25603908a22243c59602af4f066cbd357c18746015416597c0a2df45bcbd69176ad6f0894ba2565f96be59eabcbcd1b07863462a24c38d1cd954dea9b9448a6ab5d446c295aaa49712fc92588d2b3330af4ccc58539e4a56bc6c2d57118094fe646782cb27f1363e6c78d8522513ee6467808100aa3c7404b8fb8b2c3236c13499609e8f4c4c46981d502560124c90591b9bde37c4881544b8da61b248a1565b9dfe2c9aad6d003103d618622398609dff3bfcad68ae72389449e8d4919512860ab2a0cc8df0942661a8cdd6fb2746089c79782212506658c46c99a311a610041fe829923362354a0c86092db15066a1a96fb043608949d182271e5e088494192e132c62364cd188d308020ff414c82a518f6466ca0c88df11aa4c8c73f8ced17fa0af4893965b2896479cc8d943320125b62c8dd44b163a2b4c9e891d111a20e4c01e925f02562d7c1f88bfd1fd6422ca5a9313323605dc9c08f472b7e5fcc5938ec130a609fcb3d98b31872346caa293551f523c94bcb91f32aaa597ab2dd127163a2b4c9e891d12832497ccb183f111a604ac95194352df6086c11293a3044e3cbc110928325c22364cd1840107fa0a645af82a518f6466c46f88d5264639fc6768bfd1f02596c1fe8401057a50cc80496d8acb73fac84594b52626646c9c095bf2fe62c9cc29967b31664f34aa2953511a20e4c01e925f17fa3faca5a8c391e8e56fc7d48ec130a6346c8c28bf123d230140e495af246647cc08b965aacbf597cb36512791a20e4c01e941924be658c1f888d302564a8c46f94352df6086c9d182271e5e088494199a308020ff414c919b1cfe449489388d10726234c88e93a32df6088494182271e5e4b84b5b88d10726234c88e803d286a5bec10d93a3044e3cbc110928325c2658c1f899a3025610041fe82992336506492f82bd26aa65249995127a57647a47f5908b1ee652d49898f471d814d56a14835103ee4c4c9c08feb225a) (ReplayFast.packedGroup 6 0x67a462e8c732912505495f8cc128ca31bc62c8c43228a2ff4ab8955104360b2c1d197c12cda292489490611b76067486596c11b125944a934dbb91ae04ac1f88b35277a57446dd934521ca5b9aa93d69b2ab145165f491449cb35234ba2959126b6412478b92a51cb2549a829c8d7328e123c46d8ebb0c163ffc0959053072604f409f9921221a50b46d3505395ce474cd04996b15de665cb4f91db17d266248ef8b3511ae237c84f8c7b214a683467688db189e2344568962520a630e45af967b279a3ea48158287091e182c43e83bb32365da476085a5294a507429f8df3063d40ae68d902aa0a72b9cd048ad12c4a234446b91d332d62bbcccb969f23b62fa4cc491df166a237c84f8c7b214a68346768c4f163a2c9c59e99e7279a414c305848f11ae4814722973111be683446d91590e32523484f8eab09864f249e09073200619844389037103e46a4cf093491cd2607c36399c6a0a7346c5af8c3933c63ea4cf54da7a066371c6d3502ba5be2c745938b3d33c645865f899e8b0a72cd446b8be92a8a50bcc2993372c762fc26f9cdf3248967ae5f899eaabaf233c247860b04365c9cacb95d7283f507c8b05947b28e1884467902b11b63ffcac590531c520a14797947702263aec83c919d1d860ee4196997e9c530b8446f9053328e58345739a0932d62bbcccb969f0c16123c815909f0c42233c46d958b338646dc59990a5341a33b46278fff1a362b9c8e9969f23b62fa48ef8c7b2152236c65e8ebb338a38a48198bfd163a2c9c59e91e32ede5514d059751187247b4792946f18ba31cca449415257e3304a328c6f18b2310cb368c0517e25bd48e09557273d414e57391d3341265ac57799972d3e476c5f4860b11be123c8159947213e188446788db2b16670c8db91df166631ec8529a0d19da313c75d8fff20a63cbc61c98d3233a63ac9f4505395ce474cd04996b15de665cb4f91db17d2182c46f848f2056651c84f8621119e236cac599c3236e477c5998c7b214a68346768c4f1c5267e468d8c3927d163ae1e88d1ab3f3237c305947b0fb21f5c92259c38b6e50b4902c2e12e6245d2904d7312b29651e8158ebb1ffe235c46d860b1f8a651ca16958b2ee6233aca3c18b11ae04ac1f882e111b60e4c2478ebb0c165cc48759175283a41b491895cb222601fcca388cea0570b8481555ad90a256b2815c8df213e40ac1428283050e2b9c8e99a0932d62bbcccb969f23b62fa430588d1241218743119205236e477caea862115a258942479a0d19da313c7ff99c310fa51fc1e88e7d33f1670ec6893fd214a2ff45af8e1ea7fb237c46795d510a2199c9bc88a720066784bfa881f10761f4c83893c927fa3f1c7eb91a93385634646f86d50dc21b6c36f99e110463f1c41d9070a7d32ff48548b1d164e2cf4bb791e32a8a3ea496f8f2534173044609968d2a1e1bfc38399bb297140ae57391d3341265ac57799972d3e476c5f4860b11a2482430e8623240a46dc8ef8ad12c4a6834ca9555786763b0a714c621119e086c83d91972b0d387e5f48d1b18f630e470f595391be427c31088cf2baa123c46d860b32a6237c43e871928fe227c22b93fd20e646a471459538c16236c31088cf11be427cca995d50c461874852848f19da313caab866726f2400ccf097f510764ff48399427299e46a4c13902aaaaf182c46d8621119e654c63d8be91872346c5fe8b5f1c3d40ae81592c0b2a7086c16599f09c3f59ec9e695451f524b7cc298f2517e230446098dd12ae61bfcae396569c534b4ca888e28a40b234424788df1d763ffc2e185c51d7a0a1cb9b87690eca4b24be98f2b26563f1275ec5b72e623af28a2d71d316a4cdcb2859c7a0e21e44ce39144ae3b2fa446d8c05316a59b495e9650a41323449048fdeb38313ec46754e588b65842925d9a31e61482661c88d1268631ec57391d3341265ac57799972d3e476c5f4998923be2cd446b8ad12c4a237c8529a0d19da236c6278ebb0c163ffc75584bf098a130c5af967b279a3ea49048c7b197a313c46f90a515ce474cd04996b15de665cb4f91db3312477c5af967b279a3ea48f6946f097e233c2618eab166a235c568962511a2123c3058fff1bee38247058e072a1e544c8b696570a7e2cf49e490032c7619845f899e918ba31cca449415249653948fe99c1043655447d0915eb38332f45689625166a65ac57799972cae2cf4b1d99892cf62fc4cf48c5d18e65224a0a91d32d3e476c8ef93cd1f5247b4a3788d117fa3014b368c4318b231bca328cc1257e346cce0971ca4133b6c2319209240a18c470f828732a650d436686cf20063a0429f8f2f2262555c880916d102e391c7aa918f1c66682aca9c4c3098a654c25f88cf15a233b45f48ae727d263449898bfd103e55149e08d1b25be50bcc7590533271387e2618eab11ae234424788db0c1641ccb9891a91c3e52348014e1f897e233c26184c511ae237c9f493131d7a5234b8f881f1c3e4f2478b8f2b1c99414e2718a489c9b39348a9524ba3520b2cc6a931327d168362029a0cafa7382c7039010b41b236cd048fff341a0504496837d06f25f4c925908d11a22d7cbb48c7b119e3aaca9e96b72b2241ccaee88dd14924d6c15d91a9059e414c46f88dd214a123cacb8bfd1872130c46788d1189e2b9c65e8dd328fe6844428866726f2)))) (q (q (ReplayFast.packedGroup 6 0x2b9ccb58aef332e5a7cc5d967b339e674440f9625119e3aec855955f306a63447928a491ca66574b208f8e9b8b2ff4aa28f251822304cb46950f0d8a1b0c37f99bb1f8e394ca6e59d18d826742ce7c6c70dc2673ac5dcb1d2fe5676637f99d89f1f2fc46e899fd8b6e4622ca3d6f7341a2144ca396292ce21a24b535947b28e5bdccfe88d1341a236c75d860b1ffe23742478f8f11b6234446f95d50cce21444538621119e3ffc8ac84c51faa207c3679003066a0cc449394cd317637127c7d92111be57543338851114e45642628fd5103e1a243678de7299a0b84a0e832d1b8b16cccbf928522e95bde46f96f711ba5304822d5db2d4d5bde5739a09328e683446d8c4f11be3aec7ff96f7341a6824573996b15de665c305904511ba3714b608f8f0faa66fa7c7c48f328e235cb0e88db0726237c3339a0d1d76182c7ff96c11fbe3becb6c87d533aa3d5446790310d9e3a94bd6958b0af63e3c899935b051a0af48af8ecb2faa39242998f4b299a39a49645133919e250c46b88db30460b1c88491331bc207d473a923f1e4602041f48fb7288a3c526e2da0915ce65ac5779997341a4d0c63d8cbd189e237c46e90a523a65a7c8ed8be93312477c5af967b279a30e47d491ed28de583468d885119da2b4cb12956317e267a462e8c73291250549c68cc128ca31bc62c8c431b8a13142618fd5103e1b0436a96849b8b182c8ac56f7adee235c09599212c3a0e4c170860b2ee6250c46788dd221a123c6d356f785c2235c1f8812b2546474ccb58aef332e5a7c8ed8be93312477c46d8ebb0c16234456896251df60ff420096d922b22d7c467967b279a3f74b7b94350532088411396fb1d965a6473a911733f637141a393132702207c7f893c1230a237494291e9091e45d4a0080f503865aeab7bd96b3312182cb7b8b5f2cf6456463d8fab199a32f46768be911ba429461c8fa923da51bc8fd92dd2782346cbf192b128a54b767d58ccd0c16235c1f882e12dee31ec65e90a523da51bc8fd8c39091e65accc48b5f2cf65b6420083fd1df604ac59a8ced17d2236ca529031106220ec96e935b051a0adc15e8e2114925624996964123ea2ff459e8d1b30b6614c8f98b1d27394b7646d94a518724294247860b05c25bdc5af8c7b1f5632f459a92dd17fa36449e281f7268a595c59e985318ba31cca44941519aa3394bf18d1b10fa1c6475f936b1cd241c47229894a8a733945f88cd533d2514a9cecbf1228936466c8967e9fbb233c46b807f1b4a3edab7bc4c722b15a166099684a88b3714c814f8f82c205547c7504591be32f457391d32d3e476c5f49a0932d666248ef8ced189e182c4688ad12c4a411442894452ded411663d97dd16be5b0468d967b0a7e6754b0f93cd208a1b0436a8fdd18262ff4aa2975123da51bc61c8f2518ba31cca449415271a3304a328c6f18b2310cb368c0525622fc296ec9431fbe5b6496e9822b28f237c3059947273a237424794c12b9a4f248ac541fae8a507a9cecebb11be6834ca388d7273a3ffcbc6812b32424c4ccfa8bfd11ba5304852848f18724cd457391d3341265ac57799972d3e476c5f4998923be414c63d8ced189e182cb3886c11826479c7d491ed1daa237444687c732ce1c6443890312c5a39a44168833278a45348388e451d353b5668d8ed52a3a440a76acad32c4a595ca9895451e4a3174c5f8c432cda3014ab18bf0af1b2374d0699470f7e2234247860b20621fac875539d91a24e74261978cb3f3616c7848b3caa632cd459e99e52a615f0e1f682cf2f854e7646888370a92420ca8e87c92739632e34598caa0a7131c3059158b28f651c46e5391ae4a4e42c2dd53530b658ea75ed285283a65fa958cb352562235aca3cbe915ce474cd04996b15de665cb4f91db328e3af45af8efd0c16237c2479053213e04fcce191b72cf64f3446d8621027a3cbccfc8d1b16664cd48548c7b214a32f4d068ced189e2c74d058b271ba22fc4a97935523da51bc72c8c5d18e65224a0a92bf198251946378c591daa313c46f90a5213e31ecd068ced17d22b9c8e99a0932d62bbcccb969f23b6651c75e8b5f1dfa182c2479053027e670c8db967b279a67e458e8b271ba22fc4a9793551a36682c72c92df26f25b0276acad31daa5894aeb965117fa5564c5a97089cb330e47924ebd85c22b9cd048ad12c4a2344829862111be188c30e909f341a33b45f491d332d62bbcccb969f23b6182c7ff8ebd050e30e45af8efd1cb24ff468d88d118f6237c8528be9189e429c8db967b279a3ea470f92df17fa55c479286db0dbe65747e38bf1218e36ea75ecae734122b44b1288d120a6123cd068be923a665ac57799972d3e476c75e91b723be654a6ddd6571ba13966aea976928fd429e468848f11be170c2e297370ed21d9496497d3214e3caa829c2e120a55906b2b96411e11414e30590532ee6233a829c8d711be651c46d8ebb1ffe414cb068e59027e50b4ce2903323c9396646f90532c1a141c84f9947214a68346768c4f34123aec7ff88d115a239641418c3916be36ea72cc8d111be414cb0688d7213e651c24788db0c165cc472c8d8304424792b60d1592206130c3e995ac9b7731ec65e8ae723a665ac57799972d3e476c5f4998923be59ec9e68fa923da51bcb128d1b166a235c46d812b163a2c9c59e99e317e2) (q (ReplayFast.packedGroup 6 0x670c79791b7233a634cc8098f517fa5c948ee91e72ea26692902c0ed1e51620e6768f3d11be5bdc71c861d0c466704ce78d1b0c42233c85488dd213e31ec33d928b214a123c61c8c4f15ce474cd04996b15de665cb4f91db1d76182c7ff98bb2b72620c9028b3333d62c745938b3d2ede47749f488cf11ba4a2c3cb848f0c163ffc1c9821b0476675cac485d90bbe176c1aa962f1d0a382421f99d31ffa457c75593df01ca4594ab497db2ff14fa65f393e90db61b7c1d1822d127a6484ac39079301a432cad359eb8c16237424788df2dee4a2c79e9205166638e430e8623338233b4ce7988334122b9ccb58aef332e5a7cc5d8d1b2152427c63d90a51872313c8e991db163a2c9ccf58621119e427cac886230c3a5b9433d8797091e182c1c99745047e5624b9983550bb2176ca27959710463dfcb17544f8bb240f43cb848f0c16674ca0f92b51e561aa4a2759eb97ce477c59e976f279a2d7c7d48dd133d5569ebea94cca40b16dc9024f7f905e3dfaa27c65b22cd620e46e8797091e3aec3058fff275a674c738917b250a5654a5c897f2ac939c619d83373241673e31088cf0c46187446e88df213e31ecb7b96e5251642942478c391c72426c6278ae723a66824cb58aef332e5a7c8ed8ebb0c163ffc9898851109a1b7436b992120e204ac7e391b70e3a673c5f38393299e39c4c41823f04765642c41c8dd091e182cac4832f2e66620cab292b4b39f1b845fe8d1b23be479c7d492df31ea673ace0c8dd2dca123c43e87193382513c9d84f3d91ba237c84f8c7b2dee33b494590a50f2e123c61c8e392136313c57391d3341265ac57799972d3e476c75d8fff11ae6624cfa812b2c3a0fc45fe99212626482479e828505060a1c79796f92a0a670468d8b1d2b4e4e8c5f391df23ce3ea496f8f252a8a2d7cb3d55a79c723ffc75d8fc50316333446b812b32424c4ccfa8bfd11be5bdc46e928b1f56427c63d8ced197a42943cb848f1872426c6278ae7341265ac57799972d3e182cad38eab097e4d648988fdd1ff23de45af8be702ba05647fe96632a864f2a79ec8dd213e31ec676928b214a123c61c909b0c165cc471d8f3d1a3663d48ee91e71f524b7c79297251ff26422aa1cdcf0685670646e848f0c1621f471d8f3d91ba1e5ca8790bb2782674a904cebb1c723ffc09599212626237cb7b88dd251658743cb848f0c16581c19693ad33a648241428283050e3cbcb7c95951cfa569c942829f052a5ac49e296692c3e539486e90c39eee430aad3cfff2482569c79e95253381482642888dd0f2e123cb98920912fe1c6caa195651f1a13c470086a51faa4cea9d6c4c509865a8a75cc22f1d71561e4678ebb0746648483c8d9f2b0d60e642896a29b3f233c165930d014a367a7bac67b2af945b6b1f93469c735bdc468860b1c7220f4be94e3991be5bdc71c8f9d306e45b271cc8df2dee237471c88d108863aec7ff92891e5213ec467809b01da3edc7bb94371f3a3cac41e8ebb09f63ffc467809b01da3b2c8d48fb71eee237cb7b88dd1eea23843cb848f11a2110c3059839270e4eb48a0909f2e5d45068a096ff1f4e5e548a9516d898a23743cb93c91e2e1924b3457958e6e3e3271cc8dd0f2e123c46884430c1621f438c8ff70c9238e4bca8e0b33a6542429f93c89c7323442a28e3922d942c63c986f32161367e6cf90e2a72b131c9ca4f7591a25bdc46f860b1f3a20f4be988dd0f2e543c47088df1f3a182c468883d2fa623743cb950f2dca123c2219011306e3aec7ff82e11eea0a1c9478fb52cd24a14442864927923ca48d0993f0a4e39dca558e691afa39f48bf8f2f1b663f127bac8d1107a0b8446f8f9d0c165f4c46e87971e56123c7ba941d306e19ec221907f11ba182cb468797091e20f433d84430c163fe493686c72ece1af49e286490c9e55bc9e499d8a0ff3dc4956907f324a3e9c79486c51c3a454479a8f8cb3b33e34794550f91ba1c64bca568d898e4562ce8d211321d6196ca09864a1bb5bac78b90dca4db3aac8ac5a0d906a404c41056f791be182cb7b88e111ba21f487993c122b167de1bd8f62ab9b0894cdf5947af0a3632b7bc8df2dee651c46e860b091e5304ae696a6b28f237cb7b994733ee2374aea90a5091e30e49a18c7b266a3eac65e8ccd17d22b9c8e99a0932d62bbcccb969f23b62d7c77e8621119e68346768c4f0c164564262947f1a3662ecb3d93cd1f5247b4a3791fb2fc6339466a9415291231cc62e926d341a2fa4b7b994733ee30e45af9a0915ce65ac57799972d3e237446f95d50c164564262947f317659ec62790a5268631ec65e8ccd1f56346c67691d323b63bf49e68fa923da51bc8fd97e319ca3354a0a948918e63174ce899cf10463bec24786230c42236ccf085770af620ec7f28bfd2a8a3c946088c132d1a543ccec526d95a65894b2b926d17fa5514d058f24a4db2fa446d90ab2e1649b27f2c8cf11be3ffc36d86df04360b2caaf97d52da63e84a66915f112e3f926e2c15b029e3f12cfbd9471f5632f46668be915ce474cd04996b15de665cb4f91db16be3bf4b7b86230c3a1884d068ced11b6313c46f860b11a22b447ef976928c63bec2618c7b11ba30e424790a533ee346cc5d967b279a3ea48f6946f23f65f8c6728cd5282a52246398c5d339e674440f882333c220ec8388dc53412) (ReplayFast.packedGroup 6 0x1b5c81d56018cf6195441a87850e2a5804c74921f26fa483c41094491c4d47aec1d86e12ebd662e17088df11ba453479c8a4b239e2c748e891b71e0642a459991d929aa0f8c9cf83ed2b72313c61c8d1b214a23347ff87bf0fc61f243e596cb266a662c5fe909b2c365aa44678a6132b631ec04d99972cbe2d7c59391dd1ba2479cb928fa91e4a47b462e8c7329123a8c8f588df11ba1f2cb0d88cf0f925aa43f196cb05c22234b9551eba0263814573904d2ca255645f99945188631646379465260233b48468fc4ae57121c92b972ab31745343f196cb0f961f24a6a8317331647ac3e5919d25b24a0c73a92b3322239fc15e90132a823804a4e56cb91a218247379928a29b1f1ca3d4fc99c6e203c40585d90caa2234721861d0c4641047e494132f6555d614388cd013639f422b8f2f1e5639ecaba914d1d165b2a998c6df0d961b6caaf8eeb1f8e4ab439c8e0726615cae466809b0cf6223446f88351ffe39fc243871b2e565dec85a8f431e5656441578e07255a08ec11093a32df2049c89f97bd283a58b4875992101924022bbdc4870e364ec2b54d40b2e19662e41a96ed0d0651cc4678e772e4e662a7e2c8cf1d623aec7e2818d2fb65aa2ba6c8350cf63d0c412884d10a61b5c36e8fc70eca1da47958e091c16381cba6879520824b94303977aac035804b864ed996be5562b0dd4c129c951260a09448a1ff08d49205293a52643fc76d961b1db13cf6170953d1cd94a5694a82f128514e267ff9313324139b61ce83871cd95efecd197bea9235244b1cc649279162deaac98b6a58f238444d92c6b01f50b49cf526bb2122fc27fdcffb244e4902750cea12c2d5ce67e9963ab0e719ecc3950bb80fe038a939c8d7114e49cab50d2a12d4140366fe900cb0e761cc4704e4bab165a62cd8cb3533613f96784905b2cad469608991a4b0eb236c10d826f3331682696c942ca72b65accc49531266a23445688f0933cd590ecc499692cf6590ab4cd61d2d3239d29e3d28b287d6796cf29558ad0b1b1c3709684aa63595ca98583b845e1014c1d59f7967a616ab7bd9273241634e467809b336d4a2e46f928b11c2634c44f949911b9634ec6996f71ffe235c75d99f6adef5bdc94588e1278e237cc47867b19da4e5463d8d192136313c5739a0932d62bbcccb969f30ea3f94854861d0c464dbc61d8e4b266a42ec59991b72e72131426193c130d22d7cc58881f24d62b4cb3d980f2c4a58e49c457398c1645629c4cfab197a1b845fe91e71f5247b4a379389282a52246398c5d1e4a5c94b798b1d2ca142ee725928b11c25bdc3058ebb1ffe04acc90931321764f048ac4e4ba5162384b7b860b1c9623427f2d28b11c25bdc3058ebb1ffe235c0958e4b11a2648498990bb27824562725d22f27824562945d8d3080a5bdc305867b251620d48ac8821098a130c809528b9f5632f494586210c461874b7b98d31c964cd446f8b5f0cf633b484d8c4f15ce474cd04996b15de665cb4f91db0c163ffc77d9159268613142618c7b3072333446e848f214a5b94a3f8d1b317659ec8ee8c391fca19ec46f8ebb025617142e199fd32424c4c9c090bb105e394cb9c4fe59fca6824573996b15de665cb4f98bb23a6476cb3d91dd1a363eac65e86e117fa479c7d491ed28de47ecbf18ce519aa5054a448c7318ba3c94b928dd1163a2c9a7f2c8231ff220bc56996252cae3744a568fa923da51bc8fd97e319ca3354a0a948918e6317479299e92e4a2fc45fe8be70d5e3f92945d6f731a6392c33d8ebb1ffe235c0959921262659c49458ccd2dee634c46f9a091ffe3aec7258c4f1f5632f446b812b32424c4c84d8b5f15ce65ac577999732d267d45fe91e7331259ec676860b22b24d0c85d8ff9278231ec5698d1b2c4a558cb92975111ba42948f6946f23f65f8c6728cd5282a52246398c5d18723c92945cebb2dee634c7258fff11ae04acc9093130cf667549454e4b8cf62344c1b8443245e3f7c41e93c92322392c36386bd0f2e2372945d6a70fa642eaa47d5db2e3e523a71cc8d71c8a572c2f958d3adee237cc698e3911be5bdc46e928b1e7a0e240a08cbd214a1e5c2478c392136313c57391d3341265ac57799972d3e476c75d860b1ffe0b9c75c8bfd073a3d8ccf78fab324239b446b8b33236e39fc142909f17ce42a463d91df23ce3ea48f6946f31e62374247860b10fa1c64a3f84572b2963ce68d8b1d164e2cf4bb795451e4a31746399489282a47f4c7988dd2516123c7388331339e45eac79cccd19aa33948339065268e3304a328c6f18b2310cb368c0517e263cc9cf90e1065e673eac499c1a50a5d4e46e8797278a5d4c9b64f3d91be5bdcc6982e111be5bdc46e928b1f56427c63d96e50cf633b465e90a5091e30e471c909b189e2b9c8e99a0932d62bbcccb969f1d76182c7ff8f3d2152188430e8623119e670468d99cf31060a1414182872df23f14ce19883050e33b479e88df2dee187431199c1339e188446788dd2baa1e5c2478ebb0c163ffc3339209114e37549d699d3251e587c74e96eb33a23ddc7009457240a3edace1cccd3386562c5f3952504622ff458e8b2716be3b22a92c8dd0f2e3ffca92924130c205648af882321763824ac9882f2a2e41c4c8258d391ba182c4708719263e3d7492259c385060a14b7c90a515ce474cb4f91db1d76))) (q (ReplayFast.packedGroup 6 0xaf4cb19620b1b75d94cc588db119a233c46f8e070cce21443df8e3d11ba5304b1488a731b656ec7048e0b08ae3a3478b8e77093e5454b9b87a30d9e1eb43b499e4ab772334cc588db11ba5d944678e3d1c0e2144c6d9629057a237cb06958b007a5304add902911be199ca8a86cf2ce140a673b90032052075446f8667111a3ffc09599210666551c837962b1baa58b409e93c526d255d2addc8cd3316236c9919765119e557c5fe88dd1c0e1efc42895bb23ce38f4c6d8ced2c5242a446f960d16be4cd48528a4b239e656c53099973132313c9bd8c7b17d22ccc8db8d9b2cbe400caa28ae720525d4456991ed301646ec9f18bf1316a582472c8c4518ba3fd463994891d8d67969dc8824ab77237c45386671822304c36298272b7649342a893609d8f2b4c68d8a4b2c12311462c8c6f28ca4bf495f8cc318722c7476358db81365cbc089925c9b37237c45386670e36127ca8a8dd51d3a1b14b704e07919a662c46d88cf1c7a381cbaf88d703aa04ac9c4958b2ce250b46cd4e3d91a218242a48837259638f2703c8df11ba4534cc588db2eca5d7c67688cd119e2d7c99a8d1b2152292c8e7995b14c2665cc4c955f17fa4dec46e932317d25d8cab5967b279a55147038c1331b6679457391beb3cb233446f90a5189e557c5fe8c7b166637445f89355180a47b472c966d18ba6794c5f58db919e562c46682bd31b659941429234b3cb3114cf296089c0f1b043639670b1b7562ca168f38a2d3212c4169168a70b11549c298db1c5e237abb2d76508b25d947058e07308663244685843919a662cc21976511ba4a54467974d11ae075470688db1ffe1a2c46f96ef01363f6cc3c993728d20a3cc405295919a5d94c2188dd252a5d94c2188dd2c52115c8d18e7728e6237a94ac8cf11ae075470684570d16468ccea8e7711be3b3494a96eeae9b58a422b91a31cee51cc46f52959eee3c3abaac8df28e62144baa5843aeca382c7039843252a662c46d975f2e994a5646b88cf2f4a01fc09581d527120fc47ff9294b0876324468574daeca382c7048e8d11ba237ca39927d91be1c5422b868b20265a4c818927d0dae214c41996b9a0e26022bb2d98b2eca5ae4cc5974d11b55d96468860927b25d942689842ae9b2144baf9692ad735ae44678fff2e9a235cbd281d507e204ac03f9389252b1a2cb49992725295d36cc588db2ebe5ae446788cd057a00f446e888d11be1c54b4986d730124da479559179e5e5352bb1d65715ce46fab5cd6b911bd4e169c297629b031b84b4956b991ba48ac2688fff0d16116cb0d90130a864464c9397ad1d6138f6bb291009c834b8491858c9906e6322bd4ca4b238a2334b2897a89fb748b4bc4588182820ddc1b898811fb55d9670097651dad667eb38839d02820612ad1d23d2712207ab32c2f505ee5efabafc39d05e25122791c455340165d692a9974aef32144bbc58e98f0a63a271bcb332ca22b9c8df599b963a5cf2746c6070c3a175c7464e059c0a1812c64c60931915f4e8fd977ead973d0c8b350fb9c1a43eacc5c8cd106a237ccc588d707e2237444686552d960b8483797d311ae0fc4170906f2e5a19544468835333619ec71b88d702563c8c0ea93892ebe62147594e37919e586c2a194830fda38dc3fa83552cca568abe9c8d10c12152497c97d306aa667c776908b26265d7accdd19d05c20fc41d192d9210e58ac18593e721155b2e46e998b11ae0fc492f87c70f7e45f48c287e306160c5cb65908b2c5a666ca16598b91be20d446688dd111a1954cc58285050e5cb472088df11ba223441a87e31c7a1f2c3e487e30f7e662c141828505c2237c46e914d189e30e468d90a5111a292c8e788cd1ffe4674b7c8f2f250639f4b5c92d9248243fc6c090132c222f9c5fe82a119da121c530995b213631ecccb8b5f322e479c7d491ed2e9a0fc48c2992921d60c4418c8dd6ae9b292c8e79899236e597caa28f2518ba31cca448ea3260251946378c59188659b46028bf11ba22c745934e3d91a21824be98e3c9c833904143972d05c23ffc8ce8f2f21fe58c4baf974d2626582c409908b1f91390646886090a924be4be99457220a39bca2d8e410ece3954b34977b1f8e5f5c8d48e812192489cba64e3d9cde404ca6ec4872ef61d9ca6e598b85c2237c46e888d106a2334c06998b1c7a662c17088df11ba453479c8a4b239e2c748e891b71e0642a459991d929aa0f8c9cf83ed2b7260346278c391a36429432a888d106a233499a91eb17fa19ec84d960118f65cac90796290a86520c3f68ae71d4a2bbcb398b27167a5dbc8ee91e71f5247b4a0c88cf209a026cba0965116be5bccaac972517e665147928c4318ba3fd462c8c7318de5224a32930119da0e74c96572b91be0b8446e888d229a662c6278f39163a4e7c1f694d507c647acb008c7b21362ff452591cf23a246dc78190a916664764adc8c39214a2334b0d88cf14c2656cccb965f16be2c9c8ee8dd123ce5c947d48f2523da317463994891d465cac5af961b266a453468d90a52152292c4668fff2fbe3814573904d2ca255645f999451886316463794652bca233c04d81411f8957966769631260138f646886090a924be4bde90512fa6515c71e95e5205e5fdc7798e6f1caa624cbef94830b725cdca668735235241cc95354198c4250644ac92a91f9e) (q (ReplayFast.packedGroup 6 0x313c58e9369321a4294b8c8b272b465a246e8955923ce5c945f999452ea239648f68c5d18e652247518c4f18f62ff4baf8ced2c622fa4b048c4518b231bca3292fd257e330c90b8c39242543ee46d88350cf6195487d88d710a21efc46f8d9b0cce229cb75982530de1b14c135293a7de4a4aa0cd30130fe2144baf9692b21b6264b6d98f4a6034c0446e52f7aaaa4bdcb4e91bea603237c703888d260224c4c86845b2c3648ac2a187cb2832381c46f990d2c361f2c980819d2eca23347ff96fb2c9263dcb7d975f119a0af481888cd03ea6332a0cc8db106a195417087ed06aa3bb4845931325d9643652591cf1c0e4c0458e91d116be04ac0ce819f1262237c8529765119a3ffc4678a6132b6026c0ea990d332e313cc69938917fa4754bf998f52d5e236c5f388350cf6426c17093cd2a8a517cba891ed2832236c33d883528be233ca60888d1ffe069cc858fbb235203b48ab92cf0a8e483c2ec9257250e39dc700982529161b0c39c87351f8d5066a0c978b17e23014b3690ff073a50a4cc050ff98f633b47ba8d1b1872546aa0ccb492d2e06846b956af833a5beca855301911a237c46b930111b620d433d86552d5e116cb0d922b0a861f2c907951f05c21fb475283552832437ab57cc39119a5d9446f88d72602233c62790a511b6426c52591cf1e062ccc85491d917ce656c530999731325b6c8ef98f5279a5abc87f92c317fa5514ba891ed1e4a31746398c7b29123a8c8a68d1b199a4cd458e95a3164e2cf4b798bf1180a59b46218c5918de519497e8cd52402525c90b92132e962d7caac541991ae4c4c37083472956506287fcfff119a5d94b5790ff1c0e237c46b9301119e313c52591cf1e062ccc85491d917ce656c530999731325b6c8ef98f5279a236c41a867b0caa43ec8a68d1b214a223463d8ccd266a0a0c1438c3926625bd4b968fa917fa2d7cad18bf122c24e648f69559316a3174ba58c4318e6484c7fa94b729123eb490b97d2ad5f30e4466976511be235c98088db17ce292c8e7995b14c2665c676914d1a36429499a8c4f1496473c7818b3311ae42a48ec98992db6477cc7a93cd1f5247b463d8b1d2b462c9c59e96f317e2546cb578b5f2ab14c0646f88d72eca31ec99a8a4b26465d7c980845908b62564b0d922b0942404c5738b5f189e473c577967311ae42a4c4c96db31ea150c676914d1a362ccc8528b1d310e2b4cc8491c5295a5944aac8bf32a5e4d548f696851872546a980d7652ebe33b446682bd007a4c8c46f88d7229a346c85490a5111a31ec99a8a4b239e233c530995b01364da4aaf9997189e2c74b8c8bfd16be6264b6d8b272d12479cc7a8dd12e4a5d448f695a32ab22fccca28e5918ba31cca448ea3260251946378c591872310aa8dcc4f33d2310c62e8ff52a355a16a23968520c240945f45649850a3cbc9d19240b0bb2b9c52588cd238a5af4b28945930ba5922ad1cb1d119a2ccc525965115ce4132ab9ca4b119a59b4c388c1118265944ab986ff2cd646fac46d31b31193e7e2ed8f9ea58b522468d92c4aecb5d9446e599f9cee404c325955aaeff484ca3292172efd5d96c3f8e07119a5d9446b999f2ebe568c3e5961b11bd568e34584d10256568accfc8d70256233c0ea9389033a067c7ff868b11ae233c0ea812b333e061c0c5958b31a63cbc8cd910d246a5382c3fc8db0d0620d4c3f8e010caa1e148a186c70d8a57dc3e587c928163a82afbd5f711b55386a6d8e789ad304fc6b45765919a0af4bb284590c42237cc49961b241e5a0ca7096d4aecb5d7cbb28e091c163a3446f947324f95156306883328a95d9646688cf007a223415e809b26d2237cc4997191cf5381e46e888d1c0e5d943df998b11a218242a488372596256446f961b0cce587c79595fb092e454c8a8871d315145a646f88a709421884b1490f111b6086c01e82bd24a2493c2eb96e11c1a382c22a91692c2219947e695b320e21834a2b56e1a4e6236cb7083932a55662ebb28e07119a662c46d88dd1ffe4f6446b8ee311be586c740996324823cbc1f8939e9dc72374bb2960d11bd4f66bb28e072b6a2372bb2ce0711ba662cbb288d10c12152441b93d9259644147008ed708a63b8cb1e88df2456586c8098f551c66446ab1ec95911a218249ec8e010a9220dc96588df2456586c2509013310d5386a709548b10f1824c43901caf7f0af479797beb3cb2b9cb125765b316236cbb2975f1c0e23744668fff08b62564cf288d70256237c915961b20263a048cd950b24823aac93b962b2c7a226481896812476568c44893b90a061b343b28f82b3cb292c8e788cd3316236c46e97651c0e679452f8ae715de665cc4c895908b61164baf8ced007a4cd463d932317d23ffc854862111be4294915961b094245348098e81241e346c627917d04362ff458e8b2731b2668cb1291bf15a6377c3049886b347668cbf991e71fa62cccbb78ed8a2fb542c92092771e5e45f4c0698dab10f621cc4b58d9a74e35d4c6c58db9e42625c95a4ed984362ff4aa28b1d2ea259448f696f317e23014b3691e118ba31cca448ea3260251946378c59188a3b64b0458d9982254cc11c848d0bb66362cf2c50709fe237cb0d8e8133ca026c15e971731b64342cf2c8d10c124342c6dc0cd2011381e466998b11b65d944678e3d1c0e636c46b961d2b77) (ReplayFast.packedGroup 6 0x3e96305982f2eab4a2c7025437898650daca5c8d7033a5744ca54f379e6e5e6ac07d80f11c15e2657396bd2dce2d245a5989f2c1217c4b4455fb809a67d475d8eb0a49f014ccfa51b597fa2984467966d30e250f48da4f2397fa29844678c05316a59b4a1e8f06adc333347d58cbd1a3630e462797e4a70b4c2c37594b529e941a620083ef20d145a6b8588ceb0c75be4c314e07997a346c6228c5f18e65224a0a938d198251947038c6ea4a3595cab5967b30322c74b9c5819a1362ff4aa29751199a3eac65e8d1b17e256c46c29819214a313c96f541790fa5c7a99fd61b267d6676965999cabc332f48ef93cd2a8a3ea4af09416a4f75dbc85499e6a82f32f4a9b9633282d3b1646d883d1d893dae8289518aacf559c8174d7994c22d7cac091bf1af25f928bcc8db22f2572288fc3550fd93906bab9738a4cb0b7c4688141025648fc9a792651c82447a6b4d67b2fc95ef696597bc9d5f474c8ed8b1d1d5d5b765f388db17fa426cb6e595fabf2657cca150db8c4212fcbb090db2b914c0656993d1313246dcb3d9971197a3eacccd97e49d8b236c3c28ec4a847233c9bd8a61209a66526bccd792a696106a9486092a3237d46fe848d0bb64074a838575308160265f895b0a437484ca3292171982486ab1fd63f271952063ca9480a473188491c59f784f244aa906cb332419602e573980a9fcb473c57797a1237e3f94cfb56038d425d2a86fd43d2dcd667e98e8e76a9ff37448b05513a66e544ca7f500d919a12fc6fd900ca0eb52246219415298b3164a62938c9fe71f247f951b19dee66526c2d1e11b0a5c526f6cdeb1bda5c4ab0dca770a5e29d2c6ec13d31b9577e1379062a923236c3cb94912bbd622e3049158a7eb18249bc96c0afcb52b488d8fa92fc9617617099270616422a6bcd73920b64e5a6b7cd6f1af25a6ca9a57a995ce2ff4bd496091af22ff4b04985d1ae24fd2ad2cb491696627c2f895a49e2706f48f44eeb839248ca72ec83b2fe9631ea6998e6aa3f088482e55298c1237dc6ff9528b08f52b4c23911b97fa5c9488252ed8bbe461ac33c1d529be619a903cf11335239e282ec03d072607d4afe533d86024cf2c66d8cd32393b6e7b39174aaf34f04abc4ee58fb21f5c77255798fb23b04801931cacfb3eac65e8bfd19da52b4b9291051f5259f2a23cbf3180a511a840cc391e49611e7d492deaf3f181cbcf5963ac3a658a7c4d2171f114c5646888cd11b60af401e919b2629627e5a5989f169135e66bc8d772a6d664e6fa8df72d1135c66fe8dff2d1135be6b78d712a6d663e468933515a6292cc0594ad1f524b7ccf4998f17e54ea6c25988f11bd632e46e8f2b2ef55f66c148ffc9c7b4be41aa82df1dd943a687482df295650a2882cf2529f24582cbad84b311e237abdec88d0c121524bde8e2532e94b4646b994d113e4b42bd0d7a11dfd660ecc188daa9ff53fc9a25887acae2d7c6e84e07989e3162700cbe72d1e4184b8a4e9da4e65f5474e584bb0962344b0c8e011c0e621c0ce819f12622334c2588d129b242dc41b86090a92441496588cf1c7a19ecbec88cf03aa3ffc92398cb24da24b41bc99b702564ea4c14942933255f6693a97d901360a0c17d972f2b22611c46e949521013806c258e012c322342700d84b11a2237c30494d91c0238f433d957911ba234441b86090a924b2ca6c8e011db6417426d8463240e58c4a6092ed292a5ef473b911b2a3d55e68ac84d33419621ec2588d10c125dccc4388df119a235cc2595791c0e536470088cf1c7a2374468860928ae20dc2a4888d29825ef480997df28f24be4740951f05ce0d54c63972f073a3a9432d8e5d1dd60d1c91487950f1e52ac1e082af1e261cd4c45588791be235cc25988711a220dc30494d91c021524965961b11b9621e46f88d72af2612c71e88d1106e18242a492cb29b2380476d905d09b64bb446e561b894225642a4961b3252621a976c8d12f7a58c44688549111a0b84a6c8e010c12404c97691b12fbe4be498986d70dba547c1aa8ea5068e52aca6685c121a155e6c2588df11ba2344abc8e3d29b238043049075333e483c86f88530dae580c41b87151afe602283ac4d320ea508ac25d84b30764c04b1888dd3096236c46693011c0e35a40ce819f1ed64b6479788df1262583446d839324f659daa09c78b282535a6c25983b1ad2236cb1893009ad32334c258d692602237446b862124a258a43df888d22d20af410d88d70c42494401e938511be5bb4b70516991be45a479184a124e620d4b03924f2bf6534c2cd98e69ad3235cc259301119a233caaf8d692e4e0a1446e97892ea9612e980984b1f4a256422d987f1c0e43ec0ce819f260223347ff96af2c924a0c9f38ffb11ba6054466803d10a2237c8789a050a86587ca6b867b24b264ac96053e791ba381c87d9301119a61fc0ce8fff2d5e4a0cb24996311be4f9cb1888cd007a0bb4c8a959cb097612c46d592b891a64aa7d2d87f1c0e43ec0ce819f2602233446795bb11b658c491388dd2c424e2c46d88350caa3e94700867b10a21efc949587f91ba61fc9808e0721f606744668fff32c6490491f9779283200f4a6b541990a25a4a87dc8dd2602235cb1490fb11ae4c04ada88cd11ae0af401e9323283231ec980937f1a3622348548bfd266a292c8e788cf32b6026cb398b5f11be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x489492a866725f25f7c9cd94a332ea1fcc7be522591be48ac46886090a9239bc912839d11be48ac44688d10c121524737985506aa404c97c522591c2489487a50fb91b643ec9f551a598725f929f5c8d10c126674bb988ceb33b237cc4782e7333a3acc9f5599da7d65cbca3681d50136237c117999d309646949138f2f01025c8c7a091a90f5e400405690c0b33b6674b975265a85a49929f5d3eb311e237a87ac8df0e32152444690f51c794fae17393eb11ba5ef49f588dd1c4a5cbabdec8d10a92182473788452f79389646888450c121524965839d1ebe52d444698550caa237c71294951de640bc9c196cab33b0e741f8812b24ea08d4119999d1e5e4cf46b5599d873a61541f8830b07bd449e3d29126a7d74faccce502fa5963894a4a8e7ab33b623c46f53eba7d6234441b88dd0a92182444687bf33394fae46d8f3d2e5e0bc41ce88d111b6182409583f12852422c91682bd11be4004b5b93eb21da40bcbe89720a1f7237cbaf988e9b2f05040ea8d96ae5f237cb978405311d5cbe46e972f2f9a43ec468572f91be235c46e8fc12e5e4b5c46f88d711ba3f04b9788cf0f5e48ac31084a1111a4d9493c975f11b620d433d90db32ea435470b940f11ae233c31088df0a8e390c9b887eca81f3da4954851b1f3e52ac45288971d4a503ca5a86eb315e3e2c8209930a6cb237c46b88dd1f825cbc9b24fc191c2227ca4c572f91be2374b97984b1f82491c333809b0f7e5d7c33d883510a21b8ca2f86e9249a5cb43b5848d0e3a467caf3524da49a582c7a15247aebe236a7e0c8df2e5e199c46e888d11ae234430485491f82491c91188451d2a39bc73b8f17093e121c2d785dd27da545422087ad0f46441a923d72f11ae234446e88db248e4d42b97c8df11ba223446b839d05e25cbc0a092792ebe236ccbd867b106a65d4a0990170c1a433481e97b91d0e5cb424c876b091a1c74af392290d3656441b791732b86150c9188f171dd217dc7a257b9ae5e5d7c46d88df11ae2374446927932f620d4cba97b9202e183486686f30dee181c33d941318f630e484d8bfd21522ccc52591cf1e0647645f38ad31dfe62648db91df23ce3ea499a8ccd214a3d0c9cc854715ce4714b2b997d256e5b745f891ef2b62310c62f8c7329123a8c8fd98e10fda1f1c3e487cb1a36313cb898c59227231bcba5977e9e8b402c7908ea52851638646b8e430c466382866d4a902825d7c46d867b01364c2c9569143216e48a43c790bf25e244dc86680e92ebe236c33d946d073a5f0c178809b07060e2c75699af1e8a50348cf81271e5d4336866988922e5405e46e972f24f25d7c46d867b106a504c63d8c3921362ff446b90a91666237ccbd8a4b239e3c0c8ec8be72f722b4c77f9899236e477c8f38fa9266a33348528c4f23da405c68d8ae7238a595ccbe92b72dba2fc462e95b118e6310ca448ff518b231bca3292fd19aa4804a4b921724265d2cbb99138a827236c44688d711be1c543c2947328265c34c7499832522135437a903d2f661534a1257b991be5cbcbaf88db32f665d441a867b11ba49e444688d70c12152479f97b922ce2374a9488d6a2cf54647b48f431e5639ec4b987ad2616459c731880d2f3e4102b97d72f0cf6235c46e972f2656237ccbd997511a23a5442286550a9218244468f3f2f725374a8c8f691e863cac73d878f12e61eb498591671cc64b948c454dd91ba235c468854911be2234304972f29ba39bca60920f1ced4cae46888450a92182404d888d11be0af411292cb29ba5ee499587150f4a516a995d6b7224e1c74a2d572f91a21524304839d0136237444688d711be236c15e8225106e4b2cbdc972f11ae18242a4989320395cbeb5b91272e5e1c74a9e81272a2239ec995912ea8b739bc46888452a22404ca2d92f8a6cb233c46b862111a218248764fcf8c12456296bd5b5119d4d4646f866726a2612c04d82bd044a48b479891271d02545442890030dc5624646b88a724e6624270bce1725ad4aa646d88d7119e12843d792a91f9e3da496bd2d725595ee66fe97b8b0974f1cc25510f919e1ea49c48eb52ba255ec8874f27a38a611456952b796be3742a12d425256e39daa74c8d7112e53a289cc8cf26f629845af93e2a27b4f8ca2356c391ae04acb614d9d91ae0fc4cfa8053336a36746d0913d227166d691a90591ce9559e2ee8e929b63235c6d48db12acd388e5fe8be91c46236abd7c5b30b6a43da973d2cb0f4a1c548c48ef3203a16cc2da92e6a7d70fc409588d10a9218241ce93eb2f5e39e403f99b5033e06747939364b36b6004bd299b511b940be2e285c305e20e747af94b5299a2372bfdc8dd1872310cc5f572191a2182484684c709a613542a488df2e4221ec39590ed2ff6226481788371c8a4404965918f1dae3adc316572191a20e7417883f1025650a47af85490c125c8441b923f2f76440496590ed1b9a60a476b8e47302a114c712902f1fc2480c71f8e391cd6463abe8c8d109a218248ac572182563cecb9097d0a34b06748d24e239c464cdccd94eb5919e134475a50fb91be60ecc47587fb2ca08cc11a97a2a0cf33345f38fab1a3632f4b2b8dd117e256c46218c5f18e65224a0a8cd519ca419c8329347198251946378c4f18b150e69e094391d813a5e3118e96b20f116428b9906b2fb235c59990a932f9) (ReplayFast.packedGroup 6 0x66aaa72c8df333a2374be588db2cb231ec8a68d1b21362ff45258e6f2b02479c5f38b5f239e4cd4cad967331322b9c82696572ad659ecaa29751214a2c74a728bf12b6236148f78ced189e3174bfd57cbb33a237446f988f1cde5e6c1f8812b119e026cbe593530d1e64a456982bd277e250c345943505620b1c6278c7b149656045af91cf266a656cb399899277659ec5fe81d5007a37ac58e900517d24f34aa28b3526f629848528ced15ce4134a1199b117e24d54c5a91ed1b0a3174bc48c45317e346c1e697a501a20314c90975920124ecc1cc81c91ece640ca808e9ab25364a4841535391be6674c478e6f2f365f2c1f8812b119e026c0ea82bd007a37ac9df900521af10044a183fd07e204ac04d81d5057a00f46f5958b2d8648d4c9390fb1ebe422c83e82a51d5a5be4bac8dc721ad401646f999d311e250c73788cf11ba530441a867b20621f2cb5490fbab165b0c91a82bd03aa026c09583f1324e59c4c90942920fa3d1c73c813d3172466c87d53bfaf36237cc4783f10256233c04d81d5057a39bc01e97cb1bd6588446f999d311e39bca4388ceac430af40ea809b11ba237c4468e6f311e50d43459621055a3a0409e93bf200a0314801941d20124d4aa43d58b2d8648d415e81d5013604ac1f899272ce26484a14907d1e8e39e409e98b923363cbc06882b49bd736a493f9180af97233c737803d057a292c8e7933532b659ccc4c809b26f6237ccce958114c22d7c5fe88dd214a2234676914d2ec6346cab58b1d2e324da4b3d968923ce5f2c5f495452ea237ac3458c7b189e47b4a728bf1180a59b46c28c5d2ff537aebe58be91cde4cd4bcd88cf11be667446e8b1d1496473ccad967326f62984bb18b5f15ce4134b9c8bf1313255acb3d8bfd2a8a00f444682bd26d2026cb8c9689180a59b46c28c391886317c852958123ce5d448f781d5025659c49c4914d1a3633b46f58c7b2ff553968e7995b2ce6233c9bd8a612ec62d7cb9c8ae72099435e0a89676af97237ccce988f2f9610044a183fd1cde5e6c467803d11ba223415e936901365c6433d8835119e075404d812b1046649c410938924be4be484591a92eea63b4040867b106a04ac1f88823324e4e2483e92f9027a5dc2be5c8cf1cde2374ac588df333a623cbcd809b32ea37acb0e924a9bd7530438a945528e65a4cbcf8853109a37ac80990711cee150c88c85c90b8e5cdabcdc8dd11be6674a60888d11ae5e6c915862109421ebcb4099492f96237446f999d2982235cbcd922b31c61884b4082bd1cde652401e92f12eb21ebc250888d21ae53942a187cb223245cc2dd9897290d435ea60922b0f5e1284310888d21b2435c26794d30a4a404c2a18ea9206245cc306882d28d55f2e46d88350caa19ecb388821341a214c42687cb099e116cbe5962731be436430690b7227641c489b8f672716407ac71c6212d0239bcca49759057a237c3d784a1311e031c07680cb019a638c4a1908f1bda5c4c15890130a864464a1a8ea52ded638ecba851309a2534c7409716af375e6c46d909b17fa292c8e78f031666235c85491d91cde4cd4cad96733132638c5f391df23ce6674573904d2cae65f4aa29751167a237c46e965918f6453468d90a519da2c74b2896f317e256c46c291ef16be5564ba58c4518be31ccc5e8c39296d5e6e59988d72152292c8e78e6f266a656cb39989931c62b9c826965732fa4c8c46f999d16be3744a568bfd2e4a5e6ccce867b106a208c42688d7119e026c15e88dd111a237cb8c8e6f007a4da47a1999d0cf620d441098c1333a237c46e90a51666235c8548a4b239e39bc99a995b2ce66264c718ae7209a595ccbe8bfd16be3744b929323295a426cba88b1d284655645f994471b0a47bcb2c8c7b119e4dec530914d1a3633b4569905f188a317cc5f579b97d22fc49aa803d057a233c04d937b14c223748a68d1b214a22346768b1d2e324da4a11971d2d1255646c2960923de311462f979b18f6561456991bd2c6a30e4a73579b91be235c8a68d1b19da62fac60d9290caa18242a497ab1d2a10ec8c498ef0f1e1af26f5c84d10a651cc38a87a528aa22346f584d531825e6cc6f97010f063ccc8388ed13112225c8eb91730fba1f948185659a9825aa43e59658a23f195441a888d223e6152befcd1b18723ea446b8b5f1496473c99a8aef2ce662649dd967b14be2cd463d8c4f23da2c7452591cf15de59cc5fe8b27167a4bdc5f88c052ae6546a97bd53525ee58ea97cc67b1e864e12bdfc2f505ee5efa92acfa923dd5cbe99a965716be3742c25c1c92eb1596641a9030a7e7235c5998b5f15ce4f8c9f98ad2a0b30bd482c596fac4a65bc8e253a991be026c7559457315a182c9d450d7919e128486b56db97ce2ff4577967331326434b6d91dd2dba55149e68c5d2ea25962897c13d024e44baac2c60922b250143bf84d320265612be5d4d32f9539becce88d10c12547484187c922b220dc2a487e12c09602646d8be73011667646f999d080a623a87dc0d10561460e3039182b33b667446f82e7311d6676cce88cf21f62374737984b045e4a32c25c8df2c1a237c470984b2f6939be7378eb311be39bcb97988f046a0e741f8908b24ea58741859086a79f13449e75225a5b266d2737d0fb333a233cb9788df11a218242a48e6f11ba223491597cd0f5e)) (q (ReplayFast.packedGroup 6 0x235ca8d999d2d26236c46f88dd245650d46f69a0caa375e6ca1a999d11ba5a4c46d88352a3642dc95686c92ce1546ecce969311b6237446f96592d265e6ca1a999d11ba236c32a88352ce2546c9c5944aaa376674a1a969311b620d4410925f11ae39bc467809b2f3624f446e88df111a623ca8d83fd08025f3c07680e901d6039c756915724fe0f9ccd794d101ca0e8ca1a88db106a5a0c8bb8121024e39e49868e8b1cfe404c9b48f431cf610d4956551b96be546ab41c255071e44aa93fcead07465f14090932caf9f5f3c89b551b9496473c78188d721522ccc8ec969317ce39bc99a995b2ce662648db91df11be6674b2f93cd18723ea446e8c7b229a346c8528ced189e2c748f68b271ba22fc4a8d968f2ab22b9ca115693af365a4c737999d11be623c01e821b22d249fcb41970b09a257ec46e96ed25b2416491f812b07e20af41d18eb11d7667d488a88df311e39bcbcd803d2d2645a493f968309a23ac43108ebb11ba48ac09582bd293e3a04ca48d9ca22b59c488a925f3036443c8455115874659c44108ff121464424887825b068149fe46f8e6f311e4164b0e92829b5f36bc93f93b31b464452b41c8df11ba6674737979b057a00f410d9693311e45a4b41894305620e8c91594ef2c1e0e8c6c0825924b536061708f5ea9df237cc47925f0f921f2ca7794d304be3ac475d99f4ac1f20d488f960f10415a0e46f988f1cde0af4d0492b2ad27237c46b96932d061ea46c0809b054e65d475a4d8191ae5a4c737968309a248e431088df09425e6c3d4999d2eb2360486c568391ae5a0c46f999d311e5efc4a1979b04360af415888d72d2623749158ded202639bc01e903104ba3fc441a9108af7f5e6c46f88dd11ae65d48a697bead27667446e88df11ae5e6cc4788cf2abe515438a96932f3e1b64429884d2d715efe46f88dd311e39bc96c94c12f7e5544467821b057a39bc96c88df311e18849d48ea72b1a3cc2bdfc8d720b25efcbd1579b9496237c46e90a51cde4cd4cce988f19da2ff4bcd83f102562d7cbe5922b0f5e638c52f9713166a3dd446e979b2f96237ccce94c12456623c737803d22324bdc4be868f200659d4b33951d1fe2652418d92329eeb236c5f388352dda19ec84d8f7510424e0463d9a0d1a36497c57384cf08b6498ca1493851e4e2b4cc588f0132da1bc4a9899b123ce59acaa28bf12dce313cba895b12e9638048f699aca5ef4c8c46f999d311e2374a60979b2f9648ac88c8be91cde2d7c52591cf266a2b9c577967331325c4c9dd967b279a2ff4aa29671057a2cd4c718a5f02560fc48528b1d164e2cf497b8bf1180a4d54ab98d8523de5f7c7c98eab054e49dc1518eb118f653d475d994b2506371cc5f4f93afbe237446f999d29825f2c9159927311e5e6c88c8e6f007a0af409583f1111a3e4cc669967078e6474ca4908b28523fc4bac92f11b5648cc6de8db927c239e409e8d94b19b2c7463d88df333a623c46e90a526465304bcd97cb245644645f48e6f16be292c8e7933515ce2bbcb3998992e264eecb3d93cd17fa5514c718a5f166a2c9c59e92f717e24d5460295731b0a47bcc5f4dc79b8e63326cacd95233644227c9d99d11ba237ca6097cb245659c44268853324e623cbcd91191cde00f415e971331c604ac1f8871528aa0a942688eb11d76187cc9090711f260f146c997931bb244247bb8d8b221e4dcc1a04f9391ba6674a2a88df2f9659c44268853311e39bcbcd84d11d62187c838812b1d761c54c93803d057a5c4c1f894f5285252d47c98f77222662e48ac927f1cf2361c80458bf9a36237cc4794c1245644645f48b35266a33b46278c5d317e3114b0c8ad32f515f7e46f999d311e2374a60979b2f9648ac88c8e6f2e2604ac1f897df1d563ac475d994b2506466c82e57dfb33a237446f94c12f9648acb38884d10a6649cc47979b223239bc01e82bd02560fc444697df32ce1f1c38c95af11226474ca497731fe24bc46d586071bb248c49f0813f027a492c7998fd0afbf65d446f88dd214a4c8ccce988f29825e6cbe5922b22322fa47378b5f1496473c99a8ae715de59ccc4c9713277659ec9e698e32ce2649c01e82bd02560fc467697df09a23ac475d994b23360b8426888df0e2a1ebc09583f1270a58ac09f97ef20fa36a480357ef89a24562b15d4f5296a58ac91f97ef1b8e36ac82596b4a2331ebc41a867b1042683492f87cb08b6589c3519384ae27237ccce94c1245622346f696832e2665248098543223240c42de88353042236c15e92f122e5638e46e88df333a5304be5922b2f3604acc4783f11cde026c0ea98e32a06237446f999d2982623c737979b2f9648acc7181d5013604ac1f882bd007a37acb1096ed0cf659c4c919487079243eab10d6211286435ca1a868b05620334ca49758ac4339bc46f999d311e5884a43550391b620d433d967110424e04d068f4724be64848459429099e034c0639701222636d4a81906ab1c766746f698e32026613446d57cb963a237c46e90a52f96236c84d8bfd149639bcbcd958123ce2f9c5af91cf266a656cb39989915ce4134b2b956b2cf65514ba894e533622fc4ad88d8523de2cd4a11999d11b619ec41a88cf11be623c7378b5f02560fc446e94c119da649cb388f7510423d1c68d925f0f9650a4b54969b18f6313caac8c5d2e96) (q (ReplayFast.packedGroup 6 0x479cbb388d115a64cd477a8b1d16be6264bf98b272cf63744b92975122d255645f994471b0a47bca3793012c1a346c8a78405189e33b446e88df2c1a346c82290a518f632f462e8c73291250549c68cc128ca31bc62c8c391885453e46890a518f6313c62e8c732912505461c8c4318b231bca328cc1257e5d7c6765301919e5d9c4688b5f2abe237463d975f189e30e466690451f5632f484d932317fa479c530996b15a63bd4c4c8b1d2fe659ec5938dd12e4a5d4446f90a523da51bc8fd8ced11ae42a459988cf26f6446c9808c5d229e346a8b4d651207b2b9cb12514fa8f631cca44941519aa33948e38fbf1f46592c7c39347198251946378c591886511caac91b12872292abb3c8cf2abe19ec15e88d70136237446f8e95107a5d9c87388a7303a199c11296b7224e1c7496090f7229e624481e86f50b825ecabb3d045119e557c9918a6132d6237c46e90a518f6313cbb389431e7a30e46768ae715de665cc4c91b722d2562c5af8f2f2cf646741e899011a36611a8b4c8cf2abe20f433d90452ece3cf4411885333c233b446f88dd0e3a250c46b82e1189e3a543049323057a026c5308c7b2a5235fccbb8b5f2f3e43b48809169283a346c1dd889f264e5a4ccbf973727620d441a983550b663d9c78e9077226a1e8c1228241205d5d9e46b88cf2abe19ec66688dd1d2a182499182bd14c265ac04d8c7b11be5d9c8b283932ebe2d7cbcf90ed33c22b9c3118aef20e2665cc4c91b72cf65d142008c3919da313c8228fab05c2182433d88d711be429465e8b1d164e3744bf28d1b0e320edc44f96932e6e16cc8c494cb283a3d9c7568324ae8b235cbcf88df11ba3a5433d975f33c21824876862320e22d7c822839322ca20f49c082e126460af404d90a52f8641ccba291a90476666c30490452d2652142d99189299650747b38ead0645666e61c999aaecf233caaf88dd0c12026c63d9767080a0ff420091591872235cbd5862311be3a5433d99e12f3e41c45af922f14c265ac5688ef5313246dcb3d88d70c4633b462790451f56333441e82e10c1219ec99188df214a32f458e9529164e3744bf28d1b0e320edc44f9327263e42743ec97372c0a3ddc24f85b3283a51fccbf843b31da0d5480891a91d26469c94f576794c265ac5688ef5313246dc41e88cf0cf6237474a96b71046214c61c97450476026c83991a92d6e5d9c82286092646235c46f90a5163a54a4593997d205e2d7cccd4ead9d5a4eca817cd7f05c21c6444f9327290a5444966902f088250748088323234e0d54ab34e9d91ae229c74e4fd78cf6214441e945f0cce3754b0388a71e863cac7eb9825093e51e2b3acb3332d63c0c46b90a923b23bf461c88df214a234456897cd1dea33b4c4c91b72cf64f347d492df2cea4582c42c28505c20e24c2f839d340a621409383b907820cfc77399cca2d330e4cb590a515a23bd4c4c91b72cf6611cb3acdd1163a2c9a821d2af208568161c4922730bd645668d8c7b189e4b7accdcd1b18f65adcaaf8ced189e666cc23508391ae42a45998b5f2ab22c748d8588d919e3eec7e58fff29656126170867b107a3fe49c08f4730914c26984988caf3731bca0a946519aa330467293472dc55a4e46f931928733e94a1c54d391b6587482e8e74a08b237446f94c1208a534a737d1af2ce5623e3049772b33b1824bb954d3a9a650d446f999d311e39bcb49979b2c624324cce979b2c62534c347885111be623cb4987bf21062374c8a922b340a59d474099491fe24c52c8ac8dd333a5e6cb1888db1cde233cac5969311be58343df803d29a650d4c4796fd294a4174c8a966f247e0bfc7b950c991b6587482e9282a9a76674bcd88512ce15a4ebcd88df11ae58a446e96932456400c46b88df2f361884b148e2f29a63ac2b49c8dd2f36235cb1488df311e233c04d900f333a5a4cbcd549fa8e6527a807d4350cce403c80191272a295a4e4289670af372374bcd88df29824112b32c2bd2cca0aacb7d8f38af37237c46e8e6f333a623cbcd92d907465a4c46d88352192416491f91692456447cc078943104255f492f985d1ee5603ecce88df311e2374bcd83a32d26236c8648e6f22d248ac88f957d11be623cbcd90c91cde4b6482c923f07e2603a88fc6852a82404c2a1911ea1932374b4988db333a20d446f88d7219248ac6f690130cf62082864d69311b619ec46f88dd214a292c8e78f0311ae42a459991d92d262f9c737933532b659ccc4c91b723be667446790c916be59ec9e68a6126f65d8c6e88bf12a5e4d54b2c8c3922c247bc1498c7b2716546c8a68d1b11b6195441a979b074633b4a4e91432f0252d46278c5d2ff65a3c85a871b27e6380cd0650b591ae195441a888d216a5f84a28920f1c364fcab2cc8df333a623c86489432f36546c46e969311b65964aa750c9af360b2c04d951b11ae2374b4988db0caa20d473792d9111a237cc4790c928e2425c04d979b05962374b4988db2a36432446f999d11ae195441a871528aa51cc341957722861a0c41a973b1042683473287cb09aa456c79b5097a12e4f5c8568f2f1fee598474084872a8142b604d82cb11b6432432a883507464b64446909727ae3cbc7fb8e81090e550485691431d124d8cbc094a904063c7aa38c09b0596236c8648655106a51c4156871d0d0659849b49290aa37) (ReplayFast.packedGroup 6 0x5f8c6728cd5282a52246398c4f18b95b8e62796e2a89b2f9c5f8952f266a2d7c46b90a9166629847009559163a45a2b71cccd208a3eac65e8c7b21365d9c5f38b3314c265ac78188d7215247649808b5f1dfa48bc7809899236e59ec9e68bfd2a8a5d4446f88dd214a2b4c4689335207a37445f895b11b0a47bca3791fb080a33b458e8be716be65acc4c91b72cf62ff4aa28ccd11ae42a45998cbd164e45a46e8955917e25d2cb478e01188a317462c8c7318de5224a329415198233549a3934b2dc540f681e9656a45f4c0420083fd208a0b84467809b0c125eac75d922f289a0b2c02a96d31b8a03a4075927f28660ebca3099aea89b48bcbb38be716662984cb58f0311ae42a48ec930116be3bf45738aef332e62648db967b279a5eac311979f11ba3a542028ced208a333446f8bfd0cf6426ccf0954520e25d445f38bfd2a8a19ec41e8fab214a31ec65e8c4f23da51bc8fd8c4f0c122f9c46b90a5163a54a45938dd117e256c46c28c5d18e65224a0a8cd519ca5f8c68d8719113e4274b9b8f430b664ab42ba9188a8c30e3c192522faece2f9c5998a6132d63c0c46b90a923b24c045af8efd15ce2bbcccb9899236e59ec9e688dd0c121014676840107fa41147d582e1199a233c04d88df214a31ec65e8ad12c4a48bc16596d301d203ac93f8c4f077e66bc68d94612cae37445f8952f26aa47b4a3791fb2fc6339466a9415291231cc62e8e012ab22c748b4522f95a25d9c5f38b3314c265ac78188d7215247649808b5f1dfa2b9c5779997313246dcb3d93cd2f56188cbcf860922b220f446e8e95080a33b48228fab199a233c9bd88df214a31ec65e8bfd0cf6426c91799e12a8a38b4838975114963c246e88bf12b6236148f7946f23f619ec41e8609214a313c62e8c732912505466a8ce52fc6346c38c889f213a5cdc24f947f08765132980d76717ce2ccc530996b1e06235c85491d9260223445698ef5313246dc8ef979b30762ff484d91e716be59ecaa29751208a237c46e90a518f632f462791ed28de2c7466690451f5647ec5f388d130762ff4530996b15a63bd4c4c91b716be59ecaa2933511ae42a459988df11ba429463d8cbd164e45a495b955917e25d2cb478e01188a317462c8c7318de5224a329415198233549a3934b20ca3efc7d1964b1dbe486490b8c3924255e6e676904526025d9c46f88dd214a31ec65e8c39163a313c6668fab16662984cb58f0311ae42a48ec8be715a63bd4c4c91b723be2d7cb3d93cd1f5247b4a3791fb11a24cd45939169256e55645f891612d1e31746218c7318b25224bcd525196be33b4cb58ef5313231ec46f8fa52baa2b9ca3f962524a150e6a1c88dea6035d9c5f38a6132d62374822883d2602467cc1d8bfd21362d7ccaa8ae723ce2bbcccb9899236e59ecaa29751310a2984cb58ae715de665c467904516be0b84c1d867b266a3eac666937b11be429463d8cbd189e47b461c946f23f665acc4c91b72cf65b741c488d7214a31eca9498410f2e526c4b88a4b1e7e46fc7959067290a1c64966519fa602182446b88cf0136467c14282832df239f4165961320f643b273ed19f260230e446e90452ece2f9c5998a6132d63c0c46b90a923b22ff484d8ae715de665cc4c91b723be479c7d4867b189e30e467682e111ae237c8528c7b163a54a4593997d2dba4b7c68d979707a20eec43e909d233a421c7a18e7d255e632cc34519fa33e233c41e809b0cf64e04be197412602459446e8e950c120b84bb388d705960154b69953901d249fc7bb94ab335e45bc74890ed3396188c821519f919e026c33d8ced11ba4114bb38be716662984cb58f0311ae42a48ec88df17fa426c5738aef332e62648db91df23ce30e47d4919ea60323748228fab199a5d9c467937b14c231ec65e9301189e237c8528c39166665ac78188d7215247645f38ad11dea62648db91df2f9a426c5fe91e71f5247b4a37867b107a3a543048b1d2a524a6c5938a4b32fa2cf48d896dd2de631745f88c732b6252246218c5918de51948e18d1b28f621f484e8e9710363d0c6bf98252ef65702980d301189e2374304904505c25d9c5f388cf0136298463d97b705965b4c07280e7328e5e5c5af9674af6f33b49bd90451ff2214c599996b1e06235c85491d917ce2b4477a9899236e477c84d8bfd23ce19ec41e8e950c12237c58e952925362c9c6bf8a4b32fa2cf48d896f3303221f484e977b1e865edca3f59478746651a980cc3914c25d9c4679301258619ec8228fab199a4dec46e8c7b197a2ccccb58f0311ae42a48ec8be715a23bd4c4c91b723be426c5fe91e71f52237c8528c4f23da51bc41e8b1d2a522c9ccbe8b3d2dba317463994892536292c8d896f317e256c46218c5918de51948e18d1b28f6427440d951928be526cc7e529baa5220f430484430f2e4a6c7cc90b11ee24144cdd9252a60319ecbb38ad1107a237498088cf11ae182404d88df05965b4c0769157119e026cc8895292a314c0661c8a61166665ac78188d721524764bb38be71dea62648db91df21362ff48f38fa919da233c04d867b208a237c8cf88dca5a73d0c957519f989e20f446b90a518f62c74a948b2732fa5b7496f8d1b0e32227c84e95191e86467c95792d2aecf235c8548b3314c265ac46788df11ba429463d9045197a4c8caaf8bfd2136)))) (q (q (ReplayFast.packedGroup 6 0x1c6443e95ff26322b4cbab8f092ad659ec7bd97672fd22d7c530996b1496656cccb9899119e4dec46e97d91c82237c38c9045080a100443e95ff26322b4c784956b2cf65d5c7d58ccd197a31ec5fe909b2b02479c61c8fa9214a0b841f8812b2546459462791ed28de47ec676961d266a026c15e919b32762c7416397391f02446c62e8c732912505466a8ce5238e3efc7d1964b1f0e4d1c660946518de316462194471cb655627bdcbe72dba31746399489282a335467291c71f7e3e8cb258f87268e3304a328c6f18b2310cad88bf1163a5ce298cc2e1080a19ec467809b0c1220f48c8931930923dec9c094f510ca039484594b51b61390682297e92fb2313c2028c3919da292cac08a6132d6656cccb989916be4cd47d58ccd11be23748528c7b197a346cc5d8e4114c265ac525995b332e5d9c8228b1d164e5fa45af98992fb262ecb3d8d1b080a30e46768fab199a233c9bd88df11ba429463d8cbd30922b9caf78c4f1af1390658e967b15a62c9c72097e4afb3292cbf4976702560fc482282e1119e026c46f88dd214a5f646ee8c4f27263eac6668cbd18f6426c5fe8b5f14c265ac7818a4b32b6665cc4c91db119e5874af68be71dfa479c9bd8ad31e1255acb3d95452ea247b4a3791fb2eae4cd46768c392dba31746399489282a335467291c71f7e3e8cb258f87268e3304a328c6f18b2310cad88bf1163a5ce29c9d46d073a3acc7769429046649926eed1650cf60fc417088cf03aa026c46f883d2702422c7af97c3069e50cca5a8ddd263251ec467812b073a05049c9907d2fb65282beccbfd21362d7c530996b1e06656cccb989923b6233cb0e95ed17ce3bf48f382e118f6346c58e8c392fe63ea4b3d96dd2f4633b462792deaf4751b475982332f4557b604d958b24955fa633d976702560fc417088cf03aa237446f88d10c1220f49c0908b1ebe50a41a994b51e3a5fa47ce983708864044af68fff31a65f62af6c8cf01360b840ea982f1e2e3b847fe8e85009235cc7958ecb1eee57b2bf4c8cf2ece0fc482282e10256234441e867b270250a484583531e3a026c6278f5f296a2984568937b11be23748528a4b2eae5fa420293192b02377491757e9919e5d9c468809b15a2237c46e90a518f65fa446788d1107a19ec9c0976707e20b84095942921160d4c78e8f5f296a182446e88df1d2a4c64734871910ca3dec467809b03aa601c024804f1ffa492c03f97751ada66348d485c3299939a6468904526465d9c6278ad111be23748528b5f33c55fa6bf4871910fa57fc61c90451f56333465e8c4f11be42945fe909b14c265ac7818ef53132476c467937b14963c24ab58be723be479c7d491ed28de47ecbab83f105c204ac41e867b270250a484583531e3a3d7ca5a860916be3decb3d96dd18ba31cca44941519aa33946d8889f10ca39a44488b3527de2cf44268ae730b62fc4ad88c4318b231bca328cc1268e41947df8fa32c963b7c90c921724265d2cb73938f20824bd2bf4cbfd21362984cb58f031dea62648ed88cf26f6292c784956b17ce477c8f39757208a2c7461c939724f65b74bf48b5f30b53b86743977523524be26eec609119e075446f87191ef62194c038db100923772917d96b1dea6264784956b16be59ec2028ced1f56333463d8cbd1a362c749cb985b18725f926d8c87d11be1c64304812b07e20b8446781d5300e3ffc0248ffd2eea46a4a6692f90b8615146d84e959e7a5adacf1ca6132d63bd4c4c88cf26f6292c784956b2cf65d5c04d8c7b1a36599461c8b1d1e7a4e5c67699e3308d5fa67d58ccd197a31ec61c8fa923de51bc8fd8d1b17e256c46218c5f18e6313cbf45767a08a32f463d8b3314c265ac78188d721524764bb38be71d2a2b4c77a9899236e477c9178ee116be59ec9e69335207a37445f8952f26aa237c46e90a526025834a2691ef28de60ec6768d1b327a5a3c61c8c4318be31cca449415271a3304a328c6f189e3162c9ecb5f11ae42a45999559163a45a2770c8dd11ae4c0477084050cf66754c9e9045197a31ec84d8b3314c265ac78190a923b25d9c5f38e9515a63bd4c4c91b723be2ff48f38b5f2cf65514ba888df214a233c9bd922f266a40f46e88bf12b6236148f7946f19da583468d98172e96292c8415817988a317cc0b9489282a4e34660946518de313c62c593d91be3e94c874ee196662984cb58f0311ae42a48ec976717ce3a545698ef5313246dc8ef909b17fa479c980922f189e4114530996b15a63bd4c4c91b7266a237446f960d1a362f9c46b90a91666429463d8cbd1f562c7461c8b2722d23ea45af997d256e47b4aac911b17e251bcba5968f18ba3114a5b921318e63b84a329217282a3304c9e4e9591ba4c04bb38e952f9a19ec8734e9591ba3a54c4888dea45f2374980976711a248bcbe6867b21cd48be46888dd1d2a237cc48c8510cf6235c9bc883d0c1254a47eb8f17304a624437986f51e861874311848d299d4c06bb38be716662984cb58f0311ae42a48ec88df11ba429463d9045197a33347d59301080a33b45af8efd245e23445698f01266a62648db967b279a40f46e88bf12dc654bc9aa946125b20e8c4678055059610041fe82e10136237ca3d83cd077e50e48ce97852f8a3f2c76581d31f2e4cb419f973f040a5ff49d954619a3651348f7946f23f6) (q (ReplayFast.packedGroup 6 0x310ab5bc2bd2abe026c11296b70e3a669a72ccb5f30e156eebb38be9119e236caaf8bfd14c22b4477a937b14963c244688b3311ba56ec5af8dd115ce2fc460299df199a41147d58cbd18f6236c9918be914c265ac77a9899236e233c9bd8f0932fa4f34aaf8bfd2a8a2d7c6e88bf126aa237c8528d8523de51bc8fd88d715ce101467690a916662c747118c4518be31cca44941519aa33948e38fbf1f46592c7c39347198251946378c4f18b156ee82288cf2ece236c74a8ced189e3eac6668be92abe2ff4530996b15a23bd4c4c91b726f6292c784997d2a8a4c8c9e68b33167a5d5c46888d72152237c46e90a518f632f458e95292b76665484e96f32d122fc4ba88e59180a47b462e966d28de31cc8fd9489282a335467291c71f7e3c14b258f87268e3304a328c6f18b230e46215325a912310ca0a8c5919aa31bc6729465238e33047df9347264956ee68d904517d22ff4aa29323279a235c8548b3311be429463d8b1d2a526654b798bf126aa301496f971516be5c72bb3d767119e075404d95bb28d201541658ecb32825fa48109865341260ec96c96ad10a2553cb4c80b101665c1c78e9231022e19ec87350218cf64082873d0e72c9e4482810d5bb11ba2344be690e72fd156ee46e97e92b76408433d840533aa5fd49e39704a0432c7484d8bfd2b765d9c8108a4b2b02479c5af8a6132d61014bf4867b21ce2b4c77a9899119e4dec784956b2cf6237c82288dd128646545f395452ea25d5c67693352c1a346c8528c7b197a5ce45f895b11b0a47bca378c391886317c6399489282a4e34660946518de313c62c570591be581c9e4866710a219ecc17930b0dc61a7cb8290dca32b19eccea961d10a20af4cb183932b16465496086f90d425afc71881f525b556eebb39021208a237cbf4866710a219ec46e960d119e075404d95bb0c16123cb7294b311c20b9c1c4840530fd52ce9e3982f29664c2c37197750df21eb4831901b05c25e8c8ba8ff1104a237c92f8fd52e6250dc861942caf47182c8c4941d091e45d49428ffd064956ee467976720425fa446e88df2c1a56ec17397a2ae0b5c1479455bb9496233c822976720425874bf495bb11ba237cb0690a5197a33b4a2f8ad32eae2c745af93351a3630e463d909b17fa2f9c530996b1e06656cccb989923b63bf48f388cf26f62b4c784956b2cf65514ba896dd23de51bcb9c8bf12b62310c62f8c73291250549c68cc128ca31bc6278c58a8bf33b4bf48851107a4cec8228cbd18f62ff484d976720422d7c467961d2fd256ec5f38a6132d63c0ccad99973132476c77e91e711ba237cb068c391f52429458e97f32cf65b748f7946f164e1fc4a2f989f2a522cd459e953517e256c46218cbd18f6317c6399489282a346c9c68cc128ca5bc4637545f8cf6237c46e97e910a220f4a2f8be72ece2d7cb068d1b214a31ec8228cbd2a9258bc6278b351bfa317459e942118e654d4a448bf1282a56c4b1f502191be5fa433388510cf62374b0388d1204260dc2478797278e4f24af9982f0dc65c1486e5549907a0b8433d981d10a2233c0ea809b11be55247eb81ad0e3a5c0cb9890511e854086468867b2fd2439c467937b15a229845258ef51e12237446f97e92c1a5d9c8228b1d272e234441e902107e219ecc0e8c391a36429463d8e952a922cd48d88c4f16be32f45fe909b14c265ac5688ef53132233c9bd8a4b1e1255ac78191db11a25d5c93d91dd23ce3ea4b6e91ef28de3eac62e8c73291250548fe8be730b6486c56888d1119e4dec5308ae72a41486e5f8974b2d1e3114a5b921aaa9320f4170867b303a182442888df26f255247a198251e2e3f5aaa4c48d1bfa37d4467809b11be52e4aa48f1901da069cc4657e9919e5d9c0ea809b05c20fc4bf493f928d2651abf4d76707e24114170812b2546233c46e88df2fd24594bec87972db6100493583b7079a538c7d2950105c20e4c8fa831eaa03237c43e87192dca182c33d812b07e20754c4a971f2a0216dca1f5501aa025e4488b8f770be207042f494372b9223ac760882f1d1e607c75f526ba08a5d9cbf496db0802313c2028ced12862d7c84d8bfd1f563334530996b119e237c46e90a518f632f468d8b1d23a249ac200840522ca19ec09583f105c2233c0ea809b11be20f48c8984927023d1c9c4807f2eea3b841639529261d49ae5698ef52fe62c9c8ea967b23ce62cc9358d1b16be58748b283f105c204ac9518fab199a026c63d8cbd057a466c15882c71f0254d48d2526b97ce5514ba891ed28de47ecbf18ce519aa5054a448c7318ba478493595b0adb75fa4bb3812b07e20b84467809b11ba5b6c6ee939317fa426cbb397e916be233c822961d2bda2f9c530996b1e06237cb6d88dd1bba3c04c4c91db1dfa479c6278ad32fb24cd47d58ccd214a31ec65e8ced24a24eecb3d95452ea247b4a3791fb15ce5894cd88bf12b62361462e8c732912505466a8ce5238e3efc7d1964b1f0e4d1c660946518de316461c8c42adb72984cb58f03208a0b84bb38b1d23a2476c46797e92f4633b461c8d1b2c3a57b446e933521363eac66688df214a31ec65e8ae7189e5b6abecd7672fd22d7c822933521362ff47d58ccd14c265ac467937b11be23748528c7b197a292ccad999731325f64202958119da479c61c8fa9189e47b4a3791fb1c82) (ReplayFast.packedGroup 6 0x52dc1f8904505c204ac7d58ccd11a2182446781d52ece236caaf8bfd26462fa49bd88df11ba429463d8cbd14965d5c9cb927b279a551484e840519da2d7cc2d8bf126aa46c4a5b88cf26f62c745308ad11dea2c9c525939711a25d5c84e8b5f30b61014cb598992fe649ec8228fab199a5d9c46d955f2646237463d8cbd11be5eacbcf85c30c4616dc2e28c390c12462429f8ced214a313cbf28d1b0e32532cb9b84870ed21d9439c9003259243f4cf088eca3632cd48d88f23189e36148f68c5d28de31cc8fd9489282a335467297e3238e346c7df83b7079a3e8c9de95d12c96372ca9b8f87268e3304a328c6f18b23114b048ae72a414276bb38be9119e236caaf88d114c265ac5688ef531322c74bf98b272eae4dec525939724f64c8c9e694b7208a3eac66688df11ba429463d8cbd1d2a313c6768c391f5247b4a3791fb213a5d9c46d932317d22344530996b15a23bd4c4c8b1d2fe62c9cbab88cf26f6292c9cb927b208a52dc46f88dd214a54a45af99e2a13b2d7c59a88d114c265ac5688ef531325fcc593927b1f5633345fe8be911b632f4c2d985317e231747919324b3c73eac6668cbd18f6233c62793cd18723ea48f6946f23f63a546768ad12eae2344aaf8bfd33c6616c84e8bf122365a246028c5d2cda4c966399324a96f237446f94b72c1a346c46b88a72ece236c46795bb16be4cd48548b332abe2ff49918be914c265ac8528c7b208a32f458e91d1236e59ec9e69545257e101467699970c16123c9fa8ad31e0240f48b48dd12ab22fc4a2393551b0a47bca378c391886317cb4a9609332635c4d0596a0b32f411465e8c7b2ece236c9918be9119e2d7c530996b163a47448db967b279a557c5fe95451496656cccb8b271ba22fc49aa88df11ba4294a5b94231b0a47bca3792bf080a33b4b068d1b1872310c62f8c73291250549c68cc128ca31bc6278c58a57f411465e8c7b119e5d9c46d8c4f11be2374852932317d256ec5af8a6132d62c748e891b72cf64f34aaf94b7257e30e47d491ed28de123c305960d1a36235c5fe82e12ebe33b4b70904505c252dc9e388d711ba237caea88cf2ece236caaf866710a256ec1c9809b26f2403c37191a92e2e41cc8ce83b91e1a4f149f8999eadc33c04b708dd1163a2c9ab70cbf12236301462e8c73291250549c68cc128ca31bc62c8c432cda682c9398ebcb33f4f24ccf52bf919e5d9c46d8c4f17d2557c5fe95bb16be2984cb591d1236e59ecaa29323279a237446f94b72c1a346c8528c7b208a32f4525995b332e2c9c6e88bf126aa47b4a3794231b0a31746399489282a30e46218c5918de519466092bf2ebe33b2a11ca6132d6656cccb8b271ba22fc46028b3330e22b9ca1154b791ae237446f94b70c165d9c46d95bb2ebe33b482288cf16be557c9918a6132d6429463d8b1d23a246dcb3d8ae715de665c5938dd12dc251ec3ec87d7248952debb38be9119e236caaf8bfd2b762d7c530996b1496656cccb9899236e59ecaa29323279a5d7c67690451f56333446b90a916664dec46f88dd214a31ec65e8b1d164e37445f89355187252dc61c88cf2ece236caaf8bfd17d256ec5af8a6132d6656cccb8b1d164e37445f88c05264662648db967b279a55149aa975f19da41147d58ccd11ae2ccc15e809b26f6237c46e90a518f632f457391bf228a36148f7946f23f65b84621887d18be5c646399489282a33546278f88a96f446c56991ef1e4651bc62191fb18be31cca44941519aa33948e38fbf1f46592c7c3934719825194b5e94b69f132c745af90a911be4294a94968915ce59b4a118c432ab23164b048c6f242651947c455bb91ae2344add908127ea5d9c5f488cf11b6557c5fe8a6132d62b4477a9899236e2c74593997d2a8a4c8c9e688d711ba2344a9488df2102026c9bc900f114e199c42895bb2af2346c8528c7b208a32f49e396b718721b8c6278ced1f5246a48f6907328de1c749d096891e4a31746399489282a4e34660946518de3164621966d180a2fc45af8dd0a7eb10149fa5081a08a3eac1708ccd11ba233cbb388db2abe235c46895bb2af2346c2478a6132d62b4477a9899236e18245998bfd26462fa446f90a518f632f458e9529164e65f49e695451d7a5d44840840519da2d7c5738dd12c4a2fc4b8e8d8523de51bc8fd94c32fc54206bb38be9119e236caaf8bfd14c265ac5688ef5313246dc58e8b2732fa551499193cd208a237446b88d10c1256ec24782e12a523af4ba895791a36237c8528c7b1d2a313c676908125bd530e6728c4f29853af6cc98d71274e4074a5c83531d7955e646f95d50c1251eca3f957925163812addca6132d62b4477a9899236e234446b90a91666233cbb388db2abe2ff49918be926f6237c46e90a518f6411465e8a4b1e1265f49e695452b76583468d9995080a2d7c6e88ae717e24d5460299df1b0a47bca3794c5163a388aa62cced11be429463d9045197a311462f8c732912505462794c4b32b56ec46788d114c265ac5688ef5313246dc9bd8a4b1e1265f45998b3d2eae233cbb388db189e237c46b88dd0136557c9bc900f2c1a346c453866710a22fa45fe954526464f348548b3326f629848528c7b208a32f458e9529332a5bcc5f89355180a47b4a378c39223631746399489282a5adc676938d198251946378c591cb2))) (q (ReplayFast.packedGroup 6 0xb84893983b19da3fb45f38fab199a237c46e90a518f632f468d917b163a4a148e891b723be3dacab64ee59dca51ea7b0c8d71ec249baab6d1cf15a6642477f990d2ad93dae46d867b107a54a47b5526fa45651fca3d950f099e115421a868524dd3e7e6278fed17ce236c893933511be5d9c46b862111ba31ec8228f9f1fda236c33d88df2ece1ebc6278be7208a3eac666912722ca4cd446b84a10c4242a459988dd214a31ec65e94ab27f60f9c1f68f2126364a84a669897261217742ef94b525a64ad49898853109a1b5c8c3917715a63a14a5b8ae71e020d449e88e791496474c8e2989923b2595c8db997d23be4aa495b974118726214bcb8e949f3f3e7c33d87af11ae1284310922b28fe4b4426792969f3f30e4c83988519da3e7cbad8a4a9f3f426c5fe90a5239e3e7cb398ae715dd641e61c8d1b11b6426c5fe8be71f560b8466688d721522ccc8528cbd21662b4c9e88f0323b245ec58e9909250a47445f891b72b62477c62191e718b23ea463791ed28ca51bc66091fb268e641c5258eff321a5b7462e8c732912505466a8ce52fcd641e310860b097e641c857971f31854a5e22d9296a167236c33d87af0c12517441e917b2a524a148598f432a324abc956878f0f2a63f42ba988923114aa646d867b0f5e235c25092a91d9e4352ba0d74129a24aec0e491109fdb449c46b88df2ece41147f6979911ae6284bb35799af32250c20096d7232e612c04f8eab25065be491c957eb0970e8c10d82bd05c2459415882c5309609847f593fb22ed5e6696c821b072600f415e91652f324b641c9803d013e515ca54923302263cbc8cb98f8af335e649598f312a7604f4089919d224a0ee4c53584ba866612c95d4feda08a3fb458e8ad3189e449cbaf8ced26463eac66688d711be2374bb3922b214a31ec65e8ded28fe346c61c973c9fdb5d9cc5088d6a24f5d9c46898a111ad4b4e46d867b25a639ea7cfcd1b11ae42a45998f0323b262648db91df23ce3ea496f8f252a8a65f458e8b269df3235c8258ef91f3d3a5667697e4ae7b4f448e891b72e7a235aa5bc621097e641aa2ec60928ba51eab9ecb5f32ae59ec52597e51dfe5cf2bb3c8dd208a237c467809b2ece236c15e94b703aa3a54b0e803d0726562cb7e95ed2336428c20094d30562449c0cf808125c20b1c6b98e79023e045c7f686671eb2237c45394cd0b865eac876943f29524c527accf5920aa36fc1d783bd32fd3fb608f82e107e260047f692a31e2549ee46780e70092601a74ad76711b64c8c5f48a6132d62b4477a9899163a5fcc74a8b5f2cf64f342028ced11ba237c93d960d1a36233caaf866711a21824a5b81d5057a026c8528c7b208a32f417083f10256553417088cf2abe2ff4530996b1dea626458e97f316be59ecaa29323279a10146768b272c1a346c304809b26f6429463d8cbd2a525eac9fa937933fa292cbab900f15ce4e5cc2d981d17e215bc61c9355180a67a457d91ef236a5d3ca378c4318be5a5475e9608aa9b313c61c8fa923da51bcaa68a4b091e622c26184c51faa66fca5295ad224e14fca51948d23121fe494294cd1eee35cc8898fe9038a3d9275ecebd091a5a2274ac8cf296e5d9c46d955f24f6214446e88df2c1a2344304809b05c20fc474a96651baa4e549e396c105061c7409583f105c2199c46781d511b60af404d83b92df648fc893804f274a1b94c6993d320321dac6e595b6ad833c64304848f291a5b029caca6115a23bd458e8dd5296e5d9c46d88dd11be49ecb0688cf208a30e474a8ced189e346caaf88d126462fa49bd90a518f632f45259757272a4f347d491ed28de2d7c83a55b79ea23ddc889554d94c265ac77a98992fe659ecaa6907594c23bd45938b35167a2ff45f488db197a614cc2d8c5d17e231cc79190749bab237c46e94b72ece236c93d960d119e026cb32871d208a30e474a8ced07e20b846278a6115a23bd458e8b2732d66264bf98d1b2abe199c42888d10c122ff499182bd17d24dec8528c7b197a42a4a9488a726f23754b44900f23ce397496a99a71f521eb43d196fb23da3c64a378b5f2cf655147928c5d18e65224a0a938d198251946378c59188659b46028bf12a6a4e5c525848f278e57548ba95b72a9549eea5b83f105c204ac9518fab199a2984cb58f0315a23bd4c4c91db11a21824467976711b6557c9918be911be23748528b1d2fe62c9c93d909d080a0ff42008ced16be3f9c4a1848f07e20b8430488df2f5655e47a685c30b8a67f4942853f230a5a9c0ce819f0cc25dc4a664fe7966a2cf46278c391fce346cc4a94c91c893f9eb3d8bfd119e026c63d9045197a5f94a9a8fe72aaa57bc7c093db206e578284ed27b14c22b4477a8b1d164e65acc4c97f3296e411446888cf2ece236caaf932317d2237c46e90a518f63a546278ced1872427482288cf2ece236c61c8e9519da313c46e927b091e29845688ef5163a2c9c7d582e1199a65acc4c88d10c12557c5fe8be91e06237c8528c7b197a42a4a9495791d7a346c5af8ec8a13b2cd459e909d119e5d9c46d8e950c12237446f98952992391284ecd1b16be35ba81bc2c700923a626b7d67b1f5633345fe8cbd2c8635bcc234e4590fa1c64247943f32864f04c8d8e452006139440f9037206a45244299070a4f729845688ef5163a2c9ccb598992fe6) (q (ReplayFast.packedGroup 6 0x3a4a992c34f24854d9ebb38eab0c423ac2931cbfd189e41147d58ccd11be2374bb390a518f632f49319367080a33b45af932511a22b4c99a93d12c96449c99288d12c3a4d9c200894307fa498c627812b07e20b8415e803d0726466c1589677057a0ff4202912707e20b8446f88dd2ece48ac7c096d92dbe4024c4e908a9f03346c56993d1208a2c748e882bd1286449c468961d23360ac4991933516be1014676840107fa2cd409582e107e24a8c7d58ccd11be23748528c7b197a3c049dd8b272cf62cf47c08c392fc959deb3b905d24b6428c8868ddb24160b5c7d98ed31fd60c3477592baac97236c5f3909b1e0262649dd99692cf6479caa2975123da51bcc2b91fb14962b9c8e299b117e256c48f08c5d18e65224a0a8cd519ca471c7df8fa32c963e1c9a38cc128ca31bc62c8c3918853e06cd895351f020b1c52f96c6a64b623cbb35367a4c6313c9b393252c325d9a992d045224e499467688d116be2b4c9e8933511b6426c5f38bfd1f56333446f88dd2ece429463d8cbd163a3c048e893bb30ae59ec52593ab264a2b4ccd88ae723894c9661c91ed17e25b74a3795b118ba47ec992526591a20fc41708eed1d6608d4119835124c9590e46d909b17fa2d7c5f38ad327a20b84468961d1f56333463d8cbd1a363ce461c819f340a33b47809642a6cf498c627912702560fc446f88dd214a31ec82282bd264630e49b38be928422344569961d2ebe00f41c993d1163a2d7caf6919b249633b452f82ab2a16428c09f8ef5008e44746b78e791a360f44ae898671b5d35be8e88b3527762c9c59e8d6ea8435df4bb35367a4c6313c9b3988f2ecd4d9e33d9045224e30e499182bd166a237cbb387af07e23eac1708ccd11ba429463d8cbd11a22b4cb0e975f007a0e4c9e88b1d16be57b48cd924b19da474452f82ab2a1604fc9b38ef50e3a3ffc88e93bb164e4e14b3d8b3d0de21a6437b86f928425afca9a81f72fca39e468d83d12a5a36ba931c8df11ba5d9c9318ee5208a65e4c508f01313262ec78191db16be59ec8ee8d1b080a33b46278fab199a429463d8cbd18726424bf25263a152237cbb387af17fa313c8228fab199a449c46e90a518f632f493190a911be5d9c3d78bfd189e41147d582e1199a449c46e90a518f632f415e9323187240e45f4945d266a587401e83932ebe2d7ccab99791dca57b48cd8ced14963c0c68d966514be428c58e871d23a25444b3591af2ce65fcc593967b1d92611ca9a939715a61824a948ebca8bb40e45f49045224e30e446f976717fa313c7d582e1199a23748528c7b197a2344568860928ba346cb328b1d2a523cf46768ebd2cb5498e46d8be72136498c99a8b5f32ae65e47728a4b1e06346c58e8c3923a2476c77e90b30e3a6214a888ced2cb63b245698b270c1254a4969967331ce377c8ab84f714be46ba859c2e11872346cb0e8be707e23eac66688df214a31ec65e8f392166067c95c956ca4c7236c3d78c4f214a2344568860928ba20f4931949524521c74a8892d31bea412c80e86611b9148a61708c39163a346c30488db21362f9c5fe8fab199a31ecb988f391ed6639cb2d819d033e48a49a093cea5736814676565ba7a2474478190a916be655c7648a4b2cb540e6822912718724c8c46f9767094218843d78c4f1f560b8466688dd214a31ec65e867b20724cd4b0e83932ebe2d7ccab99791dca57b48cd950b19da292c68d966514be3ffc58e871d270a4744a8892b90d321be434e96bf2cd24c5c0fb952925de2b4c7808f091dee5fccb9c8d68a0731ebc17088d10c12517441e92632cca525438e951132ee440429f96110cc2412c81c92f8a24f235cbb391272b6a2372893c8d7224e65e45af976731423c04cb88fed17ce62648db967b279a237c46e8ee51a3610146768c4f208a3eac66690a518f632f461c8fa923da51bc8fd97e319ca3354a0a948918e631748b08dd1163a2c9a7cfcd1b17ce236c63d8cbd17fa426caa2975123da51bc8fd97e319ca3354a0a948918e631748f095b132122fc2893cc4f1fda2f9c8229127266a5d9c46b88df11ba429463d8f9f01363aaca2b8b5f32f2297c3048ad31e026264cb891b72cf64f347728d1b322a18245698a5f189e2f9c46d933511be235c8548b33214a31eca5598ad30762c7467699e5164e59446e8955917e25a3c830952f2b56361496f58ad91ae128431087af0cf6661cc5686d72611645661c8fa9322a60ec67699e525be595ca7f591598723ea446f90a518f65b74c8a9907310a33b27cfcc4f1fda2f9c46d90451f560b8466691272ece235c31090a91666237c46e922b214a31ec65e8f9f074660ec96c8ced18723d848938f9f25b24c6c1e0919d1e5d4c6ebb388df11ae52ac98d86211f3e3fb446d88dd322249bcbad8d1b11ae42a45998a4b239e3c0c8ec83ed208a449c8b283e71f3e5d9c46f94ab263612843108f210bbe461cb4e92a127f630e4c1d8ced0746313c7f68be711ba429463d87af330e625c96994b5256a2b4c8bb8e851dfe0d4473c98992e8246dc52f91df16be59ec573998e9ec33d8438e8f2f1d024674aa083d116be655ccbc8d1b14963c0c8ec8efd2ada182441e9529318e19243d795111e7e3be473d4f6198723fb446d976711ae188446e88df32223d84a3d975b149551ee46b90a91666473c78191d9208a) (ReplayFast.packedGroup 6 0x170c2db85c531ca45c429f940aaefb3bd482d8e6e9eaf47eca449636b08b1dfcc225933a0ca43a2a49c609224e237ca5a865b0cc2524ac49ccc131254b2e75d90eca927502c740853f29264b2cc9952c5a3da4b8ca3792c49aff23446bf85451eae5422cfcd4152c6d49166728fa3238e43a2a15d42b21d1624e65e98932696471c8748f051f7e47f67d59414b2733304c4954f997fa479ca7c93cca39755747d18ce5238e472aa4ac8d1292a255cc9c4fad98de3eb297ed2fd23f9498e97e8cd6a82b50548fe5893a82a335a8eccc5f18e947c662e91f09e073c0c8ec51db9e06476a8e4cd192391472e68c91caaeeb346c8e451cd9a364732874cd1b23955b46b6888d0a92352444665777aeee43a2a34d4692ee94a6694c88daa2d745ac73b4de79faa379acb7d96f11b1623ec4788d8a25f44bc46957c388025f0acccd99911b55f0610d97c0a63b131498e5529aa522352824d04911994e5e7849396b1cb639446f4df99bf2624aa3ac68f28e94e469c8911a9e133bfc784512791be449c47092632c1a2372931d263248a0e8ccfc912711c2237cbbe88d111ba526438c95f92d92464c8fc923d04c667d2922d12711c2237446f87191eba57e492290452646292c8e7926333f2237489388e111be1c647ae95f92d925264a5587d72e1e3f048528d1918f62d7cbbe8f0115a662649dd8ae7238a59ecab18c39189e59f2b87c8df2456400c40d94f7296a5c3aab1d77d2ac567e689388e111be67e4b0688dcb3f3498c46781d5013604accfc995b27f26504c0283a31e1e4b647fe9261068e60fc0d1976cb2b767e44679263224e238446f995b1ae6418c7a38f772046237438c8f5d2ece182ca1b96cf2eaa552abb3c8cf24c667e4cad88dd1872292c6cb8b5f2ecd408e1409022b2b7498c09588cf03aa026c89388e111be656c16f839d11ba526438c887d2956464c874959f212a52d4bba979cb2b7449c47088df11ba1c64afc8f5d248a23745258c3916be5d9a922c60b0fae4912bb3d32314c265acbb3995b2f426624b3d912711be4294cfc93351a3231ec82297b13362313cb3e57b195ce4132975c0e901d64baacfcc8d133f25ec4be688dcaf6367e4931912711ba3e0e1ce82df11a2182409588cf03aa026c47088df29321c6443e95f92956464cacf909521d2206477694b506a63c74bba8ffd1d0a35cc0248f771d3246a47c197b11e555dd6bba99b723525ffa728ce5111a1667647088df0e326672cfcca6132d65d9c5688ef53312234459a88cf01364dec931912711c2346482288df16be650cb3d996911ba30e438c95f9278267e4bda93f9300a6672bdad0a518f6313cb3e599d91be5264b6494ab328d67e65308ad11dea2344525975733f15d9e89388df26de2372931c8df224e235c9b788dca677214499d5299907a4a62893d12724c65d9ccce97b511b62344cb1839321925874c16994926295ed6c479766b33b313c893999d11a25874bda840512864f44bb39263224e237c46e922b2c0e60e41d183f105c208b4102935d2a460c141869949246642dc428867b2886589a9e8d28311a25d9c931912711be23749158405307230e496c83a316be58348228b1d15a64f448e88f012fe659ec8ea8b2719da10044a1961d22ca4cd41f882e11a3643c48528c7b197a48fc73a918525c20f84a1983e1074610044a188d122ca0b8415e821b007a0e4c15882c529a2481cbc782592d7e44ac18a8eeb320550ce5f393cd1f5247b4a3794332f1e52d410197730c0e18343058a4b15ce5c2cc5991c514be58ec5f8916118ba31cca449415271a3304a328c6f18b2310cb47974f2d9a4bbc934966b1fb20e3cbd3876724395ed6893999d11a20fc482282e111ba237c931960d2ece5ed41d19a0925b256748f2822d26595ed617088df2c1a30e458e8ad327a247445af88d12c3a4cd49158c4f214a31ec65e8bfd1bd25ed43d795b510a2199c33d909b1faa680478093c708b22b9c9d58b352b7e5694b0f97f3149647148f68f432cf666c4b28946f092e412c88d9559330e1c745f999451e9e681467688252c06381a90ec64f243950ce468830306123ff4a198037335248cc13a94f0a40f00f41a983512866481ac1ccde930716676cce9766a65b08149ae83072a45520641e86092901498e893812b05c20fc4951976724c64cb482c981b069e4d9c46891652c3a682496c9225250648fc97099472462013401b9121080250cc8918275248667d2890d23f11a258741f882e1210e0c0c184994922414d9ebbe9766a4c7313c893812b07e241147d582e1199a237c46e9767245642945fe87af24c6026c0508eab16be297ccb59367311e5d9a9b3c8d115a65874a168ef5250662649b393bb32d259ecb21840505463ac467690c91d76189c30f867b2136479c7cf867b0f5e04ac170839303ea40ccb5f94b50df24e149c495be9f3f3e7c1e696df1df6613c7af99210c1a3ddca5a8fff1f0662bc838564391a24d9c46f88dd2ece48ac82291272c3a0284a168eab013e1ebc09582e1214a6814b9896432c3a4a0c050942d22ca24543d7812b05c20fc4951803d0726466c0fa903305664324b3796bf296a1be46ed93852b7e4c4c9c493252115590e46d96430cf6460cb6f96811df648f48458f5f0c4e1834c908355296a3ffc9c298af0de6406c7c590711f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bd4c4c91b7208a2c74593997d16662cf446b90a9119e4dec46f88dd224e427c5258f072de62ff4b929323295a51cc7d58ccd213233b48528cbd2da22984cb5953915a63bd4c4c91b7208a2c74593997d16662cf446b90a9119e4dec46f88dd224e427c5258f072de62ff4b929323295a51cc7d58ccd19da429465e970d21361354ba8947f16be556461c94472722310c8f793ff23ee47ecbba8fa321d2471c672955d2e52313c62c56d197d22fc460293552da22d7c7918c392e2a310c8f793ff23ee47ec975947f2eea3e8c87491c719ca5574b948c4f18b161c65af9870a0db330457394e71f594bae26a986aada34114a8f82bd119e562c8b2912711be237438a809b213e00f4b6496d101ce66841f092eb2f8641148b2912711be237438a809b213e5b24cd083e120d95b467658fb727660a6c6cc96f92da141b68228ffd057a00f41c988dd3242048473c906d2952402485f99f727b541b601e83931ffa39e483681f72b123d9c97898332a1967dea6899f6aa73237489388df0e2a5b2484c88cf2a720e8cb1190592876606c09592311f72618ab11d1270c1254e484c88dd11be1c54b6488d72c46449c30495392132237446f87152d92527c93688cf0746015482282cb1e35588e46d9481119e527c46f926d0746015489388dd0e2a45941658f0f2f863b2c7bb927f01d65e7c8ac90ed29560f9cb11877b0c465e1c87c59a187266682a9cd099119e54e4c24961d025639bc46790992a726124cef88da9cdf236ca8f910caa73411484c953926462fa489388cf0c12235c46e88df28e6456426a947f14c265ac99a937b213e292c7379899236e2ccc5fe8fab199a33b48528cbd16be5d8cb3d8dd115ce313ca7c954517e241349aa91ed163a54a461c971d272261f2a9cc8d7119e449c46f88dd0e2a1a2c04d909f208a5b2484c8785107a4e04a9c80491ffa3dac7fe8609072600f415e952932ee455c1c9816302a641b4c015157aeb24bc4076958922ae4f14ae94f6baa523dacc209285260e248419093c52cd154e646e912711be233c345883d270241148b2860911ae527ca39915909aa51fc38a809b213e5b24a9c99b91b8a0a5c14e828f018a56e4bed8f4902a6055489b4dc59d9603b48ab95291d8966e646e912711be233c30499b901da455ca948ec4a397237446f90451f56333467690a5197a313cb9792e3239554e6467949f2a723c6c14b829d018a0354adc97592fb6054c7a455398726233ccdc953901ce0324c908dc52d75527e75d90ec9e370e4c46799211b8a3b2c090906d1e355aee09096baa2031a54349947328f14266468912711be61143d288dd11be234484c9101293e449c38a88cf03aa3c3c7bb8f511d9a5584c3a99512fea3fc4cb08e791d126314795587d988658de9718c5923ee58dac62d8c5305661f47ea549f91ae2344893909911be23749bc949f2fea20c472e860924da233c8808055059654e47bb8f530ef645627a9d379114e1c547a990f92816494cc6f9934a133440489388df11ba1c54b6490992876606c73c93f9919e026c9fc509991a2233c88082cb224e1a2ccf088df0f4a182446b926d0746237438a96c9119e0154b69953901ce3ddcca38ffd295643dc87c94b50db21d941a288231d4a426441d98ef2f654406893910111a260acca154f58c124562994c7152f3e43b431185c30b8a4ca289ecad116be602c573913ca203313c61c910129ea236c99188d115a2237c46e9127213e5d5c530996b1dea6264467937b14963c24ab599df33ce53e47d490a523da2cd459e90450f4a1a2c38a96c930d20af45f483f102563eac666809b17fa18246768cbd16be616cc298bf125c647dc8fd914510fa66dca5395832326422ca1494b506a63ff478e8d730072500c71d9134a28b3eacbba8b1d1f464514b434e3b9ece38eab43d0e918865a1acefd12711be1e9434588dd0e2a5b24c3482bd119e026ccef92852e3254a46fc8e7ab3bf237489388df28e60fc482287152d921824cef84d528fe46140d38d7321da3ff4c7285b732fe257cb6259df8c124562c34c3f11d0a3ff48458feb262652d4c6a510191ba449c46f88d728e6440426a947f30d230e4530996b15a23bd4c4c88cf26f6427c5258f092ad6476ccbe91dd29f23ea48228fab199a2ff467690a5197a313c8f699dd94c265ac5688ef5313255accbe8be92a8a2ccc5af8dd133ba2b9c5f892e3180a47dccef942aa20323443049158b0d330e4530996b15a23bd4c4c88cf26f6237c46e9127213e292c784956b23b665f48ee94f91f52235ca3990450e2a3eac666868b0f4a23443048ced214a32f441e94812c2e3fe426a885330d235fca9f86492d5214fc88086a917ce5b745af91ef1ba22fc4ad88c4327fe47dc8fd97751f4643a48e38ce52aba5ca46278c58a9eb0fc409588dd224e237c38a96c90d162344304883d29023fe49c0885329ea0d1c6bf94b51ffa3b746b95637a3f65ca4b1b53d587464f52c99d3473265472e5f891f72b6250ae8fd8c432eea31647d19729285547268fb8c4323f631648e4972923955c3e93d8e78b1f714fca8459b7a80a650c2698ec0a837233c0ea819d247e506c02799b6b0172d7cc05505ba0b663eacfad0e91f4547e68748f04a2e32d7c6e852cb989e3d5e8f88c5928de47647ab59b9b3724b2c7db58e58c12) (q (ReplayFast.packedGroup 6 0x58dac53c8db2a3e0af41c997592b1640fc9d981c91cea368c0898127233a3f2c16382cf314e47a41d992a2b3f332f46668fab33f1484e6229213242a4b8c7d6972923ee624aab5d12711a255acc1594f4aad7449c46888dd2ad6237c38a995f11c155ae46e912711be1c54b6488d10d16678430488cf0f4a026c97480e51d0e55ac03f81d502560fc47dd8fff009e4e14cc688d10c121e946fc95291cf6384c70c901110764ca2cc6d98d22263a0c8ac81c52b36502aab5c8dd208a449c46f8a6132d6233c9bd909f14965df4c4c8ad11e1255ac8ed8bfd25d232f446b997d23ba53e49bb8be92a8a233c46b937717d223446bb8df92b8e313ca398b331f5633349bd909f149629845688f0917fa33b4852980b227a2fc46c2935523de30e446b88d1214a5014a3f99dca6ef51cc46886090d161e94743871529023fe4b86883d10a613546bf8fc70cc21b5c9bb95291ed14ba689388df11ba1c54974936f2eba235c7ae93f933393d7646e88df25d2449c38a88cf1eb623843eb8f5d28161e94345809b0f0252ec7e780e727ca433a7e7d12711ba237c9748f5b11c21f5c38a8f5d28165c3446d8fcf007a4dbc530996b119e4dec84f8a4b2efa6624991868b0f4a1e04a5d8be901362ff4822925f293252acbae88d702563eac6668b3519da429465e8ffd068e3fac98994b5163a6354593969718722cf4bb78c4f29f23ea48f68f07224e23747ad88e10fae237c38a8f5d281621f4b8092f127013c1e5698f072de62fc488d8c0525c661c48e452f1a5e2531a7e7c8dd224e237c38a92e91eb623843eb8f5d28163f3c46852e9a5d2237c89388dd21325c94b4c88cf01366194ca092d910a2534c341944330d15a6646787152fe21a2ccea8fff01365bbcc34919b91b600f41c986670f4a5874467919b2b165bf4a8f82bd2d3248fc884829d27a662a497d52e9919e4264b9292e9224e5fd446d9875072600f410d99611cf2045cafe877f308a6722afed0992e4a233c97497f511b64114c3a83930436658473c82bd007a4424136826b2bfa4f1446b916b022e233c16592d90136459402a8ecb31ba03a4be384012e2247a4bb5997ea2d7237489388df28e64bac7ea916b29e62084c28949eaed72144bb557f591be235c45388dd224e1a0cbfa8839105e585c3d087a70ef64b94c3598df1e1e585483888ed1eee3a4ca7587ef0fe6207ab0bd1270d06237446f88d728e6581cbfa882f1072229c38a961709aa502cb518de70aa64c4c42791ad1d76606ca4f51ada24e23743c288cf0596026c02a88d711be3c3c7658f7701da45bc2eb91ad29fa4b92974c8df11ae229c89388dd0e2a5fc43d2868b0cce2144cea8fff2dde628cc6a986911b64f4c896c8df224e2374c3488db007a0e4c38a88d7114e1e9433398a301360af492d912d05364f1474e93f125d2502cbea8eb0b037166c8055869ac0e5aa2b92d099119e449c46f88dd0e2a5b24b9281d502560fc4c3483a320b250ecc0d8d8d1f725be4c6b5869a08a449c46f87a52e4a237438a96c90d1661a4467809b213e04ac84c961d2a72373cb618e6f0f0a5c34c78804920c6039cc97829b052e0a741479241337a4f949908e3b1f6963c689388dd208a233c84c97252c3a04ac46f87152d9254e4345909f0f4a026c6e78e6f0f0a5b0c8b2986907e24a8c7fe908b1fd64c4c1d094b50dda63c437c8ee72d865aac0fa910c9dcf3b9cb58928507c23ed49ed8e891d3239e414d8201340d373e1f8812b2546233c6e7803720c6039c6b9992f034e0a5c14e82c7059e0a3c9a7974923d1373e8b287a530d20fc409592a3119e075438a8ffd21163fac98983a1296a3f1c3718f2b1ffe3a2473c8dcf2d6237941f093db1d323edcc088297034e3ce2b92ca6132d654e45698ef5313246dc8ed972517ce477c467937b11be2374893909f14963c24cbe93cd208a426438a96c911ae236c04d95df2f8650c45f8952f26aa2d7ca39970d09aa51fc8548fab199a4cd467690a5197a313c6fc8c3923da458497191f723f65dd47d190e9238e3394aae972918b2310cc5b8b1d1c6d5f0e46783a32f860b2c02a916511ae3c3c7658f7701ce03a4075927f29560f9ccd7916f29a20e3c2ef918d2ed9577e46f88dd214a5c9446d909b14c265aca9c8ad31dea62648db91db17ce477c467937b224e427c5258f0932fa4f345fe95452ea22ccc59e88d72152426499a94732e1a135457391bb2de62fc460295b12e2a47bca3f9045199a33b45af8fab266a32f49f1974b188a4ffc8fb91fb2eea3e8c87491c719ca5574b948c4f18b15c96822909911ba449c46f87152d92233cb9295df328e66841d783b12e4d5c965fe8a6132d654e45698ef5313246dc8228b1d164e65f49918b33167a235c85488cf26f6237c46e9127213e292c78396f3295a1c5404d90992d923eac666933519da429465e82bd2e4a0124cd0928518725c647d493912a6647bcb0488df11ba4294530996b1dea62648db8b2732fa4c8c5998b3d11ae42a4467937b224e427c5258f072de652b47d48bfd272247bca39933519da411465e970d09aa2b9ca3f91b9288e310c9ff91f723f65dd47d190e9238e3394aae9729189e3162b04cbe917e230145af966d2ab2310cb0493ff242a47dcb9491fb2aba33948e38fbf1f4659348369346ae4b2984cb5953915a6) (ReplayFast.packedGroup 6 0x42e6090835306954bf6aae8ce5238e47bca33946f19824bf466890b89eaf3eac65e8ccd1eae314485291ef27fe4ba28fcd81911bd416e82d8efea39b33b48e35065a0ca47348fc5933a39a519c7828cc132653ec646f87671f6150a609583f1211650a4abd5893a5c6310ca448c5928ce624a915cbe92739624e65e9892a203237446f91012456449c3d484d12ad61c547ad91272ad6440446e84d121193d6e4708f5b1f824bfc92f88d72eba526446d94ab070e089415e94f7296a1a2cb67881b08b63702846c2e7211a237a880d56b2202237c46e8d75208a449c8628405119e026c0ea82e70e2a1e94345866710a251a4a3688cf0136449c345910103aa35d446f866710a251a43d290c52ad6237438a88a7314649ec88e8d7511be233c04d91270d1644040ea866710a251a4862956b11ba1c54be693792dde5fc4c348fff2336520288ec8d102820e24c1d911d31aa39e4c8c8e8b0cbe5c3ac8cd9191cf6587cc34546da8da233c04d868b03aa199c42894690f4a1c54be696ef31aa48b442898690faa4fba916c8db070e48b411282bd1d124064ccc991f211151b6468946d307650b4b7797f131aa5cc47ff919b0f0a61a4b0f8fb49d130754744811f334e500ca559055222636d491f8db703ea5a2a880cd7511be235c45388dd224e4314467956b0e2a026c88088d1071260ecbf887a50cce3ffcc51840532ca0a6c74e8e72a20335d446f88d7114e55ac89388dd0e2a5f3488096ef2fe21e947069529295d35d66ba88d1119e55aca398d97025607541ce88dd224e237c38a96c90136393c20292649c9f23847ad8e4f293221f4997919310365ddcbce94b528d151ce46e912711be235ca39936f21522984cb58d7515a63bd4c4c91b71666476c46893352ad60e7482287152d923eac66688cf26f6429465e983b28922ff446d8be7213e423484d91df149613548f38f092cbe45c461c947f16be2fc488d8fa915ce56c48f78b1d20ae539c62192151f5a4ffcb948cc12d2247dca0a93472696473483299f49aeb182446e912711be1c54467956b1aea0e24a02956b0712449c46e868b0c120e7446f87152d924dbc8ac94490ef2236c41e9840a80b235c8ac940509a65b3cb0e84052d86489ccb24d75919e449c46f956b11ba5f3438a868b0136427c304839d2d9235d4a4088d71f0604ac1f8908b211a50a43bc929906a63c74b61956b080a235c1f8812b0c1223748938e6d245a3cf415e9783337a3a0ca05853f291a46247b3913500723ff4ae59180a533236c94c95090c121924a4a9668aa13502c29f950930523ff474394951d89520689388dd0d161824a4088dd224e237ca39956b0e2a5b24be6936f211a1354a3f84050f4a18247368f3d057a43b4a8894ab29aa51cc9b7860929560ecc97384d50d161e9438a940b0cc25ebca94918925aa507440d9220a9ab535494292e728163a0c33097832f5e3b6ca0355118f4a1c54a88947309aa51fc345809b0c1245ec942952925ce5c6473d940b0cc23f1cbd798d522ea206c39e955aa903236c94c88df11ba520441e8609224e1e949388d7f0e2a54fc32786492d5214fc80e52718c4649c2973c53f0c124b9c8c488190b62528a910d2212ab54236846970d1cda236aab5c8dd224e237cab587152882623c848812b11ba449c46f87152d9255acb7688db2502547c01e8393057a134491e99492466044c08b9283217a4c54b2a82a505424e8c9b797311b3236849979054b11f623cab5528191a2449cab584d125014246893956b09a2424446b5805a3da4b8c974d46f291267e2ab5d56b119e4ba40729127013660d416598051d763f2cb3c8da31aea23449d982bd11b65fd48228cbd11be237485288cf224e4ba4ab5809b300a235cc1a8ebb2cf235d44688c3916be2984cb5937b14965df4c4c91b72cf6560407282cb1f96368c9d98ad32eae5cbca568fa9057a2f9c8b091ef189e4b8c8fb8bf1266a51cc975947f2bde33b4cfc972918b2310cb479559163a38da6bac609293d55aeab588cf224e1a2c46f88dd0e2a1e9404d909f25d203947438d7500fe07547dd8fcb1ffe013c14d8297053a0a3c81f93b31ece36b4b64812b2e624f74c008da926de4e14a69941b1e865c347419735281535d6ab588cf224e1a2c46f88dd0e2a1e9404d92e901ca35d446b91652fe2199c42899d52dde229c7ff98d530d2601c89688db1d7649cc8235165a08a55ac46e88df11ae4dbc8b288cf224e1c5404d909f25d20394b6498a7208a3eac66688dd224e237c46b947314c265ac467937b213e292cbbe9899236e2ccc974956b18724cd48ed809b2bde33b48528cbd2e1a426c26a947f15ce4134b2b997d167a4774a7c8fa92376237c46e9127213e4ba434588cf0e2a55ac61c8a6132d64dec525977d313246dc8ed933511ae51ccb8684d515ce4134b2b997d23ba53e47d4947f2d924dbc04d90a533c252047fc883d2626214c62791ed2396237489388df2e1a1e143d280e50e2a0af4bac958b207e5b549d9815f0c3a3d9c897907122aa3cbc9d18fc7278a524a8e5cbe72dba472a8ddcad323765bcc88d91ef2c6e4cd4467937b14c2292cbbe904d2cae2cf4af78ad323765bcc5fe80e511be23748529127208a32f415e93b3163a368c5af974f1f96417c5f99945053a313c909563797ce2fc4ad88c43189e))) (q (ReplayFast.packedGroup 6 0x182c87790d11d764a246cf8db320f54a2646688db11aa237446c921111be433c46b860b21a2427c52491cf2152234c573905b321a4a24c848be717e254bc5af8b331e063bf49e693552516188c30e8ebb32b2233c716990911b6234cc1d8ced00aa5754b72860b091e0e8ca478fd5338a199cbc0933b0cf6214441786ef0f46533aa47cfab18f6333462792669c1f236c46a9211119a182c24787970caa383c446948ea19f237446f88e10e32235446c88cd0c1657e49e090cea9bf0754a6f9248a6bf2354466995914c22924cb791bf26be2b4c53b84dd284d47fe530935f949223348e291bf26be2b4ab48d69123fe440c8e3d775238e67d2881cfab19c9661699a99849fe73fcc88150f391c2233446e887d091e4844a4c871921e64ec476093c10eaa4a72877c8d921de23547b988cd11be23849e090f310fa2372877c8d511b223343059158b07b23849e088e1113e60f4877533f94c22cd452491c5163a594446b88cd267e3bba7f1c8db119a2344221860b0f2e48447f18f6eac2b23748389614a4cf2f9c46d88dd187265ec8529161197a4b129c3ce77270e499aa87c8d1119a182c46e950f091e1e5c908887d26ea4ebc70a98fa9ee73dcc6fb88db11aa5c3446c88cd0c1623742478797329a21f47154f739ee6235446c88df2e1a68348a4c8db0cf6233430588dd2a1e123c3cb994d10fa1bdca4895c505c24e143ec91489ee7236c46a970d11b2237c46b88dd1c5b233490895d528fd543e46e87972a1d5c3646e970d119a236471689431ee6237c85288d3119a2364716840511b65c3446a9a0d22aa4d0c63d8bfd21362d7c5f38a49239e2b9c82d989923b63bf48f38ced11ae46dcbb090e12cf65514ba88c391e753dce1708f73250a5c7ab86c8dd11b6237c46688d532f630e4852848f2e1a2364716840511a64554d06934318f629248e78ae720b6626433d8ced16be250c30582e131763dccb3d92852dba4764cea96eb2922632a8ecccbd17fa236c84d8b5f17ce29248e788d315ce416cc4c91db1dfa479c7d491ef28de67e4a448c4f25c55c3646e88db341a426c5fe8e2d16be2f9c52491cf11a62b9c82d989923b63bf48f388d5236e59ecaa29751119a235cb6b8a6111b210148aa867b19da237c852970d23b2575463d8cbd1ede4cd47598c4f23da51bccfc948925c64784c048dd12cae404c8df8ad3324a413a79dccbd2dba47bca3799f92912313c9714eb38cf66754c8751558c161314c17928b21a54aae3e58820a3b3233490891d8aacb23747958797091e4a3c73d82872e6255927bec66711ba48444668797091e182c428961f2c0e4c2c7be8f172dd64f247f192ab0d2e1d448aa50e1ac3e643ab86c4c72e1938b6d0688d911be38b446988db119a235446e921121c20b9c46d8eb311ae3cec1428f9d246e4662870c67b119a236c46e879711aa123c173860b21c20fc48378f1928223cb47a195c92b8a5d4a870c8d321c2235a759c8dd091e182caea8f6f1bfe37dc759919d297208d49429916aea7205498550e1919a2374aea88d511b648443cb848f32f60b9c3058f6f07123acc8ce82351e5e43849429753215e56247a195c906aa2054b1795c526154bce62792c49c5b236c33d88df11aa23644698e2d33aa4bca716ca49239e234c573905b3132476c6278ced11be236446d9a0d21362ff446a8be7119a33347d588dd187265ec852909f197a31ec5af8efd23ce3ea496296dd2cf62c74bf952f3919a182c46e92112c0e5bacc8793c925e650dad06c8db11ba235446c9211119a182c3cb9a0d119a2354716982d2e16233ad06c8d108863f8c7b7c8db11a2110cc1b883d1ede39da946d8372dd5584642896a2b3ff581c90888cd0c161e5c2479599201a67fcb085149a7621d3c4384e2d919a236c46e88d51c5a236490888d711be5754a3f4e2d9c5a233446d88dd11b2131cb8688deac2b58548a44e2d91ba38b41738405045e236494688d29c5b235446688d90c16456446688dd11be235c46c95d511aa236c7558e2d11aa235c466995517ce2d7c52491cf11a62b9c82d9899281259ec9e696d7119e015416588dd11be2364aea88db2422182cb728ced341a1e5c24783a32f562b4cbd688a72c0e5a8c6f390ed2f3e212c42797d520e245bcc77859d29da5d1abd6c8d3266a473c573905b31325024b3d90a518f632f45f391c52cae37445f8952f26aa313c8f6946f33f252249718c3922c15eae46b88cd11a60e8cb6b88cf00aa236446d96e50f2e110c41e97ab2f3e188cbd697d529d23f0a716c8d1107a38b4c675a0d91aa236c466997b11bd67ce46d88cd11b25b5ccf988cf11a60154d0650139dfe2c74593535fa6be413ac67c8d1306e20f4c675a0d906a182c8ac90ed098a130cd0690132a826644bd69482a3b319ecaea9a0cb0db4854c3656f1ade24762931d3ff242a522493151f1989e47c2931d1ef28ce51bc93159a1ad666682af4ce77200657a2818c83b20614ba68d482cb25a9462e46684bf0c22462a7b7c8db0d023dbab19c61122b140b666e8cdf205a58cc1b380f325d158e68e891dab1272fccb47916131255ba6466861111ba5ba4b1c915ca5d303d4475510597fa59ecaa291051e4a54d4c4f93a6ae374f14b8d5447a88e310a922cbfd288e59b4a1e974ead3f5a7c9dd5263a82a3304bba92632489) (q (ReplayFast.packedGroup 6 0x5d2c62288dd18724294931515591b6236483888cd11aa43cc46f88d322aa587cc8788dcb0e7236446a88df21e6236c466907130e63c0a879c8db219e426c5fe90ef29222d7c5f38a49239e43cc58e96391dfa479c46688d5080a4d0c63d8ced079a234c573905b321a55147d597511b0a236c867909b17fa2364877949116be2f9c52491cf21e62c74b1c8efd23ce41c4c4f88d315ce416cc8695452ea2233446f840511aa45549a18c7b1f3a19ec67683cd199a383c41a8c3b25565b747f991f115a66424c048c432de25224751969130da5d2caac8f91330a29dc53a8b350a6249c49b14d859fbe2fc4c048d8525963d5c61c8c42a59732f46668c3b18864b2a7efcb1d11a629248e78ae720b62c9c46688d920e2236c7ce93350cf62d7cc4f99092e725e2c7ef935f09c2509a938c7ad24e143ce46c88d511be43cc46d549191a6236446a949120e2587c86788db0cf6237c466860b11ba3df4b03928b27924342a48c8db219e426c5fe90ef1e0652445af8be71492473c58e96391dfa479c838989f11be236446a88cd11a62b9c82d990d340a41c446688d511b2505c46e5a05b40a33b49a18c7b11ba65ec247981923f2509cbc55a05833a067c46d82f1340a3e727c8c8d3266a2b9c58e8b5f20e2627c46a8a49119a5564ba7998514c2656459a587391a62384c39860b0cf6587c7ce8f9133da537caa9982ea923236c46f88d921e62352838d07111be233446a88d90c16236c46e8797091e4844a4888d511b223747f197dd11c20b9c8778f0324ea10144698141071257c41bf54918cf6581ccea96111e2e52449e491a1251d4e5ec2c9396afbb5f748385819a39e2b4cc848eff321a6062838d07119da236c867909b17fa38b45af8be71492473c58e96391dfa479c4698ae720b64744bf998f52a8a5d4446688d911be333446a88dd187265ec852909f2dba32f463d91ef1f5651bc8fd9149238e3394aae9489189e4b8a8a4cf0311be2364867914911a941c687788d911aa3c0c716819d033e41c44698405233141c67f188dc9c5b235446f88d921e6236a781c8db11be233446a997b197a236446e9211214a30e446b90a91492473c5998f03219e2f9c716909f18f641c48708fab11a62b9c666905b31325024c8691df279a5b747d491ef28de47ecc4388db11be233446a983d11b2237490888d720e2438417088d30bb237fc6fb96e51fc6433c24787970c160e24c2f9507251651f480e8e35278a4c2c78b97b32be9621e67691c719ca5574a448c4f25c541c646d867b11be233446a997b11b2235c46e95d5242260f48389887114e2144c8796071faa0b842a98de7104a4d84a0e8ff13381621e46d88df119a2354cbd8fab199a41c467688dd11b2433c84f8c7b11ae38b47f1867b197a42943cb8c39215229248e78b331e062f9c4698ae7266a416cc4c9409321a477c9e696dd1f5247bca3791fb238e3394aae948927fe310cc049909310e20f48bc91fea0e3235446c88dd1fc6236c46f88cd32f6235caea9211307a0b9c1c49071114e2144c8796071faa154c6f39361283a6702838c8cd11aa433c46c88df11b6237446996e511ae19ec24787970c16617c30e862325164c2ca6790710f46458ca7659c186aa0c8cce08324b0bf236c46f88cd11aa65ec7d58ccd11b223747f18389307a0b9c8678405213e31ec46b8e2d0cf632f48528797187242a452491cf16663c0c8778be711a62b9c99a985f20b62c74c7f989928126434c04911b23be4f345af96a518863ea49af93ff23de5944a4491f72ab25574a0a974b19ca4854c99530b8cf61bd4426930aa9db53b47b453638c16236c2ec93633226483c74d888309063e2cc18583d91ae237c46c88cd307a233446c88d50c164562759c88d2e3d66164698ae733094e5e8509396a66f616499b90a0a19f237446a90cf1fc62362867c8dd11b2237c87790cf1d66067c0ce88cd11b64a2420288d52422182c46994df249e581cb088def2d4d493e469924f33693ace46688db11ba236446a921111be433c94488d7080a3acc46688d921de237446a860b11be433c94488d72dae1014cf99159098e31ec7558cbd19da233c165995517ce29248e788d315ce416cc8693cd079a4294bd5990917e254bc9aa8c3922c247bca3799f92912313c9715289a19e0b848779289033a067c46688db11b2237c46a860b11ba123c3cb88d32e160e8c09588cf201a12fcacc90d11d766484ab280531bfe67fccda5289919a236494484c718f6237446f90cf21de236cacb822d0462383c65e90a51492473c46a88d72152234c573905b321a5bd45f38bf12a5e2d7c5998f031dfa4f349aa94350f2e4d7c99a8b1d2ca2556470091ef28de5a3cc1d8ced32b2233c02a8a612baa38b49088e072df2581c870990f28f23a042a98ad31b3e5af475d90a125da402ab7ccfab18f6333462792c4ab2f233446c9289098e31ec46d88df11aa65ec65e88dd214a2d7c5f38b331492473c46b90a91e063bf487790cf11a62b9c82d990d279a30e47d48eab189e47b4a37959705060a14b7c83c1079e60ec6769959119e015499a8a612baa38b49088fab07464f54933960721c251e48508ad332124f8cc495267a1de29248e788d5219e643446f88cd199a499cb7a98871af646fca2c8d8ca513235446688d732b2233c469805511b2) (ReplayFast.packedGroup 6 0x32f463d8c4f25894e5e52488cd2a6a4e5cb9c4e51919a184c46e848f0f2e60dc72895052dd257ac73d50a1abf2233446e96c31d66578c1708ae7214a3afc46a90cf14920e4c46c8b5f32b254a4530963b237e586c85099a11e565c6c7f7563b9492473c58e91d111a62b9c82d97f32cf64754afc90cf2ebe33b499a8c7b119a2374b6195e31f5632f459388d5215230e46668fd32c7652b47d499e9189e4b12cf4c8d3266a446ccf4970b241a2fca759c8cd11ba3acc84f88d89d6729248e78b1d23a2234c573905b2fe658e4b6188d521522c9c468933515a647147e9976f23ba23748528ebf187257e466690cf119a31ecbaf8ced11b22d7ccac963b14c252b47d48eb3197a3eac170971f250a6684ba78bf333d2313c962571f9f5632f461c8a49239e2c748e8905b2fe65b0c46a90a9164e234499a8ad3238a3f4cbb7963923ba58eca568fa9119a182cafc90cf2ebe33b463d88dd091e3334b8f91750bbe461c850974f17e667a462792c49d672374aea88d50c16123c7548eb3298222349da94b12792400cc3d8e76abd73844af54ebf91be2374b6188d9329b233446a889f10fa6534247860b2e3e575475f917528fe4f04a3a86051e5616ccb9b56c3ad862362951c52b228d5b0e46f88d5119a23747ca95f911a65b0c46b92a3033a433c466967f11ba427c9d18c7b1492473c58e91d116be123c3058bfd166a30e417094db287e5bf4202894322b243b41da976919da130c945910d15a23bfc9dd9969164e63d459e94f91f522b9c8e2985b27223d5c7b68faf1ca2633c3cb9375306e4e1c3248e5332e55bf6afc88d72cfe234c95196c3033a433c46688dd213e4e8c17094db287e3eac65e8c7b1492473c58e91d116be182c8528b351872333462796fd15a23bfc9dd9969164e63d459e94f91f5256a4b988f3d19da4b1488d978b169655542ce90eb220956a661c967f11ae57e49518b5f1492473c46e88d3033a5bf45688eff32d22c748e893bb31ea53e47d48b35164e2cf48678c4f1f565b0c9d18c7b119a123c30581d5025642941f88ccd22ea5234ad48da72bf20b841f888dd219e23347768f3d1ffa564474294bb1d064a926d3cced258a446cc2d8ae72389443617088d703aa04ac1f8910d072607d46d395072b120c7cad48ffd029e056cc0950eb9eda2fa2741d0491e2d5bf6afc82e12d86433c9d188cd091e182c46b812b221a5bf474197312b22523487594bb279215d49fb543f919a237484f848f0c160f3438c887d07a250fca0b94c932365644cf8928b200652ec8d494111cae4e12a6dd5f905c2234cb6188d72546067486788cd11ba4e8c247860b03aa04ac1f888d1221a5bf41c981f529b6369ca8395892b523ff49189302a547233446e848f0c164a8c4468f47119a57e446b83f111a607549de88dd2f263ddca1b92a302565744247860b2d86433cbaf958b246a3aa480199269e8f23442a485a4b24f59c4c938f4728514a8e466967f11ba427c63d88d711a60754afc97931eee313c9de848f0c1604ac85283f1166a30e452491cf197a0b849518e7515ce416cb4f91851cea57e417088cd11ba123c30590cf0e3221f42d2941d0a7e543c1db96a70fae1984a529014aa1f233446e88d711a60754afc97931eee50dc73a860b10fa123c2d2853f200615149368ae7197a427cb61950f2bf2433c466975f233a5bf42ba857710424e8c9e0941eaa1f2b44a878be911a629248e7905b2d3e3abc8ef91c52bf2235c0ea93bd119a182c46e887d091e1694a0e871902560fc417092a31f5631ecbc98f77189e5744b3f8bfd214a30e466690cf312a070c2f881c12a6e544ca98954529f23c94ba892e32912462c99f8bf1180a59b46218c5925fa33b48a582252786497484395dd23d146168c28b1d250a378c1f18b27291a2cf479c8401080a2d7c8858ced2cf665a4a7c8fa923da51bccfc948925c6446c7f2953514c22d2c8138f1723153ce659a88d31492473c573905b11ae2c745938b3d2bf20b84b4f8eaf1f5631ec627967f11ba429461c8ccd219e3ce479e96fd19da2b448e299e723ba53e47d492c522362d7cc2d518b8f5e462c7d893b69ceb57e417088cd11ba235c469812b07e20754ae8848f0c165b0c86788d12b164674b7e83931cea4e8c0fa94db1fde39e40248da732413e56247860b29823e527abcbfd166a30e446e8f57163a4e72b3fc8cd2cfe234430895f911ae0fc4867821b0596234c1d1812b03aa416402a90692c32235489482e1254650ec845819d069e4d0c86582ad328e06547785619acfe234446988d7074657e4834905903aa5b0c16588cd0c220ff4170908b28760674b0c8efb2fd63692a1dd5f90746235c170908b069e04ac1f892a32876075402a912920d2433c10d88cd222e57448428dc31e22363cc148ef11ca2496a6d2d9fb2da559feb8588d6a97b2374a468f17297957e6afc88d4a8b329dca2c96b309ba59faafcc8e1119a236430588df11ba1c64afc93c122b14e765f4939d1885651e0958055328e369485d59a1a8b26682c3dd87b1cf5433e46d90cf21362ff446c90ef29222d7c5f38a49239e61cc58e96391dfa479c838989f119a235487988df080a234c573905b321a5514ba88fdf30122fc4602971510a23e6c569934318f658c465e8f9d19da0f346fb8dfb1f7a455459a99852ab2)))) (q (q (ReplayFast.packedGroup 6 0x1f546f788df2c1a429461c8a49239e3a7c46b994100aa250c46c88cd05962374867821b1f42123c30595f90726562c4288e4b2c2251dc413970703ea594c8498e792a0e0fc408f81c329f60ed488b4e9f91a22b449468e9f29463bfc5f48cbd15ce6624cb491c52cf64cdc9e691612f924b8ca379489282a5dd47d190e9239a557433399d50da252fc87b519780aa0b2c86791971c954f5e466982d2ee60b2c46e90cf04362364c558eab1f4212fc53096a72bf2587c7408def11ae237c5af93d7189e234c0ea9717306a2344568928d17d22b9cb1c8e9f91a22374247888d1d3e53647088f2cb15762ac46656a7abf22364b5387d31be256b2b53d6a7119958e646f88dd214a30e452491cf2c723bf482d99892cf64f34be48c7b197a51bc8e290cf21562cd446b95f92c1a4cdc78297c126893c2e46e87671e1558e658e9638aee72364466860b2ee6233ac16cb3511be2364afc88dd2c1a429461c8b5f18f623343058a49239e2ff4428982d11a62b9c82d8eaf331259ec8ee8e77098a48446f4868f17d229848699671251632f498e88d115a64cd48e299b122364ce492a944728de4ffca44993928ce313c62c4e7796be29248e78ae720b66624b3d88d3305a57e44288bfd11be236446e960d214a30e463d88cd1cee1c6c78b961f1f2a12fc5309647197a5a8c5f49545285e3c94c2c9647197a30e446f88dd214a2b9c5af982d11a623644668f952bf239dc428871b2d46583438e8f172c3e433ca17848f0c163a04ced910cb0b32b448e2933730b150be46684bf14c231ec4688ad3266a313ca17564791b2237c46e8e771e2e576c4664f95b156233273bcb5f1492473c573905b331259ecc1688d32bf22ff446f88d911ba58348528c3918f6233473b84bf098629847ea8f95197a591c46e8e771f2a32f446c95f9119a130c7ea96112c36313c46c95f910a2209ccea961f16be29248e78ae720b66624b3d8bfd17d25514469982d266a233425f8a611d5e477446b81d5166a237c46e960d214a30e463d860b2f9251bca178ad30aee528c7528f2525c65224c9c946718b2664c795964511ae57e48678c13274e1afcc5283f12b6d5916b2293391fca5accb4b978aac372364afc88cd09863f54ad6564791a22b4494695ad238a2fa4b0f93372236616699c8c4f1d5e29248e7905b331259ec8ee925528de433ca1792e330b252249d39646b3272cd446b8a49119a664cb0d90de9e4b29248e7905b331259ec59a88d7219e446c792943d1fc950be7578a49239e416ccc4967b23ba5f24a378bfd17d2551459a88d7238a66c4a17933923f93e5646c88cd1f2a237a73bc8d9119a182c8ac51fda88e47f2ad0d5c52b4160b6466982d119d38beb148e2f1ced4cde59a88d71492416c46699b1266e3f9286fd6451fca4ce2974c85125d1511e8678a49288e437cb225357a6ae2332974d1a925d254548014f059492471463d88cd22c24b8ca448f0528ce3164b2293332dce5accb0d96972ab22c74b285357887a57149ab92a29d3f152474f5647ac8e64e28fed2e318b25224a339939b27247f4bba8fab1f45511e5fe94469e0b32f4c9c91fd2eea3c147d5d0e91f564732afcc8d52bf2233cc2b88cca0b7473c82d88d2a39b33948e6577599da5dd2af4cfd52bd147768ee94f8abf3234cafc88cd11ba5b0cc5895e305c232f446a86131d7e29248e78b1d23a242a42478c39219e237c62790a5080a250c1fe8401314233b446c8b5f28c658cc530994d2a5249b463d8ae7293e416cbf98b2723aa59ec9cb8a49239e4744573905b2fe659ec8ea8b2711ba4294afc82e11872433c4668393266a3f4c8df8a772c366684a2c84df329d3f4e65e8fd32a6a52b4cf48fa930094e5e56891c5272e52b47d491ed28de67e4a4492e32236458410d82cb306a5b4c5f4982333f608fc1219588b29f3cac942994eb4072354247879b340562c658e8a4915a63bfc59391cf23a25fcc46895f91d7e5b0c46a90a91872237446688df189e42942028ced11b22d7cc58994d213e59ec57398b318f665bca9a99e9295a4b8c7d4948923da3a8c7ca99f89d7f237c75f8a49239e2c748e888cd11ba235424796c3187257e466690a511a62b9c82d97f3164e3acc143871518f65dbcaf18cbd1f560b8446c8b5f32b24754b3d8a612cba4a14399973120922ccc6e88c4f1e2e52b47d491ed28de47ecc1b95f9119a2374af182e115ce433c524963b334246fac1bcad1306e47145f4916125c64b14a448ced2aba5f346728bfd20ca48ac8b6565d91b21c6c38b88d50c26123cb2e948d260a3c5c80193c92e864a2c774576f91ba3acc38a8c7b2bf22c744698a49239e2b9c82d8b2723a25fcc8528ebf2c725b0c46a90a91872333486788d115a64cd4baf91c51fa633b4bb791dd16be54d4cf494ad1f525c7c4468cbd1f564bcab8fc8d5119a5b0ccac8a6111ba3acc38b88d90c162d7c38a8ae711a6429475f848f2e3e3aa49e491589d6723744668eb3213e2362759c8cd11ba5b0c75995e31f5632f458e88d31492473c573905b164e4744bf990a51d7e23548548c39199a433c63d90a115a2471446c8b5f32b254a48ea967b14c239445f493cd1f524e5c8b08bf123de51bc8fd973919da5f345fe8c05189e4b8ca44955d19ca41949a38cc128ce3164621966d257a4912b9ccccd1f56) (q (ReplayFast.packedGroup 4 0x395cae2954aab17233446c8e2f1d56562cc169959119e0b2c46980550c16527c9ef80550596433c10d95f905c20e8cbe099c51ce242e4988558b91b2237cc1692712bf2199c42890cf11a62334cac88cf2b1638bc46e95d51faa123c305962929761e443cd90ed0c3a4a2c79795cd104e608c8d494cf0dc943b646688d90c1643b2b14d5f910a2236446f982d2c52433c1c988cd11ba57547ea88a7091e182c40f90030aa653cc1709361283a0d54cbf9589250a4f12b0ac851200640d4b0a8e611cbe1bba797d5f910a2233446c928b0c46187446f95d50c163cbc740989b2a96399cd014e2f919a23643059158a99f399ca675629919a2374aea95f92c52400c717582d91b22334305982d098a45629e2d3c52b7a4db2c16d82d11ae237c46c95f911ba58348528c3916be31ec466860b1492473cbb982cb2d4e37bc3ea98ab097e3aac53093d7128610041fe90ed1d76234c02a96d3306a5f54627902d2c3e25fc8cb88d115a24a34a518eff17d22b9ccc49969238a59ec99b93cd22c25f24971948923565054aed88dca82b32f4a0a97751f4643a48e6955d0cce675436894bf22a1587e9eb84012ee60ff446c98ab1d5660b4466860b097e5a9c1658c7b16be433c10d90ed1d76234cb699835205a015462797d511ba3e8453095f92c3e) (ReplayFast.packedGroup 3 0x2364801960d080a433c46988dd05ce61e2b06c8e12bf2237cb0688dca58f238446f95f90fa24b1a801c8d511b2400c46684c70c164562801c8df2bf2400c470960d11b9400e46c88cd200613143059158a007433c80188cd11be57e446e88d9305a5754ac58fd51c5e23449bc8f1728f219947559959119e0b2c10d8fa1091e3c2cafc937911b2237c46688dd2baa229c247860b24e240c4a9493a11cf6395cae295eb087a4d5cb0a9146a007237cafc88cd11b22374c1695d52b162344a3c866526f23c5c7ea88a7091e182c4289271200657a49f89031206a4e84a9492d52a961e8c39f92e522e9552eafc88511cf6))) (q (ReplayFast.packedGroup 2 0x61e49a688d7114e51e49bc95290e2e4ba29a6c8cd2932456475588dd2006433c9a682252bb261e4ac884c50c16123c46f9731254a25fca5e549991ba237c80195f9080a238444d9498afdb400c173934d219e456411297ed2a7a46cac3cc8cd22b2233c25f88d8a2b32364466860b22b14d369a688ccac1b) (q (ReplayFast.packedGroup 1 0x440446c52c791ba4b1c46c88d311be57e4b068667119a182c801949905e2433cbaf88d110a2237424797ed2352456475582251e7a5764ad084c50986) (ReplayFast.packedGroup 0 0x46a88d3258e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800000080000004440000000000000000a0085000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800000080000004440000000000000000a0085000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800000080000004440000000000000000a0085000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 84, 86, 91, 101, 103, 170, 174, 178, 207, 235, 250] 0x4000800000080000004440000000000000000a0085000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)

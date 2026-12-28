import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239471865)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21e434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be3746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1181c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x2023f44087d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f861) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5a034)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x104a07) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xea19422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43282d) (leaf 0x12689c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1181dd)) (.fork (leaf 0x15e27c4888f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437851) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1722a453889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b435863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19626c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1a433847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1101a1) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10f18d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646b859)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10616f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1da3ac728e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1a631461883)) (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x110197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x102139) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45788f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235464859)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x20230440841)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0xf61dc3a873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb355f2bc)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x104151) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c6785f)) (.fork (leaf 0x11018f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69853)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b44682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a23344684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d4598a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10815f) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5d03a)) (.fork (leaf 0x1d22c454889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x13224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5602c)) (.fork (leaf 0x1622a452889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1422744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c69897)) (.fork (leaf 0xf61cc3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3446784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1b432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21c434867) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631c61883)) (.fork (leaf 0xda1a432845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x73066)) (.fork (leaf 0x1622b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10f1c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467891)) (.fork (leaf 0xf61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c460881)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x16a2744a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4561234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x10e195) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xf61dc39863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x85)) (.fork (leaf 0x1161a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13623445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c632c61883)) (.fork (leaf 0xea1a432825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1b3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c861) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15422815) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2b452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10615f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021f43a83d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023846e8d9)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc59897) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x4f01e)) (.fork (leaf 0x1d22a453889) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43582b) (leaf 0x124818))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459833) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c54869)) (.fork (leaf 0x11719b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x420740c815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x14e29451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fa3746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2d459895) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0xea1b434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x6b056)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x133836))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3785f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43a869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b42682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744c821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0x123816))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x102159) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a804)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x87)) (.fork (leaf 0x1622a453889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1161ed)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11518f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219422825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d459895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x20220430841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457891) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10416f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1171a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10915f) (leaf 0x1d239c728e3)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19631461883)) (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6604c)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ae33c63847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3d86f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3344684d)) (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844e899) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e29c4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x5702e)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1422744d88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x19e2444788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb0d5a2b2)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1b434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x79072)) (.fork (leaf 0x1da2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x105147) (leaf 0x1de3ac6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1de3ac678cb)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20238460881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4d62234)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaae1558b0885b300dc01c8b1505a72c3458487e30c5e20243e942cd96121f8c317865e85972c5c4398b0d14ee2c2458782c104ae2c543f182a7054a1f4c52d8633038e042c58f815f172204441d789ad11750b0658b887314ee076c54f8a5c857b2c6c4dc8956856b265415a42ab962a1f8c15541e183c22c3a154c2a9162d0aee4d6899507550ade42788e2856b268c4d68b1906920ea2159cdb1045636ca158c8e517b6238a153cb090fc60a9a09bc13716310abe4398a5c815702ac589861316350a9658687e305490ab62888b1e85570a9c58481f5075618bc4d6865e855321bc41688ba854f2c244ca86390cbd0a96586859f14ee1ca204ec09d0bfe2c6203dc439088201ec231816085472c3c0bd84cb039d09a61648268853705ec2284225962605bc11242998ee21ddc13641db83b62c3a14bc8f711e2059214ac66316110a36203827d8a5e1432136c95f04d909de4c7898b165509d61e183a904e70d4c1aa815a826f04dc49e826d92c60592135c667161109a6160815a84cf2c4c29780a904350996096812f02c1098e5658abf0a290986485890f02bd04de58c8939026e24f212fc329065e058212ecfcd1fb9075e0eb8e1284b7075c708425983ae383a129c1d71c1909460eb8e0a831f063c694424f831e349a123c18f1a4908e60c78d22846f063c690417f82fe346a118c17f1a3108b60bf8d16844f05fc68a421982fe344a0c9c19319f9085e0c98cfa8423064c67c420f832633da106c19319e9082e0058cec8413073464a4207839a324a102c1cd1921080e0e68c8e83fb06bc63941bf837e318a0fdc1bf18c107160e28c5483a307146294195988a07440ca8c3683f3074461941f7960a0a6a057cb05015d027e580809e83eb048c58541d79c0e000470441d599fe1b8c68041cf83ae2c3a0e3c9f713f2057a019cb1705da00cc17a41bd98d631b40d8c5fd162106ae3088b1a832733c40be8cf282ff343c6888b0f02fe2c720c8ccff16ca34020c7cd1d0306347a0c6c63b1629041e66e8cdb195e2d7c65840eb998a041c663400b8016335c6628cc7021a002c0e481cd19ae03ac6428c95194e002c0e681af19ae03ac66c8cbd197e32bc6588ca319260754641410d99322d7464d40eb998e331463d8b5318f9002e0fa80eb039a325c0e48c89038e31e40df8c69021a063c0c88193035606340058fdb1fb22fe2005c00b180d06360c68c14835706c460f4193835630b20c8c1931879063e0c78c4c821b06f462d40eb839a07240d781bf038a32ac6568c99193632546428c8718f631f463a8c6318aa04340ca8191186a30dc6188c2501d6308a086cc45187e310408681ce83eb07340e481af1982330c6578cb103a6329c64a8c8703ab31cc6358b4f18d9074e6588caf19322d6464d41d183a230840b58c2283a3064461241cf8cfe2c2a0e6cc8b030232320e4c1af038e31da0d7c1c9039a06bc0ca8191188e31246208c35186e30c461280e9184507360e28c56839306fc63241c7838e07140de8c58838f06fc63341c5989e000c62841bf98ba05b462f41bd831e06bc625418f8326063c61d41938356064c61541ab836206ac60e41b1836206f47ec8fd717ed06f60058c048363063460941af831e065461c418f8326063c61441938356064c60d41ab835606bc7eb8fd517e906be0058c02835706346084195831e0644613418f8326063c60c4193832606547ea8fd317e506560058c00832706346074191831e305c0c881931fa23f3c5f7419380162ff20c8c18d1815063e0c781911fa63f445f8419180162ffa0c7cc0d031b2c14604400b96022fea004c0091746002a0c5c0091742002a0c4c009173e002a0c3c009173a002a0c2c0091726002a003c00916f2002a002c0051676001a0c1c0051672001a0c0c005166e001a001c005166a001a000c0011666000a0bec0011662000a0b6c001165e000a0b5c001165a000a0b2cb0716062c9a0b0cb0516022c920afcb03160e2c8a0adcb01160a2c820accaaf0015055e556800a82ab219c003413790c6001a095c861000d047642d8006823720940014119903e000a088c81b0005043e386800682171b3c00140f58c46001a079c5e1000503c62e7800681df172c00340ed8b92001a075c583000503a62c0800281cf001c2bf800481cb001c2be800481c7001c2bd800481c3001c2bb8004818f000c2b88000818b000c2b680008187000c2b580008183000c2b48000817f00242b1800a817b155c00440bb8aa6002205cc53d001102de278800881670fbc00440ad87da0022051c2b30009025e157800481230aac002408f85520012046c2a7000902261528004810f09a4000408584ca0022041c26300110206130800880ff0654002407d8322001203dc18f000901e60c4800480ef031c0024075818a0012039c0c1000901c605f800480df02f4002406d81760012032c0b90009016605b800480af0234000405581120012029c0870009010604280048067020c002403181020012017c07f000900b603e8004805701ec002402980f20012013c077000900960168000804700ac00040218052000200fc027000100760028025000d006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d004600080150005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0xbd458b42f385e62c5a177c2ef162d0dce3978b0c86e31ca4586436f83162bc21b6c8bf162d0da64a78b1a82430484585411f823e2c2a1afc50f163d084634e8b0a840b1a7c58541c58d362c2a086c7d316290026004855e809f11a42378b28809b013c0268b170b4a2c32068c21101a233946738cdd19b6041c08680d119ca041c66d8cdd19ce1ab46638ccb196a071464c818d193504365848135198a332c65a81c51932035c64d40d186be08146638cc5021a0814662836906be03440e28cb7193a080c19181bd03f607441a381f9185e2d046184369840a33141af8b09196232d406881c4821b32bc65a810d0389034664c80d1193506d60da8b0c81b3036c06c815a86cf0f244c683aa83c32c3c0b781e503c10d961ff815a824b04945854347868e310a102c205199d0aae1558fa086c30aac7cf435f840a33420dec1bd18dd0c8e1918c7e86bb22f458b435b9b621efc6d943599d9a25947674091962e0bb404882ee869f00140b0434b9bda063c6f543179b7e37046d88db31b4a2ddc6ce42f19cf223e473d427d874e2d5c1d8425785e22c5a105c17b08b1081e58b82f5167e0bc20fecb130446086c22c806d058101ae03585bf1615077e538831283a70a5c18b8164839b077c58741c992c2257459541af921a24440c9c27d163d06462fd85ff1612040459f80fc831f2c540c78257161d063e4048b0a82ff183c34b410588aa2c72075c16b0b15037658d8b1d08b21144047885703ed002e0c8834b031e05fc0df8d0d0326081c0fe800b035e07240e68ced19b633bc64c81d301d6326c64c8cdd19b631ac63680dd0c9a2c22075cc73190e03ac64d8c9919ba336c63d8c7d020a19ac58540eb992a320c6498ca9197a03ac66941fd83fa328c10581071971081e1058107040e32f466a800b19dd0d2e6958d34832335246a3834b1a6e064469c434b837e3424118824f042f34ac69941bf842e0d2c1028cd5037e081c65f434b99d608146678cc5198e33a466e8b6119b508160df8cbb1972074c0e2c195193d06fe0ca81fd19490656102834b069e06fc0e2834703290d3e0de8c7086970c8c6404347868e2c2c61f85bf18810d1e61f806b1881001e6fc80071bf50d1671980051c690d0e72083431c820b1c7214343962e21dc7214305860a2c2c78383dd1e110c1678383051e110cfe7b980371ee90aae1558f9d0a4a3e6a155c2ab163d0cd67de818b1f7d08267e280091f8d081e0fe8ca904120c8c0e48c8483fb081c19a81bd03f90cd61918c82837b31ac5888c6d037a027458443319636389442b8e268437086c589432398f602ac63e431f9ce63a1c7448e791cf639b45c58e64863b05940c08160862f20cc461431580020afc13c826e862729845ef8a5a862318b42c9858a861b24dc58c43098f622c42183c3410672058217fcb17097600ca17dc513163d0b964f189e502bd0b6e3958b0c85b321cc1e18b1685a71a9c0b242cd811a0582165c8851116057a035c06b161d0b06231846502c108d649c8b18807329dc53d828305d900de25c8a79162d00be23281670879009622d8b6908a9008e6d882351b6500863bd87771655007e011801f006e00c401c8021161a2c2458a87e30c5e1f4c183818716390086017801f00422c3c012812316262c543bf8b10857721e40af42ab9f363e741728ac116310aa66b28d78854f26fc4c44127824e2c2a10ac9411631076e1fa82fe835725645dc8956830f2c3c0f08b6903b504a67c381871f11048e5858117849604a2087c1291615042e0b28833128103d65858b51024502ae05581ab161503ce74e8eb2807b3c540c28f1680773e9c1844025807200ec01b8b09006200f4011801f02d6043c0128b15161a2c5c15287e3162e29dc58782c110e6297452d8a9f0216077410a8b130ffe1f4c079865102be0444170402581ea00e401d810f05a62c7c08b8037006200f40118025003e00840b58b15161a2c5c16d82cb161503d60108025006e00ec58b811700722c3453b82d3163e00bc01e801f000605ac1538b15162e2c3453b8b09057621cc45e88f10fc60b8c1548165163203d415586390cc1043e1698b1f0a9a007c012811705a62c7c01c8b0d00762c5c01b802f007a0084001816b14ee0a9c1668b15162e2c3458f8a7716120aec17d82a901ea2c641558871117a0a5c5868b1714ee1f8c08742cd9616048c5a88b1516261dfc58842ab86920e9a154cb0d0fc60b8458b88330bee0b62153cb09162e0aec58682cd05562c2c5a88b1516261f8c153865f074e18cc1a48b1905521e440af42d9821e0592169c039161a00ec169816b05b10a8627582a085a700dc5848021003e008c018802f0072045c18682d316190c36585812316a22c4c3ca8b14831306247d8430983123eba183c80916290c164e48b1a85ff148c28b42fb96121f8c317866085c72c343f1810f961a1cac087872885b32c5c53b8873162a296c3ce81c685a70b8c58a87e30c5e20243e942cd859a2c2208bc039161a00ec16c8117006e00c4011801f162a0b4c16042d9822e00c4011801f05b20b8a166c2b5059a2c5208bcb0b022e00c4011801f161e07840ed8b6916390ba6424895685cf3d5c2338f5885cb3e6c2938f9c85c72c3c0ed84cb16390b8658b88bb17b622e20c4cfab03123eb216dcb09054e0b344d68b91075d)) (q (ReplayFast.packedGroup 6 0x8a658e821d06fa1184160845f04522ca2064c0a7019113264738bd511d1131e02e81d889872c747a382e708e63d3c7af84aa850f38541438e1687a33bdc1e88ef8898338541428e168953118425444bf9b621f246d9439d905a0e720a7c09d0bf60e2a0a4ccdd19b605240a7816087333b1476d4095812a0e6225ecedb1ddd019e033848c89730efc1d444b39e7a12c67a78f5e895f3df426e8f7e895710a41828189085a085c01d824e8953117c59444a189422c72251c3ad170e0ea21b6cd8f1b490d761ae8bd106d9128622f84c506f9042e58c813704da17e4085449f963220dc564823489372c244d1859f161217ec3f483d689332b2c2938b18892f034c06a815a844301d403980fe82b3087c5b3822082af08040ff843482a7055c0ac8a5c82a3054c0a88b28892b1654075419d833a056a249c59701d5103e4fd8b1f081e2c721fec2ef16fa0bca0e9c1d3162d06c60d88b0886cb0ff41b24491848a0934594448d807e03540cc803483b7076c58f448b840207fc0ad417582ea0e6a243c40d0816056a0dac1b316da06d2240c1e503d2058223fca77062511f6202847b8a461462012c02516390f461e889a5163110d616a82d702b50f9e42783e6850b0a1441c8b1682032c240808b4d0711109e7538ec2882f39fc74a4007800e39a220ace551cd10d0e72a8e6e84a309441a143e19b6e372a1e2cdb71ba10dee6c58da08697362c6d34323864635e2106c20d1aad0d1e69e8d56868b08346a843319a7a3542113c1fb06963a020fdc007068a39aa003c33103f6089c0038e1c86630cc472b41fb868e07ec2138de2868f0cfc20b8dcc867f0cd420a8db8866b0cd41e28da2866b0cd41a38d8c866b0c8c19f8d7a864708dc19a8d66846f083411b8d52841b08641068d3e863b03ec1f042f5868223ec48283390639062e3f5818b13422a045638af0853f14dc14f42ab8a9e0dea145c54f0515090e2a782428143153c0504195832a10d20e8c195199607441918ce28433065410c82f5199904a609482aa885f04a42174429885210ba23ccf551ec911de7a98f6488eb3d547b144739ea63d8a237cf311e8511b67988f4088d33bcc12c445d9d963b8222dcec91dc111667658ede88af3b2476f44559d3a3ad2228ce751d15113e73b8e8a889b39dc746444b848e39820ebcdd703ad11266ec81d6888f36bc6e144459b5e3712221cd811b2d002e0058d728873002c6b84435999608620cac435032a328221acc9d196d08267da8208849f3ecc10442319f6a3ee210bcfb31f7103460688d5a83f303446ac400b81a2002c6ae41bf83f23502068c435042e093c11880d1037e342a21ac1f91a8910ce0fc8d4284133edc10441899f520622155cf99055510be7cb82aa86c33e541b0442d9f260d82094cf71025110a67b7812885d73db417543059ed60baa12dcf6904b50966782825884a73c0c129403d9e0200f41828f0e807b00f478e434b9cce0d161988e52848f388c12342399c4208e2116ce1f04590d0e70d82268663001c1a183451c320cc47144345868a38da1a1c3431c89075e6f481d6841f379c10742039bca080a128cde103f5001e2138251000e377c1a58dee800f001c6fe44279b92105e6da84159b3e0f166c483479aee0cfe6b183359a9e08de1068d3a843333840e8420d86460cd411b82191a06337c10643359a5634b2191ccc905eb327465941bd986206f212ecc2f0379082612e8209066a3f0a104c2091f95097612e82f5066a3f0217ac2091f9104a60948f85067e3dea094c1291f1d0bae1758f83067e3de2175c1291f19096e12d8f81067e3dda12dc1291f15096612c83051e25096601e8f2084a7094c1828f1084a700f478f4247848e094c1988e3084a70d1471f42478686393211cc239048e0cc47174247868a38f211cc3431c9508b61168239066238b211cc3451c7508b61a18e48844f089c11683311c5508b61a28e38844f0d0c72341d783ae089c1a58df6844f001c702420f84b6083c1a58df4841f001c701420384b2080c1a58df28407001c70041fb84a607ec1a58df083f7001c6ff41f983f2091c0688d07045907e66958d3083a3074411c8227041e34120e8cd2b1a5d06f61018323037a07ec0e881f9068d0b362d0804d161109be77c83c51ded03ee4e28b1a8067000458b82f500660b3413740f9962e2c2402580fb01f20bac5a5830686230b2c0af85b90621104e2978b1c82bb05f40d0817502b9104653b82ae87f305f41fc816302b9024e0b680cb0152024a204c16b062110062a68a5c851b0a3458f43ff961219845d9826a87ef2c7c28a8b910a2103d607a81268193060406443f18a2a2c7a1f7c50d163d0fb628b8b1e87d7114458e43e98e622c321b5c36b16310f9e000882687bb062c2aa40fd81fa2c221ebc65f16110f3e49f8b188797255c58d43bd92762c62057c0ab015d0ed6000826e874f24f458c439d91862c5a1cdc17d02b906160c283f0873305b404940f781ee2c22080c10116110e2e07c8b08871303ec58440ff81fe2c22176c2ed162d00d60b5803483bb0774587438585d62c5a1c1c45316390dfe22d8b1c86fb116458e437788ae2c720ecc1d9161d06de0db8b0c8117000c04541b383662c320dcc1b9161906ee0dd8b0c843f087c589422184422c4a10ec21d1625088e1118b1286eb) (ReplayFast.packedGroup 6 0x1e1c0af42198432041c2788cc68ae706840d182728ae30f4c1dc83aa87830edc1e04101961204bc080456f8c6e1252183ce79060e39ea2b6ce87063e39e473d85611cb223ec292856b840636ec6e7455b9cf2097473d453780fa0582290cb190bf61482101c55b040509462ad8250841f156c10744498ab611220ebc55b03ad07ee2ad81fa800f156c00342278ab6089a290cb19157e08d228ec6310a6d036e3188995131100d606d8063006907ae28e852103d5040658480450201133e6df831706b6133a2b4c9e503bd159e58b829703a61674051456589ee2c422b1cd5f0efa358225fc4bf1621158673c89051cf50fa66de8d8506f50dce1f48ba906e505a60b48b1087a32c644af83d08abf117c14d4543814e150a2aecb1d09b60a6a2adcddd047e376a068c0d11a9a355222fc45f1639156631a84948aaf1e2458844b9869212e22aac6af0d6a05922a9c84f0b72057a1dac28f07691546222829311c50a6e58e852f053514163c58b1088db18f431f815e83d707ac0f38b28805300a402081d8888f34e41a38b0d1ad235ac0f68d4b0661111642b8b1a87a320d409543c187822ca2143c447088a36c46d98da91b3a2ddc6cd422984522c4a0fec1fd1639096612c8286845b09642364203840608b20fcc1f91ad903460688d6e850f14141e842478a0a3cfa11cc239050e091c73145358472397a27ac2391cb9094e778825289cf2c6c5728535162508fe2738b110fde08fc58444e7961a1fb458840118022139a064c01b0191114e0d084f4874f129401b831284172c74297820a807f018c01f425d91f60c1c482825c86bb0e9c58c40a386ba2c5a046cb1d011a028c22943fd87fa2c5a04fc09d013d0d1e2198346824b2c2c05381248a9f2244447815e8a970ed40ad41ab83562c6a2a3ceef04a5139e24384e689572c342c984aa86df2b1c1b74403880610140ad447d88f611f4201815a8a6314c4588418d8b1a03aa06bc0d7031a2c22093cb0b024a2d14093426f84de11b2066ce511cb100fe0668199007d0c8e11b8323055207b46a54543961604945a3810e8a1b3b5c01ec50d1dd600f209cc1390d5a2c2a0acc1591625150600d801919ba336c0a48139161213c4585453f958a0dba25ecec5097a094a29ece7b1cf20cf429dc2f1162d14e673c8b8b1cf50aee43f82ba8a6f26fc4c88988893312645884533963a11940b9810481fb03f45844531978e0c22163c2c710ee2c5a0a3c4a9028e053416044ed9b4a36ea259cb0d0b3e13b2249cb091962124a1f5c3050a0a12ca159c02305662ca2064c2650191023e1f5808f06f914a648c891d02bd013e0988133009e099218bcdc1062e366c6d245278b2603aa292cdb109ee36ca0b4c1690dc62c3228bcedb1ebe3bbc7a782530a2b141479e4513963a132c1be45118c8e19140af405f80be03d20d8c7dd0bf60f5a04ec09d0361143e0018164843f2c4c1118b51043d077658781dd168a0732271c24b039d047e0fa8065023d0e2e7328e831d0a0bc4728841480e30e2c038838885a71a9416944c3826204cc59444ab961a1b8453883708927041c10c813519890ef631f85b9092509760c1816482572c6409583bc83ab097427141bf83aa35345878b0d1a7207b40df8d551ad111be12e84c288d30974255426f84de11a212dc25d04b500f6137803c886707542194251850e0942116c287045908e6143823888970a1c22541f983aa07e2106c1d5037d06f60de81d5041903460ea80d083f7075414381bd03f5001e0de81d5050e001a19ac1d5037a0cd2113c1bd03aa0a1c1138e94868b06f40ea8344867f06f40ea833f1b950c8e0ea81bd064508de0ea81bd046d08660ea81bd0431041e0ea81bd020d110e005844288530974214412984ba04a2217c25d085d0bae12e82ea860b097418243d187a211ba236c3d108d9094e137825284b309bc77a82588a1b0f44796450587a23cba280c6330c6a057a0bcc179073513fe0bd822289f70c5c6c28d8e89ef1f343e48164865b0cb40c28b2881fb03fc59e80fc874f0ef45e883a689eb132c0bb81ce85eb39e417a8e7a813b027458844f3857e0b140ad44f199ba1ab466d44ef961a164c276c7e906e113860de81d506463532196c32b065a2ca226ec9b9131113562d5858f01d5130612e8f5109c211e4217830508730624216803b09b90556437887502bd002e0ea84390982352c2578155001513060fc800a895f07b469b43d19e46103c79241d599fe34041e881d516210f460b48b0c84bb2c742578b0e837b0f440de82cd04b90f4658683d1037a135458485a304b90f4658b825d00a206f2143c4c1050e2c62137cef91dee13ac13783d1162d13ae1e68b0889bb3eec1044155837e034208ec11d02aa0f2a10ac4dd0996297209accdd026a336a01fc03f006904ae5d9821480b7055409583bc803f007c02d803489d3132c24e44e785260ed21e6c4e7135a0f3458b44e793522c62272c043006902962978518812b029404a44e39ea211e425584e19ebe3d841738f451e950d061a0838489af3d2c7ad41d19abe07cc6b041959a9a0cc2083c195020e0742215c42b06f9135612e804d037913466af87751ac107b66af81ed1ac1041658e810517020df2144cb0d0db61dd41b9428596320a145808288899f361c6c744cd94ee296a22fc4dd161d))) (q (q (ReplayFast.packedGroup 6 0x2f41db8603056632bc6dd85c30432179c29c8e5906f639b42c585e28c372c4c12582668bc710542e045c388f23d1a2ddcb13017a0acc2c584150b8211e47a344958bfe222c4428574876f2c5c1db83af015a12c20a1cb150efe2c420a0ccdd19b615040a181410c1d11e61738f330bfa11e422c85c288f30b9c7c884290312082421683051ebe3d3c28a85471db63adc7624247848e3d3c1738f5f08f2178a0c6c63501820632224c8750c5a125211cc4490471075e0eb823888971124225423183ae112a0c4c1890461085e0c4821688ab16ec22a45fd8b763ac22dfc5bb1d5d07e60fc85be81a303442df420f9baa083a2decd6b0b790e6e1cd8b088147028c58b44a790e617f21ffc77f16290f9e1ff8b0887af242c1f3401187ae2c22007c00f0021032600c80c884830fcc0cd84a709d108fe11f8240880b1dfc58a4233880a08ca11ec5450479127e24f8b188b431684584456f90fe15ba1dec8750779114e2298b0e83ef11140fb4615808a04bc0f4805d0115094630a82508af70d242bd44dd8b6a17520d9c98d09b9017e585812f00bd03e6136835c800b337466d8005029101c658685a9162e0ce425b807101f212040b381b28c33100c01ac2c5006917a60ff820109e50d0628a8eb70bd1012602483408b0b06640cb815a867f0cfc128448385720f0c2c28b910b0d00d60cc80348273120c7ab4121961604e4090440386aa100a30bc21b00da088a201c273080608ca1e2cdbb078917d61a485f4836306c458444478432111c2de8d39161a15fc6dd8323056633740a18cda8bb326f42ec42a985520d2a30acd85067d184e4b2835c83a7264431881d283772c3420d8423037306ec59e81b8837f06fc2de45c19d0a1702234c51508d118461fa85ca826704cc307c3f50b0201ea306c3c305ed182e5878d4d03da07ea2fac3bb075d139627984e4829f0f0c02588ad1166053c11a45e1866e0cec0b044b599ba336c2fa8148888311045b1843a87bb12642918234847b12d428f83c7047a0f722c9c1970b25176e02584b7078613cc17b459b99b605042f04005800a1552117cdb11b6608bc2cd4233832e176a0f3cdb11b661494119822f069d06de0f381b6887b091c7a74437887a2e5c21b45919cf239ec2b085908be73d3c12985148a7334e45868b0f1a9a07b42f9438b8b8214e41c546099cda17da2f4c5e90981052e0a581468c0b374c1074603962e012c2e646019ad216f217cc2f905d917fe52e8be914b117f616385cc8bef3a0c2e045f58306155217cc2f90709080e6dd82028be70cc415440a39346028a101ce6d1b9e080c72c448389063d622f8cf39007a3b5c7608eab0bdf17041838e828bdb117476d826f0a8e121220bce8708ae16ec1378eaf08e63b1420b43e1855236421b0c2a906f500ee1b0803a869b0f8412884150ab60d322f5ce830b823aaa20bc517082d179628a8f910bc917a679c8ec10a19179e6e782028bcb3d3c7af85e3860a10ba2f0c143165112c658b837516860bca242c4730a2a12c420b4483890612140b040a3852e028a2efc643137e17620dbc23b036d1776236815f0b7203aa2edc1ff0b2517664c6887d1311175e5638ac3165517563c3815e8ba71b642bc45d1882a0d322e7c96306b9173658b83c305d9172e3c48b1e8b2f36c42cb8db28b9303ec1e545998f122c521ffc5990d4e0ffa188c15f02d60c420f8cd5f03e235822e3c45704dd171613683ca87cf20c41f3449f8bf6127a2e1c26f08e5166e2cb8160844f2424113439b8736168458b41d38a9e26f44c4418d8b5e06340af40a38146166c0e9451d910e14721cdc3ff00a20a562d0839b0529001e003834c8b4b23a45d688ec892b16e424a459191f60592216c42d007514ae58f851b0a560fc22c0c51b0a3e2ca2237c5a5048e11ba191c5910b020c8a0eac5a503a913062d284c089c316442c084e088d3169423744178b4a11a21a6c34d082d11561a6845481e70d3407941bd8b0206f2003c5810b22001a19ac5810b220cd21a2c58106890cfe2c08591067d08de2c08236820f160408342a98b220aa2221c5910885002e2c8800b1b0236620c4c5a5031100ee2d2803a8b830d3474c45bf8b2235fa2dec5911af916ee1a68e9a87af268c2d183d6893f268c24f4227910e089a2dbc6750cf2238a2dac9c30b72238a1f6cb1f07da2dd41af42d38c5e0b4c33443b187522d6c1d84121814e04821cdc3cd05d9010e0b1839a806b010c01a443989ee05a41844227932218e426e41fb8b220d342c081fb082e169c113442f8b4a10bc21c45b194e2296a1e2c3c5040516b653789e114b516ae03f81608b532c5c25b83848b4f14e473245a5963a3e8c2738fa4869b3a3c1a68e8f16362444748434d96320d3474843179b560c5a2d0c295174e09aa2cbc7bf04662c4a2c9c16302e916462828d7489f72c4c6ce8da909f5163e58f852306920d7a2bbcb1f0aee0fba2c2c3c30b09067e28a8f4e833b067c0ce458b87c20942166c2830b15014616680511619162e29184408b1336c41178db28b0f0f6406783aa8b0b0f6406783ae8b0716045858cc7026a08da249c2cb099108662c082190925160664c80d7193515fe6c88da507d114162828b148afb13d4738430d9632268c2fd830c8af70efc06783ac8af321ec440815e8aef2e5c17d45758f0a) (ReplayFast.packedGroup 6 0x14bc20d83f0801f2c443bf854d0ae61e2420e8b13001e2c722aac1c90aa9053e760814f06090ca60798456864f0a441948326851312040f1424f892e0ea20d0c28903b100864b08020801f003c12781a089df13bc0af413f8f122c7a090cb0b024204fa170c9a30b3e0b822aac0ab0795144e58e817b0a2507be0f78160812f025c2aa402192ba09b42ce80208aab02241c1428b8f122c7a142c28b0509107620e8b1f0f122c4220ec2cf07f6107213bc7f7100e09da20ec54d0839135e58e8f4705ce135a059c10b04da02ca20ec4d30aaa15cc24e841d1622082c3bf8b128aab2c442aa85050f12064c58e455596221dfc58941a1834606822a8c7730391152e589824b0a7106560ca8543895e1802010c02105b50a2e145829c829b05340454539962614bc0bd821a89ff2c4c29784fe89db13b42f34195868e06542de417f8ffa05fa290c44506d113f6585812d0a85137658e817108ca04120d0c1a102b50496585812d024913166dd820e8147028c658433789ea0cda1ebcb090c6a0f5a09fc13f02c10e2602583c3071113065848cb10b050c365f0830c89773a1c22a41319d8204c2258c58b06b62c42253c2f11ca1125673282f10ba1124e11d838887730f0c1d843ad87720f541d640a3962e21cc051448f9cda17aa104c9a30a4106260c4820888f3190c2ec446f8b363372224c04b0c19111e2fc85ce854f190c15342539dae094a146c5351ce1024e1008092849f08041464217842e093a098cedb1dae151c09843e999ba155466d43d79612268c2ca81b086bf2e641af43bb8f0a2c421dbc48d04e906964f183d6830f06940c3439b820e0cc21cac44505790cde73883239d0e16fa18fc34907760ec2185c27303250bb63c28b10829f3b5c2f98f5e828317dc2e08561082a14942c5413384a60962098c03d08dd01c62478070817b393c0994071962a2c443c48070816f3b1c76d407180e205041788e65016e393c6e38d39041a03440058b1d0262053c5898d851b260a1c11884510a5e367458883f5162a2c6c1ac8f67161a0c7c2918ea101e62c3c0f680bd0bbe3b8c7a3830b1722268c2fd844905d90c2e6588219068e180427d8d8f0c0a369427a8e711d0e11e42fb8e6d1cb2179c1f48538817b053c5898131161a2c5403880b71c9e050458e831f09fa2c3c11984c503da2da41788e651b8e34e410680d1001636146c98287046211442918ea101e6146c439845f1f2236745c8854505ce0fd47998b1b06b23d9c05e8b0b198e092c30d81071d6e0d1c22b860109f6363c3028da509ea39c474385bf1d8a3b6c116830b1f223ccc1138ee30a8e145423a84290312082421683051ebe3d3c7a3430b961232c406784c3088e179c72c8e6d0bee3aac7608ed704a614542608f39007a3b8c1cb83a3137207d401f830b00d615440ad431f963a0fd40a78b130a5e2e4428282ac861700fc2a54163888a00920a7cb150efe2c420a0cb1d09b62c3a099c34305e217da098c07108be21cc2ff40b780e22c5458d8b1d161a02dc038845f14de21cc52e40b79622117c05b83f51622117c4d185570bf621cc52e88ad02662c4c29783dd0a0a0fda05bc87314ba228c0a084c9016e1dfc58840b7962602dc3c385a50f0a154a05bcb910a8a02f45858b09019e14bc45688b307862c4425b83f50a0a1e2415684990a460f740a7809d047603f40498147026210dc05b81630bb50bfe589803502b60be6100861a85db14142ba82ad105a0f720a0c4db161d04ce3bf8b10826304b4098812f026502ce5da83ce80e32c445868b1702822c240258b1508be2c7458d80bd0a8a2e441e182ed00e22c3458e8b1502822c245888b1707862e4402580bd019e02cc0a08b09161a2c5c025845f0bfe12dc25340b387ea12dc2d4802f016e02cc1c480ff047614143c4877f162614bc1568581066e0cec0b0807300b205645874071961612dc2d48603016e0e843bf8b130a5e17a45868b171612012c25b84a70b520fd43c482ad161e0be442785a500e20cf417f42f98f0a2c3458b8b09009612dc25385a90aea13742dc844509920094038833d05f10bfe11d858085f308ec25442ed962e0f0c02584b705f102ce0968053016604c4307414392c60f2a0a0cb15163a2c6c0a18b11161a0e841c384b1074a3b8c1ca85450bf61f746e380d7162e0d6422f8f67021a1e243c287870efe0c2c16585ff14ba296425d82ff081e00bc30182ed073632bc02883b71a7208641a38e51041a03440058d851b260a1c1188e651b3a2c4c0c780b7162e117c05e8b0d028219ec6638237064616f42bf837b09f6083c2f384f51cb239c418f8e6d089a11542dd833d066e124c0b0806b02410ede58585dd109e16da0a1cb151636089c7718e511b8e34e410680d100162c3458e8143162236146c9828704621f74589852f1b3a2c5c1ac845f1ece125479983f5096e00bc5878d4d16d2136c0f682331aaa399430084fb1b1e18146d284f51ce211342b684550aae3e441db85e909e60fdc2918ea10b7e1164137861b161633143178107021a14e40c7857f0436088c2f3806d1d6e39647628e6d1db6151c28a85f109810ede5868b17096e155c7288dc71a7208340688d851b2635346aa8b0f03da180427d860509ea002c143823109b63994738844d08aa36746c78da5098a3b8c5898b910a8a)) (q (ReplayFast.packedGroup 6 0x75c3028d85085d02ce2ce88b5115e02ca06dc45f04150306060862f198e041c21980d11b8e06541ef8d9503ae187c30240c18ac62c7c1fc8e510182371c20280c703f23532063c3df09d5030606381bf0fba06540838cc501b6030408687850d220f0c0678357023215bc2948b1a82330ef40aa857502361334161854d0751036e0ca8107198a1e1c20287dd021a1e1406785050b3e1f7434886950cf6036c24183bd02aa15d453b8119058615342e782b5083a2c6208cc47f0822046408a88eb054a0b8c478889f0f5a0b4a063ccc7020e0652060c0c1018e0dfa20ec5fb083911a60df8d4d03f21dfc23440c99a9a07e40df83df1b8e075c302840508d101be03780c88ac71e2458a4325850e0c92275c1d708d21812267c60503ad0c9619281d688d3365427d43f988d20fe2204c88b081112f60838432896327840ef44098b7210221fccdc707f208c2234c1f91a990d3e2cb85c30ac60d3a1fcc00b050e36146c943df80163654143417d9616331c09a81bc812f2c740be8177032e103416586230a7d0236046809707090cd60bb83f8833b0cd40ce43c987922c5a1b9cf3308b209bc25e846885d30ba458d41cd828a2c3c589824d02f6073403282c0830f2c3c04d84cf0496040402e818684ab0dcc586400984aa0f7c004419d896213aa021c19d0085048e02e81228abf157c58744c7961e07cc26344e3961e136c0bd84e3049601a42bf44c7961e092c2634471809a012c1b8433f8b160cfc25f847081e303c4471438b871617da029c02d00a603d220ac5f70b82169c20a44e3961e01a426d84e285272c74149855c8bd715d458a449d8586153424e458d8b1a17aa312c0e70ac9188e22f84cb0bfd045658e8b1308be2c3c125854b02f604540e7c57f039d15b628a856c8b0f0f0c15c85868387070c6a68d5f0b290c962178604856301ac19282b08c4302ac15e444f8916064a226c44d089e169c738461f9b0a10ba198c219066118762a28549165118261a481da89c72c3c0bd84e2882f13d42288e7101e6105a2cacd550c0115466e386048297006c00e80170a46052a15bc9c3056e175226fcda91b7d134e53b84d2840b3994178860883c717ec33441c59616071410280ab096505c603081e903c501b6589817b0b2a13fc29c806d02e103c607888ec86170c2c58f400989be0022238c58900090d3e2c4834f0a490bce25284e884d700c4179418d84d60632235c78516210a6614c855083fb2c4c0bd81fc848f2c6c75b83591d823b6c76b8547007a0964123404f809e11ac23884c2867323e419c8b1682c723ac0b1417382e60df2307ce6d028317dc0a08e7a8c1b2c446d284051b3909a62cb82688adb3d3c23a856c89cf15d458a447b87ea12a421f4365869211ea170c2e1162d09a61ad85251626000c2c48160843b1dfc58a406580ca01d410e41cd961e13640bd8028817714143c481928103020405c80bb165105c60e6817102c100fe16b803e83c312b413484e68087056c1b28042824333740908cda80c72c3c0cc824b00c607822f9cb1f0a460fd415645f1963a14bc1fa85328bd716bc07545e380320bd21afc06502b105062fb814111f639e2142c087050a07da0d2c88503490bee58f835f05f5052e1fa81610582052a2d0c1c70999026e584826501360582135c26b0b4201460288b1683cb2c340b381e50371139e0cd84e887d3139c58e40e381ca038c09a83e9161510762cf87e30cd107e60fc8d5f01a2083469c8d3716e235821bccb19163625941bc402180422c3214ac41d163d04863568120816702cc58c41d39212074a0c6c29516110316062818c8bbf1e2458a41b3921206ca1c4c389161105fe0bf8b0a888f111c58c420984122c622ecc7891629160e3bf8b1482f310340ff817886a3160c58a409386a2024a033c2d100cd173e2a682c3063d170e00b801303a1006600e801903a116ee3c48b148b6f2c741fa820a8a6f39444518e4e8967063c3fe821a88d33ccc23443e38582082a0dac1b5161902f605e8b1686ff15d458a43778aea2c520e6c1cd0b2a14da14fcb1d06fe2dac1bb4281961a29dc2cf82e280ef2c3453b84b280e701cc02c821c80df01dc037821c82970a042204147853e0f8a0a2c1470296051416044b38dae12ca1b5c06b11d5026658c83bf01320daa124c1e904911566440855884f709ec21d4479921211e22cdc57516290a461488b1c8b2b073401581ce8b072f24086457f96da0762049c09901250ed658e848705230a442ae4369821e07d458d80ab01f62b7448d836885772c7415d816084e309c41da44cf9612079424082650137026c07e42ad855a2c7a0cac433161e35346aa8194885f363c27d8dab099d0bae16585dc83833b042a38ed70a2a00f47a78f391ebe135c175842e823f357c0e881c1023d06de0db8b0c8adb3d7c2abc305085d14fe58781cd011e12021aec09d01320d72275cd9d067d06e60dc8b0c892b2c2c663813506890f26727849483df0f2427541d19abe358458781d103dd01e603f8079043909260f982da82772c2c16084a900ba092409d81f4848f3d1c1238b1c859f263c29f400f859e003a156c52f0559003e0078b1f0b322c4215dc2c105220dfa0d9c8710365036e15d80da89a7167c16d400f801e14141fd84d30a9a1274588877f0f122c4c20ecb1d0416) (q (ReplayFast.packedGroup 6 0x36146c78da50322026672c82dc803336745898e510afa006404c84d104b639621aec35d0c1e13441b0435d9ca22c5c736860f0bee178c1b0433d8b72175213ac12904e90cee1e681b083c70f840f14327998e1a4466241c7891a056a09ecec5038d04ee58582c1027a04ea183c17b09b6073a16fc0010ba90b761a38098859b36141b68190859336746d28b13098a083c1a782c79b0a0d820c8c25b069e15aa077ca8b14d62972076c0ef01da0642157c473064607a2155c7fd0c2d048e58580a7025a043a00bc017002a2c2c13280cf024501062078489006e0c4a015c02b008203d214ec4b7006e0abc58b422b81022c7210ccb09195e13c40de413396363adc1ac8ec11db63b5c09942038ba216242cb811683d33b1428b855683c7369412d41cb9d8a11640e3cedb04de151c2b641c38b12045a0dccec5036f3ab4123407580ea0d7a0dac1e900c2022a0c8c7dd03c5057629183ec801b0034245815c830b396c1a140c58592068c062416d89b601a41ec832682c70b0c1dc414d895a127208bc3070a75040e25d805f06fd032e58b816104be02fe1e1845481330c8c1fc805f8b4e39b2018cb0b07b2017a013c031004e0762042cb0b015201a413280cb022d020622f8b0f049605ec02e81ce80a3168c028405b843216f46a6833080af0b1c2f482b9058613cc1628273057e125c04a8b1d0a5e2c540948b0f02f615242a283911b8e0e8c771849f06d62c6c2078d8516223d9c1e18099094202fc3ed821d0bbe367430d8f9107ee17cc66284990a36015c25e80d11d4212643c28b1d1386103c060852f1cca14f422880f300b612643c282c1083605142108047067606141c28965077a15d4130811106ba04ac07f405b804a082c222845f042a23b407885b51a9a14dc1308d55089a10bc6c786051b4a15f4191845d0bee39b472c856b1b6614943d3805a80af1604248821b09fe015c04080850456040c0c88309008e0b7c16e81690dc206e205fc2c70bd20ae416184f3058a09cc15f8497012a2c742978b1502522c3c0bd85490a8a0e441d18ee3093e0dac58d840f162203040b68f671cca0f0c586804b02c62db40da80bf0a7a11440a684630582051419d808b030a072c3c485f301ba0de4155829c829b14f46c28d39041a034458684b700962c74207817b1b8e14bc73280250416111422f81c30396188c10a85b50b4a10bc6c782cd038e14dc19e86050c1a3a847c8857d074e03cc191814d08ba16240db41b582c6361469c820d01a20dac2078b1d0a5e2c3c0bd84a1058e17a415c82c309e60b1413982bf092e025458a81290a9215146e383a31dc6127c58d8b11018205b47b38e650566080c58684b7009615142a484a9047606d43c4842307ed080e012820b088a117c0e18623042a16942178d8f0a6e181430683350afa15ac58684b70096103c7328025059a111475085b50b4a03cc0e385371f220fdc72c85811cda08ec1fc81b508ba059c2f741b9858210da0dbc2030bed058e58684b700960dac2078b1d0a5e2c3c0bd84a116360b1c2f482b909e60b141398b15025215242a2849f02da06dc2678b0d096e2c3c0f284f30bd20afc24b82c504e602542f08b0d096e2c3c0f2804b058e17a415c84f3058a09cc15f8497012a2c742978b1502f6127c1b58b1b1386103c58883c3074e12040a681b900d61e241fb81bb0862082c0b1838511460852267c4a90b02009410582ad088a117c2da81c6874f2c74047846304fe117c10a8025070a111445185a4829b12040a6816086d72c6c58a8b0f09e617a424f89c3162a0b0c09482b9074e133c58e852f161e05ec25082c70bd213cc1628273057e125c2a48545162202541e18a590626117c2af808f041611141608461028a011c3c483f708421384240836b005a0cec26b436b8b52022c451836a89c32c3453b838500aa00b419d849103b1135e24881ce899f0fd458e445d9d422c647558ec708ba091a24fcb11163a2c2c054877f0a95073e0e78b0e84b7361412d8b1088ff35341cd425b8ad60bcc1ad8d9d06c104a658e852f0bd20b14139857716221e2458a403b963a0b9c0fc8f47020e0e6c2178d8f0c0a0cd42be80f30646116413784731d8a3b6c2a385151e9e3d7c1828129042e00ec12d84d71e7200f476b8ec11d5617dc7368e591b4a15ac179834f06c1026658c82830a46026222ac04707f9113e5858cc509e20d12226c601095e041a21fc361095e0a920a1cb1b0c0e050a21dc2d309f510ce1988360883b10fc5be843a85b30b1c16c8887076100667288b1706460fe417a8e6d0032162472c83e109d9041e08385bd1a9a0e6a186cb19106e2b24186849e864b110c1924405856a0b4c14384fb099d07f60fe8b1c837b12f40de43f99d1216fa1efce890bf90dfe744845486f73a1c2fe434b8a6a11321a3c5351ce50cd627a844c841f36f410742f39b7a179a0fcc1f91b250b8e0fc8d94801707e400540d181a2364a169c0d11b290ad6068800a856313841a542a589c20dea142c4e11b21086610c834683af08642194107820e0d1a036c06d161d05ce2278b1e80f32c4c58e807902e503161f982f28187030c0624195832e0cd20aac45f0561046e044828481c303843124119963e100c22740c79b8e086421980d1032a1dfc06340c1818232c410c843301a206541ef8d951b8e) (ReplayFast.packedGroup 6 0xd12098ceb705ba3aac76281330261038e6a68cb116120cc430583610a82038c1a6414199622c242fb81411cf239ec1b0833911f612d41a241b38a8e3e4424241b18fbe29b41674129878609cc094414d812a120209dccb106622c241b0833e826f102c206812880cb132c203806481db05b46d240d98a2206ca032c19b029900f61fa8573067500ee3bf8505163a0fd401e803b162614bc58d863506ca2c642fd89a304c606bc11a882d0ae90146035845f039d00f601d8b1b162e014458c803d034a0eec280403d8a0a3ccc58e82e707ea2c4c0bd803b0c5e2c6c58b805116320d642fd8ea10fba035c31c8b0b00d614bc12580651ca23adc66384bd1dc63d1c2a58263035e02ac3c48f910aee0fdc30c82a30a3e34dc193810701b2399401e833b1ece371c07440d9961605ec1ec8009020a04ec07a4051963a2c4c01d86390c5e2c2c0bd852f04960d2418f82c50bd2099c23e403b80762c4c2828b1d00a2268c07689a30bf61e2429783f50aee0fdc58d835707ba04dc416816b0ae901463c48b13163a14bc58c834903b500ee58e83f50552093c2fd87850f121f745898505163a05ec297826307de2c6c1aa835306ae00ec0d283d10aea0cf40b585af09562c2c1398585043e10e40bc403b849e2c4c3c4850516360d6458e852f07de0d5c1a983551d6e0fdc1638ee305523a847288b171f221e1c3c2817b1e8e01ac79982e7094214ac28f80511cca00ec0f6823303c20bfc20185851ece2c2c66284e501aa2eb42a98143097a08646e38601060603a201dcb1d16261f742828789049e0144732852f1b0a110c58d835907de3adc13182c71dc60aa475087850f0e17ec7288b1702f62c3469b820d01a20a1c06c8b130a5e36142218d37041a03441438b0d07ee147c295817b09423ccc58d835907de0d5c75b82631dc617ec7288b171b3a01ac2b98f671b8e08c401e85b3175a154c0a18d4d04ae3314181803a81b30cec7b381b10b662eb42a98d4d04ae3314083839b0876363c164844b066a03cc6e380d883632c5c19d8b130a5e1e2417383ef06ae098c0bd8b0b0a960a8c05583271a6e331c083820d1e661e2458d83591d6e3b8c7508e511f223d1c7b381b08677132c252849c864f2c6c73d8561118e232c2e243038a7a156c248861684af0d5c58d868b0546171201ecb130a5e0fbc1a98dc70ae63d9c69b8b0d1d6e2c2c663824b0079014629783f7162e05ec26d82b9020a157414a84210606095c1ba820700a20cea163c22716350aa63c48b13163a14bc1a481da8513185c144424f8f122c4c58e852f16320d240ed41298252093a09bc9a30a5e17ec1fa858f0aee100c0d78263050204da151cb130c32087c586826b8f921b6c18441f3880615da0f1c2a904b5075620a8eaa8363371c07441a39b3a078a0b6c285095e0f8205fcb1705720cbc05f415380ce100a095c4bd087601f40f68b0d1a6e0a1416440e988761014302841680ab0154135407d87c20b1a015c06b031e14143bf8789162600ac58e84530546068c58f84070a9a0c2a019cda5024100ae58d877f064e353425e8d55089a371c202843b0c0a1e2458f8d9d16261e1c3c28505031e1f740358b1d0a5e05ec1bc8b191d420d640198f3300560fd42bc8d851b1e369411382f11dc601f40f68307039e399422f8451082203cc69c839b04b60a34191845904de0b9c79983590f123d9c7c88eb71d8a3b6c2a3851508ea155c7af8f4f1e8d01f6589817b161a167c53b821505b607640f981fc806701ac0c787850f0e1dfc5898b1d02f60752015c06b031e14143c487850f0e1dfc5898b1d163e14bc0bd8379163217ec1fa83f709320b2c0158307039e117c52c807d162e12dc3c48b1f0efe2c4c11983f50a5e063c282817b0c2e1f4430d803505fe13cc201800104f215d4301802f01d206c41e6803280fb2c2c40387f70b720cf42a985a504c204440a9836d046a269c0e4402b8a0a1e243bf8b13163a0de458c82271dc636147998ea1064e353425e8d55089a371c202843b0c0a394419a80f306b23d9c7c88d9d161a34dc1cd811f1cb20b7422c826f068235341938d3707361e143c3806b031e2c743bf8b1302f614143c48b1f0a5e0fd41fb82cb161a03bc1bc8b19044e3b8c24c8ea1097a35542268dc7080a10ec3028e51066a03cc1ac8f6711c2136c52c8a5d03b200dc53a802b100e1fdc2dc833d03920984095402b962e2c4c58f852f02f6185c27f807d04be0ae426d8e51161605b41ec8eb702c200ac01380d9070e0bba1a0ce6506ba3aac7638edb0a8e0d02095c11102550de658f83490be5075616581d50c46073a091cb0b019e048a1b6cb190bf60f3c095899d0bad0dae43985ac86bf0aa412d828c869f29bc1728a5a859b137415d406596162c4c0538065021d0b1e6ce8da5058e083a0eacb0d14e21b840ef856913c613ba090c56b069e096a08fcd9d059a2c4a06ccf911b3a0d7c589403d9dc63ccc6a6800b097a355422682e3050e394421d844b0c0a0cd4079845704de0e6c7c88d9d16262c5c0bd8d851b1e36940c88e5905ba3b1476d85470a2a075479c803d1dae3b04755835d1cca169c2c382b907b2136c0b685f7195e07641a1812103fe036408f802b06c20daa090cb1302f614bc6ce84ff0c2e01f40e8812104a10dae117858a86bb39441ae435f86e6))))) (q (q (q (ReplayFast.packedGroup 6 0x854771834f1f22103c6a685b9077a023c16382891a7203240df846911e201f40d18451096a15f472c82511d6e12ec10283c9017a115c0dc400580da00a43c48b1b1b0a0b140d28087000a063c1a8863f0ae900167718b1b001a08640368b91058a0d6406081a5064e021c3c3806f1ca2088c6e38cb103ae07b46a68d550c020b4c3bf84fb0c0a0cd4732857d009e33146ce8d8f1b4a001472c81031cda050402f845900960f0c00a4029801a0b1458d81a5010e1e1c2ff8a8b15322c743118219064e01bc111804b07861dfc027817b0a5e24240d883a30c860d440c787f7039e07240148507008214e404682ef015600b40bf8395070500a6162800d03622c6c04385ff15162a6410c83270c860d443fb81c9163a05ec484852f0abe111415e80ab0a0a12ca00acf91163608640d2878700de39446ce89c3163a07b47b38eb71d8a091c18f8ead005234e400a406d9636003410c82c5034a0c9c043878700de088c3bf8b1d02f614bc03680d706a2063c04b849700ae099a036c78916360b141ac80c1001a08640d28327010e1e1c0378e510446371c65881d703da35346aa860105a61dfc27d8605066a013c58e862302f614bc7b381310c860d440c7809707ea2c740bd852f011e01cc0cc850500d901ce282830a80df270c537887314b60d3c20789e50b720bac45282c6809f0034043821904461dfc06c8b1d058a2c6c00681a50432088c19380870efe092c067817b0a5e0f0c025806f009e11e443985ff022a01cc2848078809f044c027888b0ae9044e111800d0432044c03940d9962e21cc2ff85050229021e6c28b1b058a0d640438b1705e239946588223064e031c2288e4f1b8e075c0f6817d0c020b4c6a6849507c20c5c302857d09761dfc0d18e59040a017c22c8d9d0396003458b887314de2c2c58d82190446371c58e817b0a5e0b140d28f670c4617fc1b58a5b01023e4420789e5011e03641178ee31d6e162c76283c9036d021e58d82c5034a021c4458574810f003410c8223064e1dfc58e852f02f62c2c067824b0786012c037827302ae013e2a48b910a8a2c74297817b019e092c1e1804b00de00d40d484870c4601e414d820b0a7e0e8c02785850712021c0d341579636003410c8b9104462c2c16281a514de21cc18989e501b201e601a8b1d0352121c1e1824b019e05ec29786230bfe073c047853f010205840cb807900ae055a139c32704322c74297817b1616033c12583c30446012c3bf806f0226003410c8223161601ca089c2c516360694445857480e700d458e81a9090e0f0c12580cf02f614bc31185ff039e023c29f808102c2065c03c805704e6044c1d9406f80e6088403741a7834e180a193c77f1625053641b8a6f15922c740a685b682632c4c7c88b1d03ba3a840798b131b8e32c40eb81ed1aaa180416984fb0c0a33146ce8ee31d6e115c6c28cb103ae35543008e651b1e36940028e591cda050409840058ad6001412d41dd89720afc0ee429790e60a5c16341298816103409442f981e6116216cc115038b19640e242c584320b1458e8b19069214143c485f2858b1dfc589429386360c3c1d741eb963a102c149417784320d241df81370446033c049857b075a0ec416c83db09e617a405281eb0c4605da0eec349077e0b1409b81728267393c7328d550c020b4c099861f047209a42be83351d8a12ec2f64177832e05dc0ee4223801a2c34111840f03bd088e586800d0962086458e82230a5e15a4282878707ee0b2c00d42238efe2c4a006c00d0a9a08620abc113075d0126033804881cf3a8407140438806010a006c21907f6088c58e84cb0b6e00340738573083e13a2073c0bb1639003658e84cb0a5e05ec0ab82d705aa0be413980e700190be658e84cb0b6e14bc2128518853f0fa4290829e84471dfc589417f961626f4028817f0c2e16ac11142898662125469c81ad877a0dda09dc0691626092c58e813b03532c4c0bd82f882770ed45898b1d009205ec29784db032e07fc1444049963a121c149815a80532c4c0bd85ff00a214bc22f85b10a0a04ec20782ad0c2e13fc0d481ad0416023c163807f02c200a4024836301ed0c7e58c8ea11d56091a0bfcb0b0c8605fa04bcb1303fe185c04b41f383e62c7a181c061060e063c1a842dd834a166c44585fe859f1e1c3c281d2858f132447584450abd00262a4852d001106ee58e8b0b09c5057658f834902b904e6799844b066a15f407985c70271066e262835b059104e6799811702720aba0a6c4671425010e1f98b0d033605ec24580a5008605340dd400b80160a1c6c281f883d3181423981e904d3393c58b8e6505e20cda0e5cb0b026a331c24a843e82db26841b7403383ae35540f0834502da00ca02fc37b00be0f7a09dcb1d03be188c207808f00d9038e1a582a301e6072a00dcb1d07ea188c212820a8027004c00d822f0ad500566a68e650276174400d8e650ba2038c00a826885530afc13340e186960384151ce65051a093a0dac25f036a0582133c04b096e09e42e6404980922c5a073c4190855039672d8e6d071503860798372800f129c003401d9b6603846d8401b803a006c08b401581ca039c2c840138026005408b4257898e0b02127c323094e026210cc789163d07862a1805a817b393c05e834307bd04ce169861f0aa100162c484bf000a) (ReplayFast.packedGroup 6 0x92c0118233009612dc01a861900ee015c048801b040202a404a801702c205bc0b3877f044a086c03f84f90a061072011c03f163a14bc1fa817b09420b9c7a38cc7097a0ad469b810705a60a1c5858029162e120c0608e51163601bc1ac8d85085e363c03e854d0a8a2e442a48f671b8e1dfc6ce8da51d6e008c58e87890a0a17ca011cea100461e247c840238c0a399458580cf1dc6001479980e30ad6008c2c485970566130c03c813880fb331c69b81071b0a363c25e82d3085e00fc58e8005161600a458b8483018239440678b1b00de0d64771808700ea3adc7b38ea10efe36746d287891f22371c009407987aa017407a40138c0a2c741738f471cca3ccc074801301c101d629783f5097217a41b2403f8efe2c4a014cb0b00ea092c0678b1d07ea14bc014803109fa01ca014c789000a01d458e8029007e152475b854d1ece2e446e382f11cca0b9c7a38cc7097a2c2c58d806f06b23b8c7998f911b0a034403c85490a9a08f44398b1d02f614bc1fa8b0b0496033c53b8401009e085404080a7024a0f543bf822880f334e4083842f1b1e0c9430284510c1a01e458e8f911b8e08cc11e852f07ea05ec25082e71e8e033c7718f330786015c1d783d5056601f458e85050be501f62b580e680f3393c2be84bb08ae09bc23985571ebe3d3c28a85471db63b141348ea10a0a17ca01fc789198e12f415a8005163a0fd403a8d8501a20a1c5858029007e3d9c0ae8ea11f2208cc03b806f03da0bc41738f4716360d647718f331a9a3adc099403f807e090416a811880ef033c01a8274805321cc03a8b1d02f614bc1fa8b0b049601bc58d8b0d0fb629dc10a820b0536023c232844504ca00a414080770b3e0b6c03c806b0246095a03ccb0b019e0fd4125855904c2025c160800300ba005c13681f501561722014cb0b00ea2c7400283f5161a29dc43982150416033c75b8461198e12f469b810705a60bc473282e71e8e04d458d806f06b23b8c7998cb109820a1418b80790a9a3d9c6e380c71a9a181422887891f22024c6c28e4f056215f409084bb1cb2115c102802880f301d45868d37163601bc1ac80790f122c3400280c100ea3adc69b8b1b00de0d646e3807c80f31e2473282f1198e12f415a810705a60a1c585813519620a1418b8e4f089611442608b1d000a0fd40ae8d851d420ac40cd826900f2371c09040978302049407d82968127399422884bd020e0b4c14283171b8e18142a68f6717222c7429783f502f612841738f471dc63ccc7c88d850562048414680e309763a8422b85f304de17a423985f50aae0f547af861d1e9e14542a38edb1d8a0dec07281f10339023621184e902ea10d2043c03d02c501f666384bd020e0b4c585813519620a1418b860509822c740678ee31f22077402c8ea11b0a00f41588f670322038203ccb1d05ce3d1c7998ee302ba3a84079845904de11cc7c88e59040a3aac7638edb1d6e070203ac77f162501ce58e84db059901be58c821d16262c74036c52306920fd4031c5df0a0a0ab202fcb1d047a0efc58580cf1616024c119814b07ea148c02f809b030e020430a8101053a014c056823b08f5017e0b3806308ca09ec0ad404f963a0fd44398a770822085404083e280372c5c119826702b500560de8600801b2c5c1198267092d00161628787009e001400d862f001a2c6c10c8223002a0ffc1628787163a05ec29781a513860b7403685050b720b64075401b96360b140d2801b111615d200dc00d04460b1400280151636086458e852f02f6006c585824b00be2c5c3bf8227172201e4282861680bf1e1c2ff834f00a21562027cb1b034a222c036401b80362c6c16281a5111615d200dc04f162e005458d8219000a00ec1118b1d02f614bc16281a500be0b1458d8005044e06940278b17163a00540bd82190a5e17ec3ee8ac90446033c00d803504ea04a40cb81ff02f206bc0b483d10a620c242ba821f018613da02fcb0b0f0e270c036805f057e099a036c3bb02bd017e585862f02d603ac24581c480b30f0c09b83a90bd2064a027c00d0432001401d855914de1e1c1728a5a80370b1458d8005044e005458e8176802b1dfc5894005858a2c74111800d0432001403384db002a2c5c537804f03d6122c3c3805900be2e4452d85ad081e006c156405f801a08641628b1d000a136c00a8b17009e1e1c02c85ad04322c74002804f0446019c0f5848b0a5e07ca02cc8810af20b9436c814c809f1dfc589402980be04f200acb1d000a0054111800d1636086402582b90376013c01484e30c860c0c162847900ce07ac245817b0a5e0f0c26d8351031e0c1c02c8005002a013c014888f112215d202cc5ff00b2103c148817f0415016658e84db0bfe296c01b809105de05fc1808382809f088c10c81eb0466125a020c18f055500b603a822101fa01640ac4029858a003411180050786012c15c8015043206ec0148b91075e2c7426d8787008200b458e84db009e0bf41fe404f963a0fd414d4041963a086420789e313ca1574236831906a2063c183402d94de05342e98a5a8053086411183c302a6128a00ac77f162500166588b1b058a0d6458e822303da003410c8f671cca0694193852f02f6371c04387871386013c662877f1b3a00541628b1b034a00144458574802b2c5c7278a6f08f221cc178836b14b6)) (q (ReplayFast.packedGroup 6 0x5ec082846109b61284195832f002712440fe400d9d6e00a458e852f000a0b9c1fa8f47163601bc00d83591cca007c06780d501ae371c66284bd001a007c06b8b1b0036270c0148b1d02f614bc03787db00762c5c43980130a9a04343c581ad031603bc40387f70966242c42785548027007c6e380cf198a12f415a8b1d005200142ef8d8501a20a1c01d8e4f04623e443bf80d51d6e14bc1fa8b1b00de0d64771815d1d42141405d83f703e600fc69b8f67020e004a006cb0d1a7208cc2018107092e0b4c3bf84fb080a1814021854d07420d447b3800d031e0bc4228802310e6270c0bd83f5096e09e418a8449088a23e416380510b49008e3c4802280872c3401480d508062c741fa80ba8077007c0678cc5097a2c7401480050036177c6c280d11f221f6c3bf8dc701ae034c75b817b0a5e0b9c1fa8f47163601bc3c383591dc63ccc060803b0a9a04343c5806d1ece12cc02087851a9a3a8405782cb1aaa02d422682a10086394453b81ad042a000406e403b8182007c3bf801b0bbe03540148b1d0a5e00141fa806f1dc62c6c0ae8ea100762c741fa85df02ba3adc2978ee31636141405d81af03e600f47b3807c8077394428280bb035e07cc01e8d371ece00ea00fce651d6e00a458e852f000a0b9c1fa8f47163601bc1ac877f003e15347b38dc700ea34e4106807900ea007c3bf8eb70f120f0c5c88029000a2c341198057075e361406081ed1a72371c2a68f670a92151458e817b07ea14bc25082e71e8e2c6c03783591e663e4428285f31d4206fc10680d11b3a3b8c27d8d8f0c0a369403b80e280f32c5c17881bf05a613ec202860508a21e240114077834615ac15983d5198a11fa03ac01f1b8e15347b3877f1cca3adc0028b1d05ce3d1c0148b1b00de006c3c383591dc63ccc2ef806d0f0a3e4475082cb1b0a01d4002801f0052006c58e806d1d422e441fa80630932177c7c887851b8e15347b385490efe05ec297806f1dc60f0c060807701820f0c58e8029000a007c00d85df1b0a2c6c03787870f0a0b2c0368ea117220fd403184991f22371c2a68f670a921dfc6ce8e651d6e05ec29782e71e8e0d647718f3305e229dc1de841108a208542ba8d4d0abe03cc105808f000207dc22b842108360a8413783e508e6155c7af8f4f0a2a151c76d8ec5064601e411982ff00ae0ebc22480ad063901e60fc8b1b0f0a0ef413087db1cca34dc03c820d003a13441408d5509be32c40f086050662363c1af40779ca201dc69b8233009612dc02b83af0c06099c1fe809108420bfc0568025063a051c0fb40779b0a2c6c3c382cb0a0a1f6c75b8b1d02f614bc17383f51e8e0d64799820d01a2010c02d81071962331431785fb0812092c10f854b00fe098413580ab00b101d658b8e4f05e229dc1de84cd0aea3534088800b03f20b841188cb108a2075c0798d5508ae078413784fb03d1010e6ce8e6509f6363c3028da50afa0cd407180f30ad6115c00e858904de0bd4157401f8efe399475b800500522c741738f47163601bc1ac8ee31e66007c58b8e4f05e2010c00f8b1705e2393c3bf8b1b0036399475b8029163a14bc00282e707ea3d1c03783591dc63ccc53b83bd0bbe3e440ae80751d4214142ba83f7105a0b846588d4d03ae35540f0803f1ece371c0744075963a0fd42828192808734e41068dc700863d9c03a83491d4206fc07487891f2101d60148b1d07ea02ea021cb0d163a14bc1fa851304820b5c16a8463008500fe1aa8b1d0a5e0fd428985730836023200fc77f1d6e00a458e8b1b00de0d647718005018201d4750801f1ca201dc00f8e51000a2c7401480751d4203043bf852f07ea2c6c037801b0f0e3b8c01f891106aa0d4c01e8f670a0a1e243c283f7059600ec69b8233096e100c2c2805702d61394301806b0842036c15b4077961a34e41198065041a36146e380771ece331408380130f123e4201dc7891b0a2c6c7c88eb706b208340408b1b0f0e1e141658b1d0a5e0fd428282630fb6270c0bd805b020e32c466285fb00761024125821f0a9609ac1638575056e02ac08e884f08be050c28781fc8103371c009407f9636000c2d984d503fa117c15b40598fb62c6c4e18b1d0f0e09b417483cb02ca13dc222884f0bf20c2414d85dd0e420852009c0d11b3a13ec6c78da5002500fe0148b1d0bbe016200fc005163a00a403a80c10efe2c6c00d89c31d6e14bc1fa806f0f0e3b8c439801f077a00fc28287890aea24441aa8353007a0fdc4278f6700fa08cc25b84030b0a015c272806b02aa0b1c10588f90842112200fc873000a2c7401480751d4203041e18d9d1636006c4e1852f05ce0fd47a3806f06b23b8c7998b0d1a7208cc032804b096e08346c28dc700ee015c13a8f6701a233141d483b70332007c083891100d6079427d8d8f058e18146d288f1113223dc47c8525089215ac13f80e302c23e442858209005901f658e852f0f1214146c28d4d03f23e441fa82630fb63a846ce83591a6e08346aa8079003a134414084df0c0232c46c783311b4a0b241b083c501c101e62238a77138602cc14b83710b661eb407c403f878601641d482c30b4100a63bf8b1280473e447278b171dc63ccc73282f10afa12ec22b826f08e6155c7af8f4f0a2a151c76d8ec504d23a84291850507ed006e0028b0b019e00a458b83c3007e) (ReplayFast.packedGroup 6 0x1e243bf8b1f1626153429780bb007e0fc2001c06d001a2c6c0078479162e000c154804b096e008c1e18787137a242458e861102f614143c487850efe164c58f81d30a9e125c11e852f00ae00b41fb860307fa108400f802506fa111422f814304ba1692001c06d001a2c6c0078479000602fc0118643163a18440bd8037163a0a2c29780728007008c0068b1d000618441d2839f0175000e007800d0046190c58e817b006e2c340028b1d0efe008c00180a70b961e2c2a540038046092c58e806d001a2c6c4848611001e221c153851d0efe1f6c23c8b1707861e1c4de85050f121e1458f852f000613fc2a583f70156042424c80590076027449780ff057a013442782ea800b33140118b1d02f601b40068b1b12121844007877f1a6e083428e8cb100b610ec44382a701de39946ce8479162e030472883590a0a1e2458f80130a5e36141fb8d8f0a3e146c0188d4d06620b2403b857d01e600140558b1d02f612844de86431212073400e802509b211140a882bd0422258413b400599b6006422c800d001e008c58e8b1f0efe36740028d851b1e36940368b1b0c22004c1738f4708f23d9c1ac8f331d6e00e201bc5050f122c7c297804106a100c632184b306a1008e3bf8b12804309bc2a38016801f2c2c00680cf001e04b401080a7024e0e3c1cb8b1d0c2202ea010c77f1625005e7998b1d1e8e0b9c03a400f827e003c5858b1d0c2200c4125817b0a5e005c26d81eb0be20a4415d80850b0a05c200bc00d00622c743088b0b019e003c00b861500a60e3c1cb80ba802f003403680051616003c58e8031046605ec58d89090c22008444382271372033c00b8023131a06a411e80030a5e1284160820b004a117c26c844500be23b40aa88f9006e06a42ed827905fd00de08d84410932146c08584c3030603d40b08393051e071a00bcb1d0a5e05ec2508b0b006e011430a812f002e014c109838f072e0f541ed8381014a124c2c04037847a26e40018b1d0a5e05ec2508b0b04962424160820b004a117c26c84450356238c136806b03060584044844100e2146c26180f5021e0da41c78213032500c63bf8b1280432c740078b0b0042013c119817b0efe008e58b82a905fd00863bf8b12801f003c58e8611004217c414881611616033c01840218efe2c4a009cea10a46004a00cc3230386008c6d282a3078a3614152400f9d6e00847508037001e2c5c0608b0d1a6e2c6c036800d044e130466384bd020e0b4c58581351962008c18b877f059201dc079835908ae36746d28005163a39441738f471cca3d9c7998dc70242006472c8399045a11cc3c482e700c236140c4835d00a23aac0a740399b3a39446e385990242006472c839906ba08b403c4003963a14bc00182c10416009422f844501e100de3bf8b12804300341df80050a462c745858887019e2c3403d824b02f6003c58b8283006e0174097804701ea0e4c01c8055004101ee3bf8b12804308540ec400f963a14bc0bd806d001a2c6c4848611110e2c343ed8a77001e104410a8a990abe0df401084450582188400b407988e63aac0308ec10312094c03c406d8f1201b2037c4af0b29019e0338ec104de01bc03f4037963a0fd4160807b041600dc10a4015820e12bc00a407f88e6151c2f2406d96322c7c58e877f00da2c4a03ec457073209bc0d94021961a008436d829904a901d603a85e480f30fac02840779cca1144253833480eb145423a406f9d8e3b72033cec508b5018e15a828680c33e4421440519f2210b2024c303161d010e3048b1e807709ac58840298c6a149a011c05b050900360068789163d007614f837c8037134c586401388260fda007ca770fb605b2006c029163a05ec1fa852f0942003408281eb0522118400e8029163a0fd4006829109b617c40f5817b0a5e041400d87db001e15142a4821d0a0a01b40a28013019e034c5ab80d7092e0e840868233031e12cc02081fd09fe032c0578061004e29dc05881d90142090c1248083013e08fc2cf80f6802700a458e817b07ea14bc0068105001e2e4403184210836141410e854500262c5c0148b1d07ea14bc006800f0a8a2e4400d821d0a0a05ec082806308361084009878500de15743c38a770af2100414983bd119e07bc1ce85d4803b2c3411e823302a6019c024849709160254039848100c2011400e8549028a022c1998491060d00761fa80ba80272c740bd810508c2136c25083c30572007c1d782f707a6011c009400f801a01bc0078f670052001458e83f5052217c40a481eb1d6e14bc58d83591dc6008c58b8e4f14ee00ec06780d51b8e1dfc2ef8cc5091604646ce8f9102ba12f40d782631a6e36147508447020e034427d8d8f080a18146d2833501e60dcc04c811f0ad608dc00e80a2807700340148b1d07ea15740f585df007600340148153163601bc4888023162e29dc3ed8b1d07ea1574222817b0a5e041423084db0942006c4e1831b061e0c84439814306ce0eac2b88567078e12440d0403b82e60b4418d827c80472c7400684db005207ac0bd83f50a5e04140378b1b07860ae401180d50efe177c245817302ba06bc13183f7052a0e3428f8421003e081c17b8a770fb62c740bd810508c2136c2508b1b008e037c23881fd048a093419687ad0c25008e00682b9078600a458e83f50aba0c6c1d5401f963a))) (q (q (ReplayFast.packedGroup 5 0x941a48008804b2c643c383bb007d00862dd8b10801f2c6c0108b110a0a007458980011616010458e8b09001e00942f98b18804b003c1a48b18804316ec588401f802a03b200ec3ff1621006e21e8477002e0624028802100273d7c00940199cb60d1a00bcf6700c1003e1678b14801b0054095400b805a2c3a000cb1100021e2458a40098a460bea002c54d162a15a40ef89e30a021e1c2ba8351059600ac01440018082000458e8349000a2c4c28285f2800b2c443bf8b14800300042c18b1080032c5458d8b110a0a2c2458c8001034a00240208b1d162614bc587824b09fe1e1c000817b0c2e06a40188065006a121c17682cb0009002601d8574800b17fc311822b0019000658480091632089c7718b13161e092c58e80410a7202ac75b84ff02f60d642978d9d1d4232bc0eb8f3307ea12840008d4d0032007c3c483f71b0a02e428f8d8f08d6369400585490a9a371c2378f670c0a101403b80f308ae09bc00b854707320a8c019856b198e36cc20482610009002e6ce8b0f195e075c6a6801916262c746c28d8f1b4a01041fa801f00160b9c7718eb700122c641ac8ea11e8e00c40c9803d0c323d9c69b8331059208e403b80f300fa0a8c6e38120800b270c012800f0ac900060208b1d07ea2c240048b19044e3b8c5898b0f02f614bc1258617035239946ce8ea1195e075c0188b0d1a7207b40328035032a186425b805b1ece056c27982d309f6000413c82711b0a018c0178d8f1b4a353401b8331041e371c12d823900ee1e242f58005051a0f5c728801c80132c240228b0d0fc62c3c2828b1d0082136c58983f5041611840bd852f094217c4125806903b2002401882b91612087c30b81fd0106097c01384c70782006c1fe4045808200c458780350275010658885cb1629001e73282510406001a01fc1a5062100ee58687e90955005600a8b0e800b399400240318a0a00c201bcb0f1a9a07b4219403180622c7c58a8789162100c658a8b110f122c4458b8031161200dc58a83d71636268c2fd8b1d0a5e0fd41fb84990a4600ec58b8b1100622c541eb890b0ae900ee11a882d0ae900e629783f50086098c1eb8b09134617ec0d78235105a15d201bcb1116261dfc58a40319622176458c83491622160c58985f3163900b66578cc5004610fa012cb090c5e1f8c1f34023995e113c58440079cca001c0fd402185ce2c7200fc2e309f500161468004803b074408b81e3064639642478b1d05ce3ccc7a380671d720d6422c80b700410066037805a80273d9c182400f9636257c174400d963a05ec297820b011e16aa002c4bb02060bc40664003963a000c3088b1d0a0a) (ReplayFast.packedGroup 4 0x32bc0eb8001161613c4662801505a613ec0318b0f1a9a008c00682391b8e367400f8d8500160bcc1a58b150fba18bc1738f331dc605ec7a380310572041414885331d6e108420d8329031a09bc3568473002e06240288013033e151c1cc824f01320064728858b093600442cb81b51619002615182f904de11cc00b818900a2004c0cf85471d6e0e62003c505195e075c5848001161613c4662801505a6007427d8063161e353401180051622003411c8d9d16262c7400780091b0a002c00f80071b8e0bcc1a58b1516320d6475082e71e663b8c0208f471d6e0ca41378473002e085c0288013033e151c1cc809900723942004cb110f122c52003c041163a0074589852f069216ec0ed40059636141400e8caf1612000458584f1198a00540eb8dc7080a0b4c27d860516262c3c6ce8d4d0046007c00481ed04b60d2c0108b11162a18bc0078ee300823d1c58e8025000a34e41288019000e00745898041004a2e4458e80210be5001e58c8ea1061a0d640d2824f05f239442738d85030a0754445858d016e151c12c801b0a1a109c00381fb0092079a012c041003a2c745878b130a5e00240108b151622009400e8b1300822c74010852f0085009658c8787034a0eec0af816b03e50026586802116222c5458e8b0f008200045858b09000a)) (q (ReplayFast.packedGroup 2 0x1658d8505195e075c5848001161613c4662801505a6007427d8063161e353401180051622003411c800f0082001c6e38d9d003e2c4c58e85bb1b0a002c179834b17220b9c7998ee31e8e17cc58c8ea106b20024584800516222c740078041000e2e4400e8b130b7617cc58c85fb06b23a841fa852f07ee) (q (ReplayFast.packedGroup 1 0x2c540018b0e80030104002854d162a001c58e8041000a101c00e8b1300022c2c0188b0916222c3c03280c5007a2c340b9840908d60b7a003c5df1621) (ReplayFast.packedGroup 0 0xb110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084000008000000844000000000000000020084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084000008000000844000000000000000020084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084000008000000844000000000000000020084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 101, 170, 174, 179, 207, 230, 235, 250] 0x400084000008000000844000000000000000020084000000410000000000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

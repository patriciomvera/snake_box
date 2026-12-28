import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1478de)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x161ebc576)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842f851) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436851) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2b7)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1da2c45688d) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 46 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15b6af292)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1816fb2a8)) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1696cb594)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe619431823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x156ea6290)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0x10316d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a6ed2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644a889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3584)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x104147) (leaf 0x114a27)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x202304588a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69853)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc78881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 47 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15eeb6294)) (leaf 0x1e22c456831)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16f6d729e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x6d05a)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1546a128e)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1776e72a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1a432845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f63746d89b)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2bf)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4294)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742a81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1857032aa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a452825) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1498e2)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17def42a6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1686c929a)) (leaf 0x17a2d452835)) (.fork (leaf 0xd619431843) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x160eba296)) (leaf 0x1762d459833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11718f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x18c7112ae)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1508f0)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1d432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e195) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2844f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x79072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15369f28e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x1722d459895)) (.fork (leaf 0x1021842e859) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16224446889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3346588d)) (.fork (leaf 0xee1d439863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2bb)) (leaf 0x1161bf)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 46 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14a8e4)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15587a)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0xf21d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a324628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0x13224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x4f01e)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x157ea8290)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x19222424809))) (.fork (.fork (leaf 0x104131) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x153876)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1141df)) (.fork (leaf 0x1722844c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc2b837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4586)) (leaf 0x1722d44a835)) (.fork (leaf 0xce19431823) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f636c6989b)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f478881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14b866)) (leaf 0x1762d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x11318f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1578fe)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1161a5) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19a32462845)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17e2844f89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15623445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x73066)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1488e0)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x152874)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x164ec2582)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc31853) (leaf 0x121812))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5786f)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15e6b5294)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646b899)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde19c23827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x10d1ab) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14f86e)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x6704e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15a6ad292)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x154878)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x168eca592)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19631c61883)) (.fork (leaf 0x104169) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2b3)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109153) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b45282d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b434865) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2444688b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x152e9e28e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1518f2)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ca1b434865) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1626bd296)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1021842f821) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x14224446889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da374668cb)) (.fork (leaf 0x1021c436831) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2b9)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe21a433865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(start h 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14a864)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x181efc2a8)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1a433827) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14e86c)) (leaf 0x16a2944a835)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1b43582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x1de2c45788f) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1576a7290)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17aeee2a4)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b22644a889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x165ec4298)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c698cb)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1181ef)) (.fork (leaf 0x1c629451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15eeb656a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11018f) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15787e)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239471865)) (.fork (leaf 0x17627c4d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16fed829e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13623445883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x72064)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 49 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148860)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1776e75cc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1b432845) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1422644b889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10a175) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15deb4566)) (leaf 0x1822c456831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e234466851)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16ced229c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5d03a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x159eac292)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x168eca29a)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xd619431823) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c631461883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235462895)) (.fork (leaf 0x14622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da344668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0x115195) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa33462845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153ea028e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2744888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x176ee65ca)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be36c6789f)) (.fork (leaf 0x10d197) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d42a835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c868)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e851) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a224446889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xd219c32849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45282d) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 46 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15d6b3294)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x15224444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5602c)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149862)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1538f6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x116a2b)) (.fork (leaf 0x1b22844c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14d8ea)) (leaf 0x17a2d452895)) (.fork (leaf 0xe61ac32863) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a625449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14b8e6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23646a859)) (.fork (leaf 0x11518f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c48821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150870)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x13623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7506a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1566a5290)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1528f4)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39857) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xd619c32863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39863) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15629451883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5568)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1887092ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x10f1ab) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14f8ee)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1922a444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x6a054)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15aeae292)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1548f8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb29a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xe619431843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23746d89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1b435863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x161ebc296)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10aa13) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da334658c5)) (.fork (leaf 0x1021c436869) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2b5)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x173ee02a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed414d43ed8506312c13f43eb93122fb21f4cbef13d609dc4f743e58efa16745fa43df87620ebc14d43d9a176432a189c3131e210f5e1898f0e87970c4c78643c386263c2a1dec3131e110bb61768e1e87770bb470e43ab85da386a1d0c2ed1c310e761768e1682db05b4708439982da383a1cbc16d1c190e460b68e0a871f05b470442fd85fa37c21c5c2fd1bdd0e1617e8dec87070bf46f5437985fa37a21bbc00b1bc10dd618b8d8886e70c5c6c34371862e36121b2c3171b050d8e1848d62861f0c3c6a94361861e3542188c3111a890c6e1888d42860334d418d83011a4d0d7e18d8d2286bb2f743b8435b97ba19da1accbe10c610d5e5f0862e86ab2f84316435397ba18421a7cbdf069d0d2e5f280a7086603fa1a2cbe9100a3284401433d97d2147c2958bf506731dec401433797da147c1a48388866b20243b287d286571ccc39a8c04864f23cc5848926864b0aa433589b90cbd0c8e0818be486433c9c794831992220d2c5f643139e0a0004783430d83d62fa2185cbe70fa6325c3e843059ab6357404bc675012e2fba17ecde5055a379a0b6ce051c0e05ae0b5877f02da2fd20b5c16b17d10bee6f98c431be9068e7108e23032b06540d18be70f362fa2176ce1305963852068c6af01a22faa079cdd11b9e368c61d8da481e336e40788dba8017002c6e58db91b760b8c0058315062e372c0798d791b12366c00583170612372c0798dcd1b6236cc6d18da51b2e361c1908d7485c7363461c8d8e81e736ec6dc8d6b185a35b2005c32301e60c5c6c583151afa0c4c6b4830f1ab20bec17682fd060a0c2c171800b2192431c674400b801633da171c2e31a090c2e1858d0e860b0c1468e42fd85fa34b2176c2ed1a790bee1868d4a81e70c5c18a8309061e0c446cf8da11b1a363c6c48d791af635ac6b68d651aa63514079830105f634946938d211a2a04d468940f39a6a34bc69880f306310c8e18b8315061236d46db8da31b4a0c746cd8d891af60c866b18d5b184a357218ecda51b46363461a8d8e86370c6c68882a71a250c6e17d8d1486331c045f243179afe0abc6c0431586120c4c6b34309862a0c5c184830105f634dc69c8d311a4a349c6908d150266344a18bc3111a8d0c561878d5486270c4c188830d1a910c4e1878d56862334fc0018d40861f35341548d4e861b0bb41848d3a85db0bf41768d2a85fb0c1417e8d1a860b0c2c1828d0c86170c2c18690c7218a339a186c00b19e90c2e1718d0286130bb41808d2885db0bf41768d1885fb0c1417e8d0a860b0c1418490c521863392184c00b19e50c161718d0086030bb417d8d1685db0bf41768d0885fb0bf418090c32182338a180c00b19e10bf61718cfe85f70bb468382fb05fa42fc85e8cde85fb002c67642fb85c633ea176c2ed05f6430485f8ce085f7002c67742ed99fa0b8e5ef8cf880172f6c67540098012325400542dd8012324c00542db8012324400542d98012323c00542d78012320c0054007801231ac0054005800a305400342cb800a304c00342af800a30440034003800a303c00340018002303400142ad8002302c00142a98002302400142a78002301c00142a597c22f7460042a397be2f6c5ff429f97ba2f845fe429b97b62f7c5fd42999796002a14acb5700150a4e54c800a852324840034277923a001a13ac91b000d09c648a800684df244c003426d91be000a135c8d10015092e467800a848f233400542459192002a120c78f000d08ee3c68006844f1e2c003420d8f12001a104c787000d07763c2800683ab1e0c00341c58f02001a0e0c757000506fe3aa800283771d4400141b98e9e000a0dbc74d000506ce34c800683631a5c00341af8d26001a0d6c691000d067e3478006831b1a3400341878d16001a0c0c689000d05fe32e800282fb1964001417b8caa000a0bcc653000505de328800282eb193400341738c96001a0b8c649000d05be323800682a3190c003414b8c82001a0a2c63f000d04f631e8006827718ec00341398bee000a09bc5f5000504d62f98002826717c4001412b800e17bc0024129800e17b40024125800e17ac0024123800e17a40024119800e179c0024117800e1794002410b8006178c00041058006177c00040fd8006177400040fb8006176c00040f98006176400040f78b8e002207ac5c5001103ae29f800881bf14f400440d78a76002206ac449001102ee1b1800481730d8400240b786be001205ac35d000902ce1ad800481630d6400240af86ae0012056c355000902ae1a9800481330c54000408586220002041c30f000101fe185800880fb0c24004407b8302001203cc17f000901de0be800480e705e4002407182ee0012037c175000901b60b9800480d705c40024069826e0002033c1330001019605d800480c702e40024061816e001202bc0b5000901560598004809302c40024047815a001201fc0ab000900f603f8000807701ec000403780e6001201ac071000900ce0378004806301ac002402f80ce0012016c037000100ae01a8000805300cc000402780620002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5540ab8be6821326e44da829e81e32f941918c2b021103b620684091805034e7bd83a51ef9002e17d863d05da05b41878e0305fa0d8c182800b06120c5418b8de11b9e378c6c6831d01da363c6c68dd11b9e356c6ae80d30d8a2f8a076cd631af603c46c78d8d1ba2373c6b58d6d01da1bc45f240f19b1235d46c38d9d1b6203c46e34305860a365c1bb80f31b590d8e1bb80f306c636c46e4800b1bc518f60cc8e2c85f7390c720863d1c5e0bec718463d861e37fc1cc83bb07170664715430f871618f41b88dc9061e0d8c6d9463d9bbe0dc46e18db91b7637746e88c3d1b9d0dc61878daf1b5a0c74188c3011b250c3e18083051b310c061b8863d0c7e0c3c188863b060118fe0d18d608c7b17e46b8463b8c7a18ec5f28d2f0c5234c231ecbed0c7a18ec5f28d310c4e34ba31ecbe91a62017c697463b9a5e016c69846399dee001c77c46319e6a001479b462f97e23d0c1b58f448c5b18b45f2900108723ffa316cfff086a4002315c62b17e6419459c90628c57418c28590648c23423c2bb908c86eb42ac16e90ac86e742cc00490b486c70c146ce83750bf20c546bc430586e60c140d18362860b17e46ba41a39ab60c145f180951ab9066671081991c42068c5f587a11c4506665f38e2303322fda190cf2906422fd41a68f268bf335ac0548d6c8bef373c6e887470e820a922facf751f123e2c7bd8f7d1ede31dc7b245f38bfe1b922f8c93114d218044ac45ef86820d9c18f45ed91ee27ca2f5c6050fa917a63bd88008bcf23c44b045e597d21ffc2ee81750549178e5f98acd198a2b3a2f0c5db10d211d22efc9e917dd17765f4855103aa1ffa2edc86b10de110a036c06d0bb3027c15145d79f9a3f3c2748a3f17dd156e2ad8bf8815f0fec05784008bab0d2425a45d38f9e2f9a2e8cbed0866173e029838889b72fcc0028b2b09b506560ca87a117d517264dd8bf08b8f2fa40e282090ff915de2bb8bf88b8b2f9438c81870b771c94152421b8432086c14d45b798060bbc143827e8b671bac5f145b1984e096a2d7c289029a09722d6c16704f116ae10d808080bb0a2410c814304b9016e02e805b17d1168e06380c905351656282850d1805164e4d189ad05490dae5fb893706d62fb22c5cbef13de33144f8418797ca1c640c387148b1327ac5f745878ade15822c2cac917e501b613c827f00da160e14582a28b031d0c3a28c048aff2c2c5838b0516120a9439e857d8e7e30122bdd047161a41222bcc42107fa15ce51d8a41054915665f782a50cca10844f8455397e232bc52c425784ae308412d450b8a162fda2a8c7fb17d1153e5fb84fd18ea13da2a6cbeb05f2061422544b7875212da2a5ca79150a301202ec05d0c562fb219fc33f08320ff2244c59f0911134e33486e483d720b44148c04815b20ac4188c0480d72fa45f684d30a52125c1c481eb015a01ac1514549925e0a7a2a3d0950b52425a29cc51f0a7114b65188a2b054911265f484490a5a151662381f08a870ee45f886a109d51506221895a871b0e345f6453f9cbe39d229ecead051e3aba29dc79508a114e61a48394820f041c5f2453797d61e5c446452f97ee146e28f84f28a2727cc5f7450782f606ec14f446d921e2d14236450397ee140629084f2857b0af45f5420d841a2f9a27ac7610eb113964cf84e4867b14a419e44f389ea2fda278c181033e1c6a277d07705b241e2276cc6305790ece1d98bf109d724ac52c44e99f9a10447e744e7a08e412458d8b1d054913963948a9e89c70a9447889f289c30ea42ad410397ca30a408144df9f3e3ed226cd00b05ae4032266d0990999135e47c8bf289ab31ec2ae445f88be0a7a269cbed0a520e3216dc2db2145133616d90a089972c1c5828c04886b2a4421a8bec8993157c6308554898f2bf45fa44b389661c6a15fcbeb057e317c15d44b3993a1c72194c329096513164be897312b512ce47e8bf284ef12cc5f3423b835e09da106c23b041a1f2a13bc277054911ee23d8be689871a6c32f44b78ade1562259c241044e1f2a256c767054912a62ba84a7843a156a13bc2770522255a252c8330eb1128e2ba855a893b2fe42ce846684ef06bc13b449b8f2e22bc4058802892f2fa429481ee892b202c4078c04891f411c265904889172634650898a891308742b0448392b233344ab4481945a301216dd09d05b6427a23dc1c503aa1f2a23ccbeb04620aea0fac1f517d111de3fd8cb70ff911d64c98995180911ce18c8bf488e32f9c3e68cb70f9511be483898288cf2fe410e846684ef09dc152446d97da2614666898288d72f8c44c845c88d30afc5f5442388462fba233c5710ab90aee15d8bea88cb2cdc5f9446385b616ba0abc1570ede2fca162c2c517d511862ac8bf888bf24a4475895888bb2f8c53486ad0dc9116e5f682a5088624044c5445997d205a4290830c88af2f9c304880d0fa911560b484b488a72fac1688225058111465f4877d0ff5113e10b82c488970b1463382be8817103c20582a288932d145a381ef83de2fa2223c867088511164c38cc91315110e4cb8991054911063748be2887f16742aa443d94ee2a04602442194361082212ca6314b63012211c3e913de108650f82a488371bb45f1441597d2201465a87fe87f3043408782a287ef31a443243f5973615721f9c59f0aa90fc62aa83ef876e) (ReplayFast.packedGroup 6 0x13be83084ee8eab417c27745f9a0ba17e2316d05b0bf10f5e7fe83d687973fec1e544d99ff21364316900489b3136480847539f761d467d3874f9f2a1d367bf86399ed218c61908f5287573c8c1d543a19e3e0e821cbcf1d072d18be78c839086430ef431786311e2e0c8479546318c623ce2317c62f1e8d0c4e773831287073b941c143659dc60d922f3cedf06c10ef63a483bd0c723b742f38eec8c7318e477d47499d8e1d1675887419d361cfe74387399ce618ee72e839d9c920e3e0cc8e3286f3375418d41998c5606641ce838f1bee374c1bc419983323892315cdbd07b336446d341a39a42068a1bacd1f03450dce1ec837306ea42c21b9c37321710f661ec862b06ea42ba315c373216d13be27790750c5641aa277c4ef20fd17e62fc90730c5641a22fcc4ef20f90f5e1eb862d20110f5e26c901487970f2c31690068797136480943c3878618b480143c389b2403a1d5c3ab07860c8479943c38c623d021d5c62f1e9d0e861d083ab06423cc21d5c6311e7d0e863178f4c872f0e5c1d083211e5d0e863188f3c872f18bc7a5439187220e5c1908f2c872f18c479d43918c5e3d22189c3130722179c77a43918c723c0a1c1c3d70706179c77943838c723c021b2c3cb06ca179c77843658c723bfa1b0c3c306c2179c77743618c723bf21afc35f07560b8c6fd839686bf0664714431b86360e841c883831bf10c6e0cc8e2683470d942fc81a306c20c6c1af863a887341b425c906e886b10d421c8be488932d1422443f197f2166c1f8473597f2167c1f8413f855a06740b1813e8a473f347e785d70a45199600089331212238a32fc2a90cca197a2f4cbe9101217a2040c2a9010e0202204cbf50b3610222f7c0010bdd1cce1568149027d17ae5f3880d0bd5028615480bf014202022d8c289029a16c42d744b7896e2fe227ac2ad09e916ae15480a50101160615485aa8aff2c1458385810afd066e156819b02ca04fa269cbe30d4a134a236c46d17d914ee29d8be889870aa42614335866a2f9a397c2f711850ee65fc83b907e5113e5f582d1089d0c9e0028326887f10fc5fc472d902e081c6e88dcf0e621cac314812717c51b9e360883506490b065f186e7194a106a0e6cbeb057a314c16041cb97ce072c61f81cc8207040c08344f189e22f92245c48b17d9126e24d8be8817b0abc05e471f8ffe2fa238ec80517d115762ae8bf88e3715545fc455f8abe2fe225ac4b517e91c6600388d28e2f20045f4471590062fa2382c7d517cd1c0e00088e285b30b645af470195962fca37fcaf917e91be657d8bf48deb001449346f395ee2fd2378caff17e9172e4c18bec85bb0b742e540e581ca2f8a372c6e517c51bb63738be28dd727c45f746e993da2fba18fc001063d1a160548be10d091b8e16b8a9e888b11145f646d793162fb2369c98517d91b464c38bec8927124c5f946cf855a04fa1edc3db17dd0f761ee8bee87c30f845f7444d85ae1132364c2cb0f251b1e154808081d303a45f140e181c22f8a071c0e317c5039e0738be280730a9c01c41f183e22fa2362ca5917e1126624c8bf2897f12fc5fa44bd897a2fd225dc4bb17e907b60f68be883a307445f346af83962f9a03ac00300e9071e0e38be68d3f07345f341cf839e2f9a27ec4fd17ed13de27b8bf689f713ec5fb44f989f22fda34ec2ad0eb113fe27f8bf68d372b345f94699959e2fca34bc7d117cd1a563e58be68d271f4c5f346918f9a2f9a347cad117e50e4e1c98bec87130e245f6468d958e2fca080c10117c903fe07f8be48d17155c5fc468985822faa161c2c317d5112e2258bea8cf71c6c5f246778552197a307c71f17c9173638a8be4870b22345f543118e322f92004c0090b990116022860f17cd0b8e1c282e31bb2376c6e88dcf01e619dc1718dd901e6373c6e88ddb0e562f946dd8dbf1b520c446c680d11b1d19de5f1811517ca36e46df8da90622192e6c68d8f06e31afc5f842e38c960dc46dd8db905c60dc46dc867b0c9619dc1888dab1b220d942fc81a306c20c6c31d835f1a3e3064690467b86e236e43258be31b4a36a433b831085c7368c6d482e3062119de6c680c51b1d19d610b866785e60b1a296cfcd0a5a3f3a0e4c1c917cd19861b38369053505b65fa85a717ea05a40b6465d97c6225c33984408cb72fa40ce8163061919665f282ff00a203fa32bce591022396a32acbed150e24ac4c545fb854e24b431185fa8ca72fa440483388ca32fa420a85dd101a0a92327ca35147a301231dc63b1a650dc61b88dc28c231844849464d8c224242325c3711b89068e0d18d5e8bf317e46b74649840220845f44647814e0bfc13c46458ffa2fa2321c259188a0972320cfcd14423f3a31fc96112be2cdc3068be7008a2f8a31ecbe9116a18644024629903e083c15280050545179e77582f71dd1175675e8e991d4114ae7bd89991ef9148e51b8c04899300041d385ee897314ac5f68b470a462fd2204c349097d0e960b484bc86ef016c3148be486c7110c2f382a483e707cc5f44323943a2864602431d887e2fe218bcbeb03260b3c16143078c06256217bc2f7062e0c1c45c8be8862f22f45f242f785ee2faa18acbeb05aa0af211cc239046e0a6a184c4c917f10c160c982bc85fb055412b42fb82a205cc4ab42ed89722fd20b6c5310ba9055e15385fa82ab))) (q (q (ReplayFast.packedGroup 6 0x25765fa834912ab147c25a494397ce01042848153039124fe5f786711482177a49ccb2d16560a922a6cbeb01861532416c82d17e524de35c861f02ad249e6e881151b9d24965f28923950e2fb2490c179026a0a7a48fc6b50d720a7a463c8c717dd08b6530822c923b014c394c041007119ee33d813d0b991c9e39387291809246e652851292332f94152861b0b890afe5f581a105f20afa285cb390a15245e5f38b370eda11c2285c50b17e509d64ad827512b111de23b8be8922b2fa4404877b0c89244e5f582d5032611a2488cbf70326243628484f6914f110c45382a4920301e415148a19f363ecc7e288a091fb110c15288f312c1230e46189608ecb0e6c151433597ce20243b2833519361c12455cbeb05e222aa47ac809054923a682087a9110a413c828848f206a40ea473c8e70e05081672c82051cb50c6e32b8e470c6d0c067d68fc11fa903ce18080f3063523961ba80450345238e7ac8f6e91c339644138e5a91bf411c596904891bb39641008e5a91b73f3420f8fce85db2fd41768c7109792366814903a865f2fbc47d8bdb065d235e72c881f1cb50c6618c84048ae73f342b98fce91ab25242c448d382a6126229ac513035e1622117c53517d108b647d816e844708b4117829a84430884111829a91a3026c05e48cf9cb2205c72d48cd9e260ca478a48cb9fe610ac7fa48c99e2623ec78a486d9d5a21b475748a18f161edc3c68feb0f1e0f2c45048c791e2258414885129187326c4af48c18c4a2f9245fc76b16161a3245ec76d17cd22ee335829e825b37446e78127824e04b415148b98d3a0a7a45bc19517cd22ce7e28fd891633f647f545e58246045c0a585e49157068415d48a98a3e13fa23cc2f308f1229e479895c914725b44b785e491431e4c80f8885113f40b4446d03f209d22163aa862d05b619341c584cd06e515365f582d50a99220e7468ea090eb256c660895c909b2fdc290884c90df189423642278b0a089c34745fd8bfa055a435c8f902df25640b7896089c72fbc21184210ce2138a434c421054a23c4375486797ee064c430cbf70a12153a340cbe50e461a0433d485f97f2089442dc5750d1521665f788f917321622423c84717ed21563058b3712b1214e341867690a32f8c538860b17c619cc45286e4909b2fdc0d084f2908f068429484f2908b169c0b4864690872fbc33887e2908305cc0b786ec907f225429b483d8b3e1c6a41dc4b90a52172a41bc27d188e09fa418c29f0ffe055a416c76b165a1a32415cbe70d5e31040e8450183121402414c8f70d1920965fc859f061104be098812f180520165fc859f0951200e5fc8577043a156a400c60102ad0576144815d05051ffe3d287a3053d1f363e68be90f4e13da3fec18f05351fee17882c684e3172c36882710bc91fe63cf879d053d1c660d881b30e311fd6301815684370a6c10d87f08fe7051c0b286ce8fe3051c0c186ce8fdb0a2c04fc09f04f91fae5f7866b17321f8a3f4cbf3173223e438047e397de23e43d947df97c619bc39184408fbb2a8c552829e8fb723b438147d9834206245f38895032a0e12332c8eb0cc91f3e55187ce8fab0a6c10d813e8fa72c2458582a48fa323b43324097812e2f8a141c281185e0a0a2a2cbe90a8a07ba3e7c8ef0cc91f3627b8c5509fd0c7e1a3831e895312a45fc47cb97f2167c38d87c5846a08cc14d47c382c61b3a0e3c1c7189a07223e0c1f903fa0a8a3dfc2f105aa06141634581814a021c2c047bd8d6619da215c42b14e62fba3dbcfd91fb613a47e08fa31f591ece5f78a610b111ec65fa85a702ce12d23d6d02720710f0e80d8ff707851d4e7e88fe48ea33ea47e1474f9f523ef23a6cf811f2d0c861908f6a8e933d547b5462f9eaa3dc22f3c5e70c5d1d167598ec88e833acc767473f8b6e3a7239cce891d3919e67448ea2873b0e7473a41998332394231dce351ca118e60cc8e4a8c6f38d47254631877a1d4c7e943bd877a1d447df43bd877a1d3c7d543bd87221d347cc439186c218e47c14361864218c47b6432186420d841c883bd1e350c861908f5686c318d41b087491dc118d631987451d9518ce31587411d6918ae2db873f1d3d16de2db87391d1516de1ce863b1ced1396630856d0ace16da1cec38f073a39821c7c199071e39320ccc379033238da16bca6f05ae1392314c4351525184e40b82070c5112963d18aa5055a1df43b184a48c232a5c30945c3952e18da2e0cb510c6913765e4863287b32f1c33c43998b8613721a8c5c306a108562e1821486631704198430186020e6218dc3011b7e0c6c3158dd686f30c041bc83d91b8113be27786108eab1d5430847a9a08a41523d0d04320a91e6e82290528f27410c8294791a04240ca3c7d02120611e367f783d68f173f2c7ef47899f923f7a3c3cfcb1fb91e167e48fdc8f073e7c7db47819f423ed23bfcf771f191dde7bc8f8c8ee73de47c7477187563d82189ced506251dbe76b83128ed33aa475f475f9d563b023adce811d291d667418e968017002c73643bb801639aa1cccdbf06f10c061cc83011b290e666c88daa86e742941b9438ba14a42a2171c2e31ca90d7e1718e5280170b8c0058e56861f0d7c71c42e38eb20e2c1dd839905c60c3c700475986be38fa3abc35f1c750dce853837285b7426c16d4611a1121842326d0850c99) (ReplayFast.packedGroup 6 0x2f9c17288ad17c51af606286bd17c91dae08c876a91a3008446840e797c6043c51880e6937b29c454e46b98f321ae22e2c1190b892476060891c907f06744de45018a022fda41ec83f17d51f363e68bf690732fe441c883c8f7b20d433587bc8fe7060c3f94665936a19923e8caa30fa10e965fa859d07490fce4e283f28bf7180c2fd4a3f947e2faa4d8c9b117ed198e41a867d0cc61ef23e7c9b50f9d0d6e04a835a865b0ca45ed832c8c771d5c31d43a7874e101a54fc5bf17ed2a763398a989537181c4af4a9991f22e644fa4a9783262f9a358cbf106d6298436240cb97e21b142a984690d62032c5f14a939fd60f2a548c6250aa11dae3b58bf285a70b4c1648c02951f188c138476b8fa61dac3804a8b8ec61a72261c66909850fb617983ec81a30334067829a818b03140688be294eb23e442a49cf8f1a1e3a313c57b17e90e7e1cf8a751805017e1c789d10a7e2374722404780be189c5f4403f807e011c12c472b9faa13664e78fe709b1046e591904880c3046c3958be480af015c032825880930124030825891eb203447a4a858042007c00c858311a104b6010801f1ba2373c096811b17c626545f248b19f8a22c41e54a759ef629d47be439f9efa3dec1cf8a818a562fb253bcf7b18ee3df21d1c39f0746300a53ac99907462fb23a9c753078529ce4dd83a917dd29be49e8f7c94db0ea45f7454992621522533cbf90d1631f42ae46d197da2a1c31286d08b7b16f45f58bc517e1298e5f28a870b99232e46586b11b1e03cc6dd8db9132a030c6d1837891972f8c6d280c51b1e232a4dfc9bf17c502e605c82a280ab095402a825a94bf3a8475b48a597ce182c4524a5b97c636944654a598c5a227e47d889e8beb17d44b54a57950e2f92468c3f911a1160e1448582897b15d42b040b1896a02c425e4a5197d21dec5a2864519721c5a524c9c1138a0a7a522c3a90b3e161a51fc2c318660aea259c4b317c917fe31187990bfe055a2fdc7990bf5118e20e8462946302fc060829a945b23ec8164a2b814e0f82514c0a907c10bb649c87d317ea059c1764a178cde0a9250acbf50a4212d2267c4cf161a2fd2508c6c30d820a7a507c093012a1eca505c0ff186204024fcc1550d1923be33488ef053d0f862008c6f07fd0f6e5f783e118460f6a18cc90b06310e364fc8bf280d7029c200403797d201ac5f68be9009e14a41c68037092d28260538be4940f22640a38be6812f225c33986e4812b025404b49fd9272000c15149f98e0232c434749f78006106415149f382ca12d2381c90b0e0527c653f846c93df0a04614827c93db2fa40f88c1b03e527ae0a389e985be0952035c05900d5279e49787da93cb0b9412a498785ee029c13c485385fe0c3235ac7970d2511ae5f1860b08d50dc60538100818b03141b88be4852325840b7829105490fce35a8852841f2fe411883f2840f396472d8207041e0a8a48dc4330d5f029c1fd45bb8e4616ea038c1c900e21aba039c25500e60962474c6250621155e088811318050dde5fc856f0aad017e02f837717d923965fc85750aba157c11483de919703cc1bc89271b71221616582a48c732fbc48d86e886eb18e41ba88e88c732fcc1ba90410f52261c442439d887239145f188e51b4a18e45f4853f12c60e72450c3751196405c7c58f9d1f0a2282187c4391c8e2fa45f38e3111ba0c3c7278e6293c70dd4442478d91961e321e1d01711960f0a26cc8cb09b11d5e21c87568bcf23242f3439791920e5a319c439034618cc76743a191920e823b8c8c90ee10d7e21c835e93c310e41874199834610e40cc42e388720b8a1b0c4391192068c1b04321834610e446483208e7f10e40d1873e8c5710e40d1862a877b068c464843907790e460d1843911920e447cb49df834610e431c46358872068c31a49d5834610e43198ec893a310e40d1839c871f10e40d1838e86f310e40d1837881e710e40d180f28b6f10e40d185b71d451d6e005875a8eb3002c3ac475586ea1d52277c37509dd17e61ba85f88c5b0dd43164791a02e1e423c7d0170f1d0f2e46583ca87af232c7f883d6939f405c80e48fba02e407a352c6a50d520a7a194c8fb06522fba4e6c1670d9d113e5f582f3089d272e1a383fa8063072401881ce939306a40d5829a936313ec62b84fe8c0b14f475d45c597ca048c30c85c48bd72f9c2f58605101a26c24e1c435150e2a0c5f6834907f511ce5a384f2869b0d3423949bf81ce305c07249bd8a42059418649b797ce1c144d8ccb10ba526965fb8529034a13ca4cecbed0c4a2d142e541cd97d60b440e644a797f2167c25349959ba21cac6e7430197de3e942748300931f169c0b4827a931b05543b6825c8e3b2fa445a871c93172fac0d0898985e20b0a4c3d04f20a215ec81b903a914b22943484985a08e24e4824498397d60bcc061868892fb068c21c838f0a7e0e7432b8e4692f3024c04a858881c72f8c0718c2101cd25de046828b04b925d65f482f112e705a40f9496b9ece3e2c4b4cf6f12cf3d447ac44d19f0e3d443a443bb961a13445fa400b88720eec4b48e45119a259c005496986be002a466c8dd1c5d10e66f981551be90dd621c8bf68347068c4728be30c1a0dd2464c8c9119a2fba465cff51fe6232c53a8be292cf0c3c171486990d22fba35cc6b90c3e1fd24b1c6571c61)) (q (ReplayFast.packedGroup 6 0xb6a266c54709992d9655f8f9a96c72d3473e4b61969a39e25afcabf1f392d7653888588bc318842e544478bc2111c23a4b5b97f2157c632868a96b3280402b46f197ea1dec58586f096af0bbc142409b813604021c8c1530ae2124a1b0cb4d157e03141b0874d14ee0e420ddcbef17e623e40dd829f021205ec3f141bb837607042c24b53962220f23a0c167130d13065fc830904520fba117c007180502ee3a0834901862fc406482b505720adc35e822f17f20fc45338bf70a16166c28f84c101762fba3a0c2b9056a030c5f28bf117da2a1c5fc8bf70b36130438d8bef075a2b5a26dc74106c909c65438ad6845f2f94440888917ee153c27e84f717da08bc290836b150e2fa4312827089832fe42cd83a9154d12162bb848d11f21a3a05dc5770f62059c4e684c1090a2d4c5f940b989b60a92031c0bb00f60a8a01ac063006a02e25aac43100112d4e58688f913f109c60c3827096a323e4581414182821b3a53bcf6514ee3d9a3accb4d1cfa1d6220dcea70ba90a862208c9908350a76150829d05452d3e1128aa8829305243e14b4d9cde087c73846059d323a9430249a39ef6268c7be4b4b80660a8a523ca53148e144a5a4ca2d207d24ce4998935053d12de5fc859f096d2c265f98b090d1d2d1e5f582f301a21a223fec1970ff92d0e3a285e68b570a6c2d183ef0b552cfe35589350bfd2cf65f68b45120624d431183ea96772fcc584838c9673240c1f54b3382660faa04fc59f013d2cc6742853d1d1a297a595c2f303260b5406185b9058d234e2b888d2871f03145f28dbb124e0e3a592c50b09f12c8e2cf864694b724ac1b5884717d9192e0628be51b7226541c74379818a0de452d40c59b1a363c32580c517c92b867478ea115c113862cf84e0958f029c5634b1f90323dca58ecbef14e219cc2ef43778ade0ddc632855e91a72fcc28488d296370d6c1ec8686962f025412a4b158b3e0ea42ba8460814b02941fd4b11906620d414f46e997de177c66a86e886f30de407989951b752c3e300893114d2257a433cbf70b72219a581cbef14c2144a580c5b917d51ae649886b895ff06843fd48ef97de18e4477858a93e72fd41a489f28de3131c66586f0860b2fac1678beb044a0c12442c4191476221257ec62315f91abe2d386ae95fb1aac400491b8692169c48d4ab386ca3adc7664a6b87f631e41fe40e397c6038c0748a6b12f10e0e40b864486cb23ec1b2431391f61d7c75383131d761dc4768877f0706137c40c87851ee6273c7c487931f3a2acc4f145e791f6179a57dc8fb07051dbe47d876e95f323ec189436191f60d82190c8fb06410e4647d839095ef07743224885910a0a8a3d4d03517ea0eac81f83750f5240a44f190250af6413a579c5650ad60242138cbed150e09c2578cbeb044a0b4455542dd8ad60b721d6c3ad13762fba574c50909f500f60b484c0807700ec01e83fa913f2f8c538860b0dc91e067ac8f750bea1dcc7ce87811f621e147e289cf1fb21e4c549889f13c517d67ba85f495cf08ac1db80a301012b963208fb893b7110c1b1860910e927660d789db13b20a4237fc61f157916862d0859d0dfd22ae5f5898b186622aa56cc9dd19b22b62547cbe9126a2a3a417ce59105e396a571cbe90c4a22d42ee4ae18a7a3ada267c3bb099d27764ee89db0d192b7e49a86230b952b664ee89db0b091bce5fa86f319b21bfa56bcbf114c224ac2a94ad395062b4a3b2cf7b1efa034c3b24ad597ee22a4628852e95a72fc448f829f12621b12568c705159f326c3494acd97e229845624acb9122226c602442388462fba4fec80b101e10f2267c4cf13f925565fa89550a3e01bc25f4ac98a3e130250bc6830b99108e50b8422950b0234542472397de286c3914ac785e609e24aac95517e928565fa816914292b165f88a7f09d52b0e14682871805164e7bd85931ef91d0e5fa853108a91cf639e874309cd23ee76d82e11db10b8e47d82e31582393a171c2e31ccd2b0672c8e5b1c8e316c7224abf9f263e441d685c917dd2af63548800864b1a9c1924abb97e61db447c88298d1a33642c247378fa620a415247318e621cdc15246a38d4613ca55cc2191399216e62e82528e032f9c02282df03a111565fa859d08a91ade49885fc849b09342ae46b397f20f7c42d4677832e2472186cbf30e02330c34c41ff97d2062418641fb8d661adc14f409183fe07ec60140578cd219da024c2a30b06024401fc04900ae00fc05e4ab39f62413c7e2903f1fb22a4c5164ab19c6218ec5f38e631cca2374276ce450c6d11a65f584ed08d111e623c8bea8ff7085c3fd4aaf9faa3f5c3208fb90e9d28965f582d10b460af2240ca250901016e5f388090ece1a4a023c04700b62f92556c09304a91c8e47b86388b672f8c33787230b652aae5f582bd186e0b0a554cbf90ae2299a3afc75f1d323a92553c5b90e35067e376819f0dc92a861688a9d844a0b1a4d5c231130514ee5f48b450a751e465f28db90c9603ca3c7cf7b13563df23c6c78d0f210f5e1eb8790872f0f5c3c7436586ca0e5a1afc35f1ccd23ee1718e688f2323ec3c843ab91f640ba1d0c3a111920eac7b148ad87423d7a40cc3a11eb90f2e7f683ca8d7f13a45f78573103a206429146a389722fda299c0c50d462f92117c53317da2d3411742e5818a1afc5f242e185c2) (ReplayFast.packedGroup 6 0x133c824476f9cb2205c72d419b846e066a1d0c76f07412be657c83a08ee31dbc3b8438b95f21dc216dc2db07151e0e5af878296572d7c7d94b1596be3ec21afc35f16c50b8e1718b6295f73b4c57d4afd9cca2d822d5c2230b552a3e5478bec95cf30045fc499b94d2266a553caa717f12b7e10c8bb48d2f1a5c5f346ab8d562f8a21cc43917e123fe47f8bf888f30b9423c4ad984622caa1bbc37717f126ae58a8bf891a724c457e44858a161212270c4e117f1234656c8bf28dff1e9437f48a991522fda26bc50b0a12135c241483f95be2fb23b5c9ab17d51d16092876a8bb7007c468436d86d60db22b4c56917e10d765ae8bee86af234c5f940bf817e2b9a1aac83f17d10c060238356821f011c1aa407582aa0d72032c5db0601018e03280628087010c08781fd009601d22f3c7450bcd2dfe7688ecd15f62ea22fec619062104c630a85fc825f08746e88dcf026204bc5618b7e9193232482442a197c615fc3e9866f0541078e5f282ff014e078c59149d593aa179a58ccf731f112c4e44e88930995026e5f2806101351ea63d485228e7b3adc26d457da08e412458c904909ce1cf4589857c8c673a64570452388421f4c29182a48b7704cc2a8412397ca048c2dd43658c660d9204bc09717c530062b783df16b52ffe2b78a6685872fac16782250585130e34184c297fb1e147e289cf1fb22fee5498be1a06a2fd45f990230af622325efca1f0dd52f7629f867897b729fc56f47458e7e14f43a24a038c3e1542062ca930189241634184b28deb27fc50186f28a47241447b86f4845f23ec117852291ab253446a469f839e305c34f430f861e2d82558cab116c12d967c38b6497b3110c3684bd796ba31fc4de411d9ba204746e7472d8a7e1cb472d40a38866028a5eac08f05452e166e7811f17092e5e5af8b9697a70b2c3b24baf975e2f92396ce310e5a2f9a372c6e50bcd112e5f58a3f0896032411c4a0b94162f925c1cb8317c9060e6d18be31c622f9c5f28db9132a017a0a4c1830291282e05382ff14152f461d5903e86b3011c1ac46e5973a1d120a8c1510dc92f3e5f48e4711ba18aa3c8c79106f215346d14bcd9c622f9c5f48e4711ba2eb218acbeb0b460c525e5cf6f176104c66e881311b9d2f2629e8eb6978f3f347e78bc3882e10746014b8b97da3d942958b8a969f2d3c5fc472d8a7e017c3968e589783010c0e84bbf9da22bea4e5c59b05360fbc4e54bbb9cc62d82051c3b701452ee604e841f07f92ed60a389cc9767184c72d40a5876e02925d8cf8516c92ebe17f834a86570cac3e94bad8c6e14fa5d5c22904560a6a5d4c81906ca0f0a5d3c04512b10dae1b58bf0889f2fac061844e8147028c1fd4ba582c6191a5d1c53f1d1d2e860548836869f0d341a74b9f906e02bc2c140c587ae13640624a91916a2a425cec53f0e71176620585d897373dec7be878f134e3012442cfcd1f9e236c4424b978f062282442ca4111092e5639c8b42971b3e145b28fac87373dec1cd8f7c89a313445b247599cb2396c10382af102d16de71889e105c62d8c1bc8ab116c23a4c20d8ed115f620647b987590ebe2be43b8877f09be3ee45f383131142236c5b78f6f040e3d642db8ab297173dbc45045d9880a100419d85d897133b341b24b8786820fea5c2c1211805278e05386588c6b18d42f3488d8f2628b444689e28e3f0bdc4c38c5d014e09ea34bc8090ece1a5a18fc3b5063d193630e871e8bb73ebc7e08aaf0c9a3f520a4c2330291111e2ed84468c6318c414d4b83814e282a5c0c0c305a219d235bc6150d6d2dfe2b382588f7b1a0c3de43619ea20d821c8c39117e523fe2c887538ace15723a6c7490e990ef609d8716852f282c5f241a39d5a0a5c757415d83460ef47dc86410ea501b60ae806c91cf23fc47346518ca62fa415286190ca10bae17582c905852df647c85de96f7077c0e544798d5a1a8423c8be496f32fcc15287d30412178a5b5ce4516d62fa25bbca870d8905460a8844083c7078c07f4b6b93be2daa5bac4210cde162a0bdc17b053d2dce17482c696bb19cc5ae427d8b0609f24c5cbeb042e262a5b8c8db05462dbe7e684191f9d2db61148b6696d714fc4b1805e89a33d9c7ad8f6f09a12466091891896d314d422149f79f9a3f3c46d89f70ae505060ad814095732fcc47b8b08903f1c8c2114817902e207c152460f828e2ae214ecead053a3aba2ddc5bb0b8a1864654860e96cf051c3674b4d827a05c438f4abf855e0a92190c3210e99266e543854291f73f3420b8fce91932c4c58c8c048d571aac30086e48f53266c152478197e226bc53f86c48c9b13a47d1463187de17ba266c64d099915a653289af0871151e2b18569180510e63508a830d890bbe177827e87872afc2a38780818b151c3d4405f969a031402f41a3957e03145a688fb078623240d184390c623f92189cabf0a8e0c4a1bac54706e9228655f854711410e760628b4d073925f65a680c512f9278e2a389e28e9b2afc3a64633818a2d343194783957e1e0a26fcabf09bd06660628198864303145a683208e7f03145a6873e8c5703145a6862a877b2afc5a680c511f60ef24efc0c513bd18d60628b4d0c6927560628b4d13a927460628b4d13a103ce06280f28a7f2d3429f45b7969a03142db475b969a1d6a005cb4d00163a0474b42db8a8e)))) (q (q (ReplayFast.packedGroup 6 0xff437a831282eb36e407986370a7e0f5457d88190786136c3158da502ea2d5a5b6c5bd043a299a4dfcbed1eca24ac61e8553150e2f946dd80f30c6e38c44f08e451c9e2bf45f38ad91d8614ac2cf8fb90a7a087482b8bf50af640d484189ab08ce3e8c8118f51181924764568f728deb0e1c7b343d1843a26ac5fb8be70b7a060c1f18bed043a097c5f48a6111f212e41e88be515061d4c35d88b50dea144c61446f597ea1bd4502877b0cf610823a9c21d05be23e45f58305062e064c06480c70c6230a40a38b6d141e098412e43e397662f7a1e8c21d04be060c5fb84b90b7a2f9c6168bb317da31d461c891d18522db45a8816b0de90efe5e9859285bb0b7c72c8e5b036a25dc309425f97ce16f45fb8a610306147c5f6892b187a0f8c4df859d0a3a145456b8435150e2f94053825f07520efc535806b068e0f3c2088561046628c41e882e70a1a0b7212fcbf70a3e2fb40c18be70b7a29844df885906ba145428e8b9907c6025412f461d87de272c050c2350141103630e83ea84bf29844958c3d15ae2a1c5f280a7086a23e416f821d099e02fc20689cb029a0a24060804104be1d4c0714c3d97d6064c16a8ad914ae11a21f1cbf70b7a0f8a5efcbeb03260b5423482e5159926fe5fb851f17da060c47c85bd17ce0b7c10e83e31852283c2d7840d91f208746148a0f09121f8c5a88a61125630cc26782df0b3a2b5c21a8a8717ca029c05f833f13960fe40cb80c10082041c07480270db619ba1f1cbe714c2147c5f6892b176630ca1e8cb9911f227d44de809507a226fc1f1840d0aad279e252829e91a7132c6028b2f0d3522e63ff88b88ea715b43a9466f89ae13da24fc18f16cd0dce3ee89e7053d0b0e3378bde83072f8c2de818306ba0ea4402418383062f8c1618a611fc21ab471889e11c8a393c6d183790c6e2bf45fb8be90b7a127c5fa9035187a2ddc5628be51f721f44295821d13563e8c2cf8467204614f42bd908320ae2f9c4128c2918722d5c1da87e318ea19a47b287ff11a60a7c1568c2306e530f65fb8be3058608744d585bd0b3e127c5fa8be717da31d45ab4c3b875201aa5abc8f90aba30a45a887e30cd230e427b860f0fba2d5a61cc197031e1cd261acbe316260a825abc50b090a2c2c4ec460f8a1617c224fc18317c60b0c5308553086a1ab471889e11c8a393c6d183790c6e2bf45fb88f90b7a2f9c28f85150a3a2fb42958b77158a2f947dc859b06120ea410e88ff014e30a453385130a6a15b424f84cf16ae40dc25784b107fa105c3078c0296af1274811853d043a166c18483a91f460ed428f8bed16ee2f947b290831fc2415c5f383f1032e308c1b9460f95862d5a267c18f0c1d0dce7a88372893f411c824849f1772133a161cbf712562fb428f8183097216f45f188f917ce0b0c0ba87b3091315d4244417597d22fd44958bed125e24c41b58a6111f219bc33487ff0fba0a7c156877d02ea08740cb873489130ea42444c31843a1aca5fecb2b0f062ff25fdc9cf17f517167ad8f511769159626f8b1517f905d643084f70a161a3c3e9860712ae052c0ba871685870874614418397ce2fdc53085bd03060dac63a8c3317d9060e5fb85bd186238c44f082e3001639147278da306f218dc57e8e930ebe3b147a8838b1fc22f9c5f5819320ae2f8c5308e85060a0b0c74682e5186e3a9c2ea8be51b72060c5df899507aa20645c48f591eea17d43b987830aca24c44958bed1ece147c2e245658d8a15a45438fb917da3d9c28f88671ede408c29e856516563f143c587b7139e2a4c5f0908280d7167c0354c33860a30b452bc2e514ad30c65f1835d17d60ea41074c2f853e1f743b18584985b2fac0c98305186e0b0a5bbc6a116ed17165f38beb10ce408c7628e3113c2391472783790c6e2bf41ea8b891eb23dbc1718e931d0a3a3475385d5177e2064005875f07163dd43b985f50f060c140c982c3186e2f944ca8db905ee0b941128fe120ae2fa427b850b185a30a45fa8be511f22a0c34085c50fa61a3c3ee89ab185530b67dc853d0aca2cac7e2878b0f6e273c5498be1210530ae33487e2985315dc5334c2785ca034452bca570d89309611284a2974b167c1198ba48d3b2fb44878a7f094a20fc14f43c78eba1a721dfc3bf078e1002611c2cf18390dce7618c0c85b70b6c1b940a58b3e0292610cc0f1f8930760688666981b38c44f082e31d0a3a447468ea70baa2efc40c8f7300161d7c3b8877f09be2f9c45083131ede236c5b78f59040e3032251c3a90945306e29e8e3113c20b8c7428e911d323a9475d8e4f17ce2efc57d8ec316620b3c57e863701e6232c33a8db89833166c26083f0902b2d3415247319ba21cc46e74813902620546024c1797c629c43008096962f15dc58b4c1589561c6a1e8c56b07a1304e079863698233dcc607cf89162930365c4853f07a926265f581851311302e2ba809304b11d4e2b385568b1b16343a94c09830a0b0a5d9cbb317e1301e7a88bb4923b247405f8630979312946034bb394fe2b5a2b2ce4517d238c45f38bb1176a268c1cd8bb287ab3a14746867917910f465f183d107aa15942ab89be980f1f3c5084c019f8e3f62105ce590416396a5dac62f17622d942958f670e912ece3ac862b16852ea6742862b0a7a2d0a5b1ca6116062d8665386ea96bf2ecc72c4b5da08e) (q (ReplayFast.packedGroup 6 0x1254256426786d624ac4548bec840f2fbc4dc87ea840b24243ed408b801a0f7c04586c68407396472d820717ce195c5f48205040501ee133826101fd01be03d806f04f501c64158071169531a620084350b95250e5f382df1285013e0fe804f0a892a365f6890f151a172a4c1cbeb05a2085c4c14b959d0a3a6429e8b948a7f0de43ab8e4f177618dc29f83d51d0a18ac29e84da98cf27245c046098c1226da0f8c1f117e531962cd834901461982631cb3712b1317e219833698b719a444f49e982a627a25d9c9af176523de5f988f7167507560ea86f298ab137c3c24c53843a20da2c2cbf30ec22a942c24c4f96822b2a624c013002e2e12622c67705352e7e3b0854884e309c45f8422d97e22fe45ab822d188a2aa45338bf30aee15d40b6882507720ed41db8b9f0cc22db43e18b3702aa2d4446887e2988b08ac1e08229134a18c25aacbdf025d2aee5f889af15062e5a2e2cbb10b8a0e6c069829d168529d64d78b8f143a2d4232dc2ff0cb510ee2cc843b0011216e47a88068e0b2fc41b58a610aa51696170885a895b2b2c38241eb943a07aa1aaca7114e909ce28584fe83e32e64139416597e61f4c34c8ab9095901f60b2835500fa07c2139cbf3166e2aea134c5a516a900fe2c1803f0545096e134827304b5310e538860b090508b61168bf88407080c15141eb9432108430481ea90b7216c4f2430792620c1a5bfc77116fd310665787d8987f0bfc22c4ae983122ba2235cbe30ce611aa61ec54905212d86271842116c12db60d28b6c97930bfc5e447f384521fca61cc31b186723345dd4c2197ca016417f8b82889b044c2264c17a0ae18b20f5c1eb0ba50e561c48395125626644b0411b8236411a360c6c30d820dca42ac54910a908b61168bf098232b2c2e9403f811a00fa2cbc597180530365fa859b12b92f7e66a89b902121524183422d845a17245ab8824960b08742cf846086572c14583832a963b2ec43c38fad139e3f1c58e493990322282232c59716a908b62948bdf06d62d5c1e08aa908ca08b21e0c22904561982116c22d14c20ca41e08a67155215dc5f98b030fc614d409787670d1a234449c840885070874533873502c604fc124828297bf14a410e8b5709e626940ce873497a72e6461743c187a60f043454bc98b3a05a413c4bc58ece1a3201ec59d00792e7e41283b717092e5e53085490d89297e7468a5f17110c6e31d8bbb06362bf2550c5b901862a824f9cbf50b3627ca5c1cbe508662e0a5c2c529134a13cc5b6c19d05352a860d082f915412d5e5e28bf085032e643b18a8b0ce6225c0b583f70501185e75b8afa87d7185c1f549ad90323042062cf73018922867b9877309be3d647b788a1167a0f0c7bd8f7d059626b42b94b3d9ee61dcc26f8f5907863dbc46d876511411c965f186070e4a1bb2062cfb901891aa65f186a9182d218e7e08f5b10c51aae5f18a710d5512e625c8bf6871f2f8c6d2838e963b2fd45f9857b204640d44508be11f722a4c3208fd895ef334c58e4ae19f121e0a062cbed1ea214ac7ac8f890f062e2a032cf51176a17d459580651f8a1edc0624abd9736001c1cf4a578a16256647c8958941f219c5f6440d881a2fb2489c0c31225280e15681088d571aac08445f597da3d94295874c883b3dcc7b785f4845f3f3c20e822e8beb17d45cb48f198423f62211c8f108450c8e210881d064523c64788638937f088451248c197d60b3c1108aaa90df2304531486d97e2030c52b48639ede2e32396cbe51b721cb2083c09d020d1f465f88a6508f21e023a9cbe700962fcc2848390881b110c2064103804e00ac081473f8aee2d6a37ad08316b615c45f046b7970a374232ccbed151a21ba1b2ce9906c90f8e31281868627188c55e42418d1a090457b412f8a6a0a44289404b80962fc2091c1190245012e1898bf7025e14a45f6892b17ce29842de8c33043a097c10e8bb315ae10d4543859f17ca0bfc0538b8300a2012c1f78b9e87a30ea442f43cb965e2c14347439d80ca0f2a189cbe317ee04bc2948bed12562f9c0c48a610b7a2ddc23c86c5086a167c5f38be30a522fb4495852117ea08744d58be5014e2d5c12f873505bb00ac32c425f828e04fa0c1c3cf0ac105d65f488b5140504be0978bf704be415c0c18a610b7a38c45f38fe102ea2fb449583e3187a154c7dc8435150e167c5f28dbb124e2b6476182dd075201ac1e7855e85bb2784171800b1c8a393c079863715fa3a4c3af908317d22fd45f68bc9094a1f442958f65173215ec7d1835d0fd6210c6d2839d0ffe0a7c35b8e990c0a2b845df8b89074222b43bf8f7309be3e2458a8fc50f160b74467873f08ce40d481188a1139e3dbc5f08f5b15262d0c7ec886d0ae50b765f68443167a0a920bacbe70b7a2fdc12f812f17ea08744d58a6111f22d8c42c8863043a30e42a788610a162342097c3d117ce060c5fb825f1c8a29842de8e311fc226fc5f385bd17ee060c1e887531fc2097c5b685770ada2f9c16f821d11f2283c2d785250a2e04bc53089ab0a6a1f8c5a8859f08ce408c7d1908318ea3ee471889e105c6002c7428e910ebe14f482b8bf50af640d47228e4f17d212e461c854f0a160b744688f5117760554746897704ba3a9c2ea8765050e2b0c3b88bc311f610b40ba859f1f7238c44f082e300162f9c56c80a71d86) (ReplayFast.packedGroup 6 0x14ac07c84e680cb01944698aa880cb2f8c2ea8bf1176e24ac538855303b6224c23a887310f225bc4b2896d0d5a25444c9899717f22fcc61a8b8f0496077c5fc82ad08a206dc0328b63098d077e1b98669091223520edcbf10cca25444a48993132e24ac5f186ad14e2313426986ed053e275c5f981db05821d741358b8f03bd1b1e5f8892b17c629c42a989711eca25bc82b8da306f21d5c171800b0d5a11744a880971d0a3a443af8f510a16265c8418bf915363f8429586c701f203f427346c797c62fc458385d5176e224c23a8bf913ae2fcc5c787dd0cd2122446a44e7854e0c4c4008be917fa1fe444488790f9a18145f38bcd1d86067c3b88bbf03120f54273877f09fa31445c48753206a020c0628bab0d8e408a583cbe314e2254426987dd17e6275e5fc859f16ae119a22ec45d17f2087436348d3843a2fe2363cb57155111765f988f913262f8c2ea8bf10d5a265c5db8c350d8e1a3c2bb8b5708ba299a363cbf313262f8c2ea8bf10d5a265c5db8c3516ae1b1c5f8892b14e22fe42e4855312de2fcc1d483b5076e23e410e8c290d1a27e43d985350cd2110c3ee8209054e1f5452846c796ae20922eacbbd17e1117610e8bf8861b2f9c3fc869085831f3c5f186ad14e21b1c0cf8c49053d092e5c78b070619077e5f88bbd11a5076e5f887cf17c61ab45978b3514e21b1c22e82c1033e313414f87d30eba1de462486c9171e275c125854b0aa50196032892b17e101965ab89a51eca14ac62c88f917ee069482b8da306f21d5c171800b17c629c462f8be71562135c7498c5109ee13f43af80250056072c7a888c917e23f8454d81fd03b6077c35690831f7222145e680971d1e0f5475385d515f61dc440c877f1ee63e243c18785153a3b0c5c48f59172a019254ec2cf1539317e62c8be314e2318a62ccb5717e6087455449a597ee0da44d24c5197ee148427e4c4988861f4c33d4c3f845a2f9a4b9cbe90c4a2d1422841f785fe01640fb459797d214844b9458f8b1e165a617cbf506921ec25b5c233046a19824bec37916d5017e4be805f17cd12661a4849897b72f6c5f6473182520494493873117c9309e30588990ddd309614f861f106127c62a48bf08f5727c45f645878b7a161a1afc35f1cb20b8c4f08e311c5e316472d418b97d22f9c0c587aa8a1f142c287435397c601141a9428190660a025aacb5517dd07ae0f58be691a7234c5f946f58dea2fe2207c549081d053607d814c88472fbc538842296c32d845f74c23985e2fca60ccc2717e1274610b8c228c6727443194b9793a231ba03ec07d17d117162e28bec970b2e5c5f8440d823210325bbcb8517ed2d8e60c8bf896a3226464344fb987e2fa2115c4fb17ed022e115808a840b2a8c102470395461c0a5a6cc5f17d92d066248bf6960b2c145fc458d8b1a2fe2189c7a5062529d65bb8bf0917f30945fc44a389462fe21e5c3cb17e5135645f8bf284bf086412f42c385862fba1d8cb5117dd02f65fc84d50e3502261d88088811f023c05e45ef876a17ba4d9ca7517dd19de1b486768f7b26cc3de49e398e62ff218dc31b1561007600e8019040512d6011801f040512662d383fc83c305ac0f087168133026425a439393c62f92070c04501c10e265b18bee8063126401881ce805f0e4c01783888e3b2fdc2798c5109fd071e0e38be68cf71d7418642d98aee1f8a13ec899014105c65a082d881632fa45f288b517ca2fa430c867b01522f9410e8003062205c438e8b4d082a05ac25c8bf50b3a02c413e4c4b96da140a185c76706152dae5b58ad294fb27242794a2386d631e20e0c1c103120dac29484f2838324ac5f6417b838205ea16bca2314fa0b5a25dcbf5097e312c25d4c8785c2262a626c951088625340cf490183122f9a018c031120107b662681ec8cdb2cdc5f38bf70ffa31e2220c8970dda1104303866d0fa52ff65fe8ab08bd72f9c44c87970bd502865f3879700b5022604480a0990b2d5c2df8bea990713fc4d88c8196ae2faa63fc4e91fb113e60c484f898f7005c00883ef0b3e0fea63cc50b09ed31de2bb8b5a98e72eec32b8ab097b3064c3d38bea975b2fb44958bd895a739145f48be71c5e195c5d64aad8cc214ba2abc5150a3a155a517c2d10aea08945564a27944e28bc60248ed81fa03e407d8ad317e11c0e476870287ff0d3448783fe92ab2fd41a4895498e32fd45a286f298df18cc5c44401886a29fc2004c6d845a2b5c5f6446f94fe11ba635cfd709b131161168bec95d3025403949ed817e04320afcbe90f820a8c0af89ec821b1984622410797ca043408344fb8a522ba212bc50b09f5013e5f481890a52013a0a6c77d117100fe16f8583007e053412b4c3997f216f45ad465b97d214a402c865a93b724ac4ed4a0f9256283a5fec75717d2391c7278c389767007c00c809d081610025c5cbe30ce62994220440f853e247c3fa40bd881e027408680bc8c670de43ab8e4f177618ca357c3470d5d0cd65f3879706692d2e3058b370fad2b3e8118bfc95372ecc5f849e98a16072a117c22f1f99275628284f891771d8c45d40c59eca22b406247278e4e1bb2464c997153522a674c89d490572324823469f8d3e2f9a3f5cfb917151f6e04389e88d8f2f8c53884d28beb2fdc29084fc895b3d442fa427b97ce12543cb827b15962b3a13dcbe70f2e))) (q (q (ReplayFast.packedGroup 6 0xee4065445d85720f461e88bf888a32fe41078c7d01790f1e5f880bd0e362fbc4dd8ad6816302c439a433d85062fe2058c1630f8606d40f94009856a0ae400480b1019e2fe427d873485db186c228417382e61b4a058c2ab05620ad415b82b900122f945f88a8314b625445fc8bef0b3e02f2004c2ed17c6030c004894905720ad435e8bf117ca2a0c5fc8bf3111202c45f8825f13562fc45f78a6111f21084614851285db2fe4004894905720adc15a82ed019e0cf42cf80bc85db0ae45fc82b505da167c05e42ed92922fcc00486bd17d22f9445a812305720ad41768bf0867b2fc45f78a65135e2fcc54d88f917da134c39a8c29055a1f8c09786690a910bb65f78be5150626bc34082a518521c8a12fc9af04be2fba12dcb67028e096a12fc9c710bd0716382852e83332fc45348ac480ab01545f3400985720adc15a82b1055600245f180c3033207120eac12502322fcc17689f9139907162798be517f22fc4541836b12a22fbc2cf80bc833306645f6800917c6030c5f2894917e60ae415b82b517ee153c294851f0a162fa45fa88b51616222419e8209038a23e4614868c838b2fe45f7859f0179066615c82b517f22a6c5f7859f0179002600481990aee0ae415a8bf90d160ea454d8bee833307140cc8bf0838b0ad415c812117de2fe400482b717e224ac3e8419983aa00245fa890f12922fcc58582b9056e0ad45fc8199168a1dec37885a1154a02f449987d117dd06660cc8bf9001207545fa894917e62c2c15c82b7056a1af412f8bf9121e2c2c0e2875d12661f445f780bd0d661684015847284bf097c1e3877912661f443598bee878f2fe45fa890f17e60f1c1b587d117de02f42d485a10df2139c3ee860114d222242628156878f2fe44878bf318f211cc34c85a1154a02f449987d117dd097e5f982a700561f7463c869883ab00245fa890f12922fcc15c82b7056a1af45f88a7f138a097c1e3819910f607540e286f308e600ac35886b317dd0f1e5fa877b18e107565f8800917ee2fa415c82b705620aac53f89c504be07540e08a69019507564e2800914fe2fe44a48bf305720adc35e81d517f20ae415a859f017907565f78bf5121e1f443588a23111211cc0ea869284bf271407c810512922fcc15c82b50d7a16a405e8bef14ca23bc4438b5883332fe40048bf5121e2fdc5f4894917e60ae415b82b50d7a0ab43e18155140e2fc40cc82b517f20ae42cf80bc83332fbc3e88a65135e0dac51181c1126a24cc443888911de11cc02b869314020752004c00917ed04865fc859d0179047e39a80ef82c61fc2066c779078d002615c8bf9056a00242cf80bc801325245f9811f1d0a420c7f08bed17de25245f9811f0012252415c82b71b761172004ce9917da2fbc0778da3001203cc3ab819913c62cc45f786411f462fb44a482b9056e0484066845d17c904865f6853d17e6097c25c852f09862ab208fcbef17320d7447c8af681df252415c82b701862f9422e400985720adc2a7850b12922fcc15a82b11ba2373c4ca8be5019a03bc090811f04be2fa45fc88ff04fa1654292800884fb09f45f344c386d62b7c1aa8be684bf1f34116825f17cd12e63ad80f30eae0b8c748875f1d4a3aec57d83a120ae3d9c095812520462fcc5f48e4512fa1dbc39c84db115a3dcc3b9896b09be2c543c389cf17c22a4c7ec8fc71f5a134431a8e3111321d9c3cb8809169511765f889af0a9e142c095812502322fcc2b488871112220443d836b09e6211c29784b9067a2fa45fa85dd16f2187c02d84c308b9131e100882717cd0e6e14f8549098d034e3b38b4a8093034c1cd8048801316640044b0797da3d9c3b2877e95c72fb47b3876516311a6e3478cb30d351f5e3b687d6957f289c7e7453f91ba14fa4ebcac304fd26a64758b1093272f9c3fc88a5966e1db4452496597fe2fe24a6c94f129a1a424a8cbf114c226bc06540558c161a42018c0550061252615c82b51551245e25c871c92232cdc34648b797ce225448b481595c62052438c0a9014e21be5f288b50d7621ba309c0f901f624cc53f85ca8347396c72c8ead1d5e068c4388612889b1c7445b84f28623330c4ad4173830e0c440b982a4884f1db418640b387b610bc213844d07ba02cc5ea44fb82c62c8a14ac5cb052a1b5a0d2cbe9034a014427d48e18a6a144c51c82a488132fd428f840891ab0ea42058406869722d417b834a91a72fac2dc8c2c8aab166c2aa48b9853e05540a988b9154a2fca40ecbe50d762a1c0c348018c06318a125c0f90a92092a38bc36b049518565f4880d0c2a1c5a3facbe90c32203420a4171935220740b847cd97ee19844234037806e2fb23c8c04700a601443d58be88f170b8c1af89e10eae39143c88e2e8ddb2fdc33084f283eb2fa40f98c1f03e91b1e4708abf040511be2378bec8ccb087c18e44f98d1e0e3428584f917cd139e28584b909f9134e285854e898f292438144758a1217d222ec7dd12222fca228c9970889113e53089588583408c7e3878b18fe2fea135c4e91fa9092e3cf87f483bf2fac4c18c57089d076e1a48433080d06de5fc85b9169d01965ab8bf100ca26ec41240658d8e11740328bf10d8e19944958be314e2154c4b88f6512de415c6d183790eae0b8c00586ad08ba254404b8e851d221d7c7a8850b132e420c5fc8a9b1fc2) (ReplayFast.packedGroup 6 0x2fcc2a78bf70a16017453482b514ce15dc158836b06ce1bfc068805d05560ac41b586ff057200ec5fa8bf112922fcc24288f907a22fba242c2b505720cf42288bee81a3034447c83d117dd03460b7868f0fa616845f785351406034219ec94917e61f745528a69056a0ae45338577021219a41e8858885630f0c5f88a871ece29ec54482b9056e00ec5fa894917e6153c5fb850b20ae01747a882b514ce15dc4658fe109e6211c292851705622fd422880b085630f445f788f9176e17c41588aa50fba042461542b192922fcc00482b907a22fbc47c875705c6002c7228e4f13c63a4c3af86050ee23e8c5fc82b514ce159c07a857721062fd48118fb9090a0f2c265822f000e0e7c3bf84df0f0a273c5f08a931fb23f1458a8f891ee6206457d8e9916610aae5f482b105722fdc4d2833c838f15dc53340b197e62fbc1ae8c2911f226d42f885e480bb00ec5fa894917e60adc15a82ab05620ae45f180c917e22fdc53385770d7a2f9c3bb8bef01621ddc35e82b5057200241e18be317e2030c5f28a871ece3f840648da5007640d45fa89491f720adc155805d0eee2fbc15a82b914ce15dc5f8803b17ea25245f982b7094a0ee42a7850b040e15243bc405d97de2fcc2bd902320ae3d4447c83b917de29847d18a670aee25e41bc8ab10eae0b8c7498e850c0a002c3af87711c622f9c8418735023e14f402e8e450c6e306c74c872d10321ce459884da81632fa429481c109a623e4530861b174e055405881c68ef323e453084d5025d1dde15c83d08d7b0ae41e882b9056e153c28582b514ce15dc5f883c300762fd44a48bf317de293c5218a4d11f22c0c30d85350ece0a422ecc97d0e71168e2cf83a90bb10756449889d180903460688be512922fcc47c868f15720f0c35e85a317e22f8c0ea8a7b15122c4a0eacbe317e629c447c87df0e4a089c152403b801202ec1a483c3086a0adc4a482b505722fe453384730b3615dc5f8803b149a293c5fb851f0a9e142c5f18bef14ca166c5f988f90dda07540974773802e00441f844b597e609cc38e88bd0c3510a637987c488172afc7e6440597da04cc30943dd8ae215721edc7730eee29dc7b940b3896a00745f780930752102c1ee83db016610a42c78bb308091d764748be48e470a6c1f78b868df32fdc29486ec8de710cc053834118f51bc61bc86368ddf0f0456a4405880a080a369c0270f891b1e5f4816910a51a8e5f7810906b91a6e084804a8d33080440343119192265c30383108aff29240cc423f869a24240518bec847b08f411f81c8888315fc22044ed81e613b2202c0ab016a1012349ce4f17751a2e10081d08c6b042456b462b8d362fca30dc82917e50846108881117cd17fe5f789af0a2515565fa853113e512864c48e450c55117e26180a702ce272a164cea51d750ace5908b27180903de5fc8beb17ee16e41e880f684a32fb47b2852b1795093e5fc8231024103de5fc8bf517ee2fac2dc80f7035206ac15983f081ef117c07b8bf9044a2faa07bcbef17e229845fb8bf50a3e2fb44958bf917d616e42aa83b5075a30640078f5101ed08de5f882e5135e2b3207bcbf917d62fdc2dc8bf5046e2fc42aa83ad11960b947f0851f17da3e8c5f787810d8a3ee45438be517f22fac5fb85b917ea08dc5338aab01ee005c3c5800b0a4239143ab8e4f13c63a4c3af851d0a2a415c81b90831d8a2aa4128824f11820b2481186cf15a62f1c30284a107aa411c5bf445f97d62fe41128bf917d62fdc2dc8bf509e62fc45f78a6105ca13f4285802b06d615541f883ad055a1b1430d886d150e2f945558c3705c218d45f1889f0c1617fc334845e8c6b0c5c5f3461b985e2fb22fece591cb6206c4108c048bcb2fcc1038c228b531e5c42d45a194ce15d45fc4599905e1b1a27dc11709f5032e5f482b90562032c5f180c917f22fdc141456594ca14fe33986ee8197032c15c820e81972fe41d48bf117de0eb429f82b105562fe45f883ad056e0ae41d48bef14ca032c1b58be9108d14fe56b8bec89f7046448c44db89b62cf2262ce4717d22f9c718853e8987167c56344bd8b3612f222ec55517f10f0e15a82b917f20f0c5f6820f18fa0f1a1e1c2b907a20ae415b854f056a002453380f50aee420c7a88bf70a16415c22e8e4506be002c7dc894920462fcc15882ab17de3e8c1e1850507ce2fd4261854f0a162fcc5f788f90b0a2fa43cb8bf114c22f7c3f183b10e0a220446886a30ece1f2411d85e512ad130e1dc870509e614945f88fe115ae232c53087e307622ac4065809511a23a4c498892f02aa22ec3af825d0c0a1dc460d85af05160a1c40c8b0715c62f1c2b243c397e22f9c4a48bf311f20ad415c8a670aee2fe415b854f0a1611744658a6115a60c1c1e183ad021215542c28bf4878711745f48be70cae391471789e11c9e2eec15c82b70a9e0ad453380f51ea2415c5fb8949038a1c145fa84f303e2145c2928e8507aa0f0a1f3cbf90aaa17240e243c397d22f9c32b8e451c5e27847278bbb06be3a4c3028afb103214f4005875f0ee23a644a48bf317ea15ec81a80091f72408c15c82b505622fe484183d1104a167c7d18bf11fc2232c569873909b60f0c7e688fb07ce275a25cc0bd17dd11ce5fc859b01790cae5f287d3065617f222ecbf105720adc15a82b1055611745f78a6114b6)) (q (ReplayFast.packedGroup 6 0x1d5a31bcbf103420b442dc8aa10ff62f9454383c285933a6429e82c88bcb08b448045d397d21e8c5f488b512e516ee6e8873b1b9d10ae5688be681cb2f8c21580e48117004c04545b18f2e1e9c4308be68b5b25044a985528127024c2ba822913d5169638e8be6887b00540068bab0fb510965f88425087a154a26bc70109ae1a7a298c751155d127e5f28059175d07b65f4853102d2127c17f805903d905665cc8b7c8287050c0ac86ce8b432fc454185528927174c0aa850b09251586657838484d73e945f7875104d503160628b570b7e2faa0cfcbe30c16067a2a6c5bd1489150e113812e8a2f29cc5fc44f585ca1ab415d44eb97d20a7c2a487ff0b76113a272cbf70b7229f226dc5750b7a1582268c5b918cd12f65d88b6514ee1d22253cbf7035614ba24fcbe900b214c4363448595aa2fd21a1cbf506861d0a240c22d17d110de5fb818918a11076585867a86eb408c8148b5706e90f965f88a8709d50cf62dc833c82bf016424b401f8312008c00f801b0a42057a1eac2df0b5d0eb64828be4812f2f8c3568096867b0894157431d97e61d8c3f4430d97ce03f407c8b370c060c3218dc5bf05b50afe7e68a371f9d0abe1d484bc8533415c5fc821d087e1bd2137cbf916ae0874090426d87b63d4440c404984da2d5c5fc821d17ee01240c781970e69075e2688fac839f15c458241c58a2e2752024c1cf1b460de43ab82e3001602bc749875f0c0a3a64136889716620b841378ec317f2087444e8893053207140248bf90b3e09b45fc821d05320f1a024c1d717f22fb4430902317e6415c57d83a1171222b41ed8f671ee625ac3c18fe117e208748418f511eb23dbc0248fb9135619044d98fa3177a2c545cd8b1c83af26ac5f7404997123d647b78bf517e615ec811903515f60e8445683db210601247e68fcf11b629041df841c80932fd45f9857b204640d457d83a1171222b41ed8bf9043a420c5bf8acf1f462ec42ba85b1009107165f88bf9043a167421f83dd14e604842ae8bf317de15dc5328553038a075c1b58bed0db219ba14ccfe117e202bc0e78da306f21d5c1718e930c0a3a64136889716622bec170826f1d862e24456800b0ebe0e8444e8893150e2a2453d8a8317f2087455490231ece26ac7d18fb917de2fb4841905705322fd481a882b1ea2228214cc4cf18ca2b52137cbf9043a0bcc0c982c717e20f0c01d892284db2fe41708beb04622fdc0c985b9155508862ce85ac839f073c5f5822116ae2fe410e8a6684432fe410e86dd0aee15c42ba8bf316ae075e5f883b90fc5055e5f781570ea5073e5fc8ad917ed02be0578e311132073c15c875701e60de46dc8da303be2fda0e7cbf7015e38c444c8beb0b7e2d42040c2210101055e194858881bb24c437f40af815e2fe2059c19308d102be14c8bf106360de46d186df0dc227845fb83d5061e03747228e4f177602cc5f68a871256150c0ab85bd1cb6396410880f31b720abc101859f014e02bc2538437085e13920abcbed0c4a233c3b784430caa09bc4af40b397ce2fc40e783791b462fdc0798db91cb639641088bf10dbe1b741b58c7506ce02fc4f687fd055a16f4219820b09fa21842858bf3089e055c05941cf81e636e43798be70b7a0de46d180f31b721b7c36e8bf70cee02fc4f68bab0ffa0ab463c886117e6299c0abc5770aea1f8c5f789b913e2113a06ec0dd076a16f441240dd86f2368c0798db917ce153405f8bf703122fc4370815706f2368c0798db917ce153444b8bf703121b7c37086dd05c219dc4f68bab055a281c24f81d7039e074428480dd17e627942bb85750fc62fbc4dc854914ad055e5f6892b14ea0afc5f68b45116a189436a86cb17e22a1c3908be70dbe1b841708a75133a05fc136887910ee20c40ab82ad0efa0a6c40388b900821a2a15fc3ad0b7a2fd42cd830885332fdc5fc83e517e20a644f0831b06f2368c36e831d135e2fbc5fc89c1138e2fdc18d83791b4603cc6dc82e114a616f415f8be7067a1daa1f2c30f07ab226458082be867b2fe42de86df0d96225c43c8877184a24dc19e857517f10cf60498bf9043a10fc25485a517ea0f9445c429997ee2fc4541831b06f2368c36586e113c21b1464282bf17ce0c3c24283791b461b845f8829917ee321436e80f31b720cf45de8e591cb6192440d83d50902289c5428b5e890b2eec7278e4503810f565fc821d155226ac2c58bf2867b2fdc5f582f312250afe18d83791b4603cc6dc89e111322fac06182bf05710c765f880f31b720b841f98bf7043e321443b8beb1556064c0d08be705732fa472286570d250ade3028bbe856b165460184fd01be1a7a158c9af138e2fbc2ba846081eb2a445f440d18f8a0c7202ec435150e0a5a01dc94917e60ae415888f905720f4402e82b9056e00ec5fa8bf1055625245f9854f17ee142c2f880d117ca030c6d18dbb056a002453380f520ae29a47a8857721062fe4465875705c6002c7f0857b206a408c7dc83c31f4602c474285671d221d7c19e836b12f6296c525892f09e63d9c72285350fc606ec29285171c9e19a435b89e30fba0a7c3ff897d0c0a2c243be84f507aa1dc43b78e3115f60d9449c433d97e201744a482b9056e00ec5fa854f0a1617c453482b514ce15dc19e8227077204ba158c3d117dd034615c82b700762fd45f882ab1292) (ReplayFast.packedGroup 6 0x2fbc3e2812087d703e45f689330bc108e61538b6283372a8c5528bf1123e015c5fb8bf915da2bac66c85b903362fe45fb85b917e2015c0bb817f0462093c53385770fc5066e3ee82a706ea066c1538bf917ee16e41b584f3035208c439a419b8b360c245fc859b17ee16e45f883b70a2e0ea41da83ef17de08e44e48c290aba13f4285848d07621f8c47c8b8513f227644ee87090e1a066c2e343bd97da110c59983bc87d32f9c59b8482877b2fb422183eb114d0dd6290851f17d22fb4543883e85571a9444c85f280af015c5f84273855616f4139432186d61ba210dc3490866173a0ebc8b517ca13043a08b6282f72efc13640e387de246a02bc5a517f2167410d8bed01c62fdc66c85bd00ae093c118855d0aee05ec5fc82310b7a086c5f680e317ee075c5fc859d0b7a08c41dc870514860f743c541d789e6129c0d483f082f71eec1b5836711f229843e18be710ce064c24d84d300260aa418a87dd0be22f8a02bcbf90b7a16942ce8beb0ed60ee402b870514860f743c5405797f216742de85a50ed615742bb80bd1f460ee45f58bb7177a2a8c5528a111d863a6410d8f6717da038c82b8bf721062bbc57584f315aa113427f82730bca2f9c717848d17d2195c4f082b90cde1d445df826d09be1e04742853d1d1a3a84559891d00ae086c5fc85bd17da2b545f38bf717d6169407184f30bca16743b580bd17d21574139844d0aee0ee45778aeb02ea18545f2817b10e615440238b4c82f72fb402d830d156e2984289853508420a9451d84330f05015e3ee873700b60ef42b983e9173a2d0c7ad8f6f0e021e1c0eb8fc720462fa432b8e451f462fac5db8bbd1d863d9c2b98fd9072e29840bd887d116a197c02b8be51b760a945f18da5124e268c1908fe106e91f0e2ae8577154a33641ee86e88f772fe41188bed17ee13cc25381a907e11e2e5fb821b17da23e41b58bf90b3a15742bb871b017a2a9466c86e917ce0edc24dc3670cc21ff44e684d313f10fa67228be917d6304c3788dbb1b4a22d4532817a877b2fa45f3880d077a26da0bdcbeb09362fa438a8385101e05ec1f4858b0c9e23d239bcbe910e621dc32987150cbe1eec40687368f07029c24c478184362fb42d280e317f216f42ce876b0aba13fc2468ad503e22f9a3b5c21d17f116965fc8bef075216923a8c6cb0c09173e5f686610b9e0a6a2d2cbef080a2fe226dcbf90b72093a10dcbf90b7a086a202c59d043a136a10dc21b17ca038c5fb8bf915de2bac2cd85a504362f942028aa3154a2fc448f8a870ea2145c358475197f2166c18445a5889a13cc18483b5076e27245b680f517d510165fc8bef0b360ea4184421b97e2038c5fb8bf91546086c5f585b90b3610143ee82a90b4a086c5f5822517f1169638d80bd0ee6299c28b8bef139215dc27e850b091a06ec3b58af117c50c7e18f84e4880b2fe410d8beb01c624d411282a717f2166c5fb8beb0b7202f41f88bef035213f4555850b089e18041688be284372fe42de821a86c7029c26789ca843724ac5fc859b080a2a940718cd908e615741e385771486086c2028bf90b360f7210dc6e90b4a10142398bf708ba145c5fc859b0aba15dc3f183b1035e2fbc47c8aa5078e290c5438435076e1dcc49580e319b21ba45f387fd09fa142c435896106c61a344b7820914a2029c0b482dd04351ba65f788f9166e2f145aa43d5899e0f541f883f902050dd681187511fb62abc1ba455797f2166c153862307e206ce3a08550835b06b40d986e88907180c155440d91f229844b0437595260dd2202c21d17f105e609984050b9610d41f786ae81c72fe42de8bf70a3e2fb42908be9096212ac5fc8aed154a2bac5518781182a02f42ae8bef0aee23e42e48773076e2fc44958a610fc6103429a804b090623f44b089210d8a0f944b78be507ba186c4c385c6809712ac2ae8577017a2fe460a8bef0b922fc43f18a6111f22fdc28f8bed0cda2ad459b8be700960cb4198836f06da0a9c012802b0fba19a40bc8be307ca16342b682df17ca155c0714781843a2fe21baca2d09b20dd23bcc2a7107e10d44e54777851e1b223b5c6a700ad1d5e054868317ca0bcc11882788e93182c534895a8e873a6429e873b9d42185a39ccbab15511cb625286a281e703cc5dd8afd1582304a390c6491c9e2bf415c8e3118251c0e5f788f917322bdc1ae42b78eb60ada337c6790d961d7c302866e856b0ad45f347019f162c5237fcf8b16551bd67c587828dc33e2459543db915a0f6a36fc8ad1ee91b7640c83da8db33ae45c4435f86be3a4236ac35f1d25002e1af800a85c70b8c74846cb85c63a4a33cc2e30015017e02f86788d8f017c39c463b80be3a3a1bcc3790c751af61bc875681e703cc31d428385062fe2068c0d117f10ac61588bf88c6b18d45f846b791c22fba319cb5317d50d965568bf6829b18cc1b2410b821605320acc15917dd050e0ce8142883b2a9420e41c5838a2fda1f6c0a707d9057e0af8be88d17063c5b3423f921608fa1eec3dd17f1184e3098bec849703ec125440d822e103233dcbf90b3e08d41db8460803f007c5f440cd954a0332077c21901dd08164948204862724b41894427925e270438142ab97ce225421340cb81960aac49142b78ebe0ada059c2d5016519be5df8af8856f0adc57c46559d3214f43b4464981e6))))) (q (q (q (ReplayFast.packedGroup 6 0x225419a413f801e1f1409f431f833e150216ccf5b0c5d0b4e2848390858b172438d426b8a6209aa15dc6c7173a04b45af427397d60b1462b868884af06540d38be717b22fa2031c06317d5093e8238b29209108e63b28a8084472b840bf86f48443034415c8e3083ff195c6098b9c83b7029c0ed41b39c8a1c820cdc59917390606607870102ff29dc7b7417d8e7a238a0bccbe9116a1e5c328417785ee22d415d413994d210e2025c04b17ea2fac5ab85a708cd012e5fa851f0692012c617813908fa11fc28f8bf90cf6198418f413997ea0d2428f89b106ce0da41118138828b2e8c4b1863a82732fe42dc87b10e6904de28b845c826b2f9c59b805481db2fe410e8aa881c7029c4228c5d131d03461bc8bbb15fa2b04378407d97e623cc59d407b9686080c5ce406f97762334079405797ca0bfc1b8404b97ea147c25d403d84ae0e52014cbf90b7a01bc01e802917da01f45778aeb1546015c3ee82a717ee2fe42cd8b630982004c00b8c4b0095015e5fc821d00ae05fc0bb8bf108e6299c2bb87e280df00f40148bed00fa2fc45fb8bf917d6234c2dc8be7109a2fa4037803d17d62fe45fb85b9044a0aa403d805702fe05dc1548bf717f22fac2dc82250b1a01f45f880a90a2a147425584b1095e02f43ab8bef0ee627245788aab17c60b4c532842f0b16105c1fe407b8ee61392037c7dd167e077c5f1402f805e2fc45fc859d00de081c10e80bc80df16f45fc402f97f203441da87dd154a00a45f68bf1126600f45fb8bf915da2bac03785b9049e21345f78be917b600ba037caeb15de015c03e80290fba0a9c0688bf90f8a16745f680a915462fac03d8be90c4601bc1f740d181a22fe42ce8bf701c608c455340e397d62a8c5528bf115d62bb45fc80170fba0a9c014807d17da24cc0bc803d00ae02a45fb80ed0d3a184c0718be881db005c1538179002a1abc3bc843517d2038c2e540d18fba0342071c52102d20bfc02381ff04e500f65fc803d17de0ea420240d1854e2fe42de87ca80f71f145e4406f97d21ffc0d9404b81f22fa43ff8556807b0dac0148bed17e2015c0548bf915da2bac530803d00de166c1d4804b054e20045f3807b086a10041fd83cf068e1f14230407b8b9620fc0998be90b7a295c21b406f86d62fe42de802e80972fc40548bf9154a1f74084817d0d8a16f420083cf0abd00f65f68bf1135e29fc56685cb02fa04e43ee402f97f2166c5f8802f0a2e0c22017cbf90b3623e45f88a6100522fb402b8bf715da2bac01787dd054e20045f3803d030200d4025805717f2166c01787dd054e1302025c45d07e21dcc1db818f00960ef4227813507ca01bc5fb818f0a121ccc25884fc80df17c434284d51635012e285804b09f900f647c87b3006b1304614402f91f22fc40bb87b3043a30a2014c02f17f216740cd8bf100ae2fdc5068a05007a00bc0cd80d100fa015c0548bf915de2bac01a8be900520bdc179847717d61e5c38a8653028a01bc02380571426283403e843317ee1c145a685390c461ea433f87dc80df12245f7402980fa10cc5fc859d0336034402b80a9026e00a410e8bf8805311741f8827904fe0edc029807b00520d9201ecbe715aa2dac239855d0aee0ec201ac349086616745fb851f00b226945e482ff007a08cc5b5806f02020fbc29c803503b500be5fc8057015201f40768bf10336246c28b802f043a30a43f1402f81a200bc5fc8057015201f40768bef0692028c2ce819b17ee33640c081770d0a1f7434382a707b210a4071835b0aba30a40b38ac9090e08e45fb822115a908e60f88be680c7226429b402f97f2015c054807d01da2fbc5f88a6503362fdc5778aa515d6336401787dd02ee03b448d8517043a30a43f1402f886612645fc80ed17de0d24051859d0a3e0a9c21480e308be15746148bc90cb6059c5f587a513de2b242ab8063090e00bc1908be7044323e424d419b8b7a2fe2051c59b0692028a0baca1d10260c8a09bc23304410346068805700fa1c2c3878bf70a3e2fc45fc8aef154a2bac55185bd0e3a11345f38551081e2d044d2868301c503465fc85bd17ee066c5f5807d00ae0d9c1b4871117e202a45fc859b08660d2409b8bf90752034209bcbef0e0a145c4d783fa81db166c219834914d501f65f8805717ee2fe403e87dd02ee05fc2cd80ed026e2dac2de847305b2157209bcbf900fa1f7415481750b7a04da0bacbe517e201f43ee80ed17ee147c5fc859b00ae19f40cd817f02ee2bac2de8beb17d222d45fc871d089a2f9c328830911e60ea43d9821d185104de5fc859b17ee312c1da830881db2f940cd807d0fba015c5f68bf902fe2fac0768bf1150e2b5a076cbef0752101203ecbf90b7a2bac5768bf717e22f941ba82a701f2066c5f58aa3154a247c02b80a917f22bbc03e843519521c24543870d17da166c1a489c314d60edc1da83ef17de13fc38b8be70ffa134c3f984ea80fb2f9411c8bf715d62a945768bf107d62bbc5fc819b17d60dd427f8017002603e4551891f00ae02a4498848301da1e7c3ff813717ce2fa43fe84370a0a1434269807d089e2fba076caeb154a2bb45f883eb002e2fe4577819b17d62fdc1ba84ff002605d45b683c108e60f9c5f7407d8692166c1d48a6b07c210c41bf807d01d913fe00b801317ee312c226817489070a9c07c8bf91576) (q (ReplayFast.packedGroup 6 0x19cc5fa8007112e0e143f7810f09ba1ebc0c581bf0372026c18e417d8e32193a04dc865015606b43e9405785e20b5401d8231058d00de16e8a710cba1aa45f68bf7045a2f9c29485e5013a19cc5fa889717e200dc3ef86fd0dee1b9c4308bf311f22e643e987dd09f20c743558704806f2fc45f68bf705ba1aa40be8a710cba08b45f385e5013a19cc0038897008e2f9424f830108660bfc01d85c100ae026c54a874b064a1fbc24b80370cb61f043308bf906760292192cbf10ac220cc41a8bbd0d5618a45c2417d85ba08b45f385e517ea21840be8bf085bb2fe45ab82dc85e72f7420042dd97de0ea440242cb8afe2fc2142c4bd1f5901be727806e840b27041024269846200243df4249976e2ef453486ad0881091e02387e504021512122c0890219080e11882028483145c1bb413d9d3204f211ec63b119a2e8a115caf3012216442ad42158c46279a109cadb0c55080e1788009058d075e5f387e50d69001e43e8006839f16d413441cb9d4210020e4cbb10dfd06065f988f917a505f653486ad17e6027447c8b99135e26f421084d309a9052648e845e81e33d64078413d9746100a09acba317b904ce746873a81ff0b2c11c4007800e2fc2078c6df030103665ce817c800f001c5fc409781fe2f9a003c00717de2d5c1d48804800f2994339800717ce1ab404b86fb184d025e003804716ae1ab45f3885117ca0bdc305809701e2030406c40ff8eda04d206ccbf705050186053859f18a5001e35687f705ee225c02380ff14ca001c1b58931125624bc5fb8bed0312072c5fa822b17e62e6447c80370df61c1c1ba8325128a308a003c6ad01fe299433987f705ee011c5ab887f17ee2fe40c480070df61c4c3838375184e040419281330c1a167c22c8bf501b62fcc47c806117e61f745cc89b50212308c140850b047901864028858800f2fdc0c48bf916ae03fc53286730d5a001c28b820302020ed442c8bf30412075c0a480d8800f2f945fc80ff14ca19cc0038435149a018407f8bf703122d5c104886117da2d5c012406197e62a645eb89fb00d500de5f68be50866018401b40db8d5a299408081ce81b31f1439a4007976e2ef45ab86ad01fe299417b804701b22d5c5fb81890a1213f428c85270fee2f945de86ad01fe299404e82f7112e011c0038bf7054e0a0a003c359000e170c21788c50279001e3568a65013a0d642e188c517f22ef43978c39000e151a06ccbf301b21b145cc8bbd0d5a299404e86730fee225c1ac81090b861d8c4628865048a1cba06ccbf311f22e645f28bf70312299433988970c021aa4307809718a203c45fa80db01b207c40e4854f02aa2fb4432844712bd08265fb890c827b1cbc50582471715040628b86c4812f2994356889708fe025a04ec13d02760dd2030c09d052e04040308b8a81ff2fbc07f820387522fe20ebc4350e262f9405382dc83970bdc22c414597f2166c2af40ff96ae20145f740b5954a2a2a055c21d135501fe5fa859b097d00ce05580b5066900965fc821d15362aa45f983b90912299c2bb83b10fc606bc04a88f920463e8c1388be5014e167c6dd8ad7086a2984295836b21063f8429e8bf720ae072c5f48e4500662fe410e8a9b15522fcc1dc848914ce15dc1d887e3035e15b441283b5076e09c456b8a6117d22d140128735055a01fc3cb8bef11f224ac59b88c316aa25bc2f4407f97ee2fcc47c8ad706d62f9c3fe80ff0a16134c27e836d00fe1d4a07fc61b12c20a44104896f14a100ce5fa9037067e075c1b4802b004e3d447b280ff05ee0bcc25880331d8638c40a2895f18262f8c6d188c90d9a080c4c28dd10b6d075e21a8be517f2167c5fa8bf703962fa410e8aa917e623e441283b706d60d8c0eb84b117cd072e5fc8825076a0edc5f280a70b3e087453382dd0faa0bfc39a806701bf0924142407f86de0cc4196402597d22fdc5f988f917ca029c244843514c20dac10e83b906d200b401580270206009407f807f05ee0c0c258803312c2142c27e81cb0ea6037c1968bc306660cd41a880ab095e0d3a0a2d05717f22f9c5f28ad91d8620941da84891f4602fc49380a70b3e36ec21a8bf311f214ac1b59083204614f45fa9037067e0f541b184cf028a2fdc4b886610cda25820a2c67305ba00ac0138f651b4a39140a2810716ba16da019ca87086a0ee42448a61185214d44c8897112de110c4b684ab04ae2aa4165848914c214d4120850b18f213f43a98083065a0ccc198821506de0db4012802b004e040c0e580ff00fe00cc40b82128483171c120421381be084a258cbe90f2e230c255c9911145073e0e78bf889372f9c14d87fd1285126639c8bf8855722d43ae40fb81f603f415541459c8a2fa40d989df0289121e5f4880d0c79120e74c853d0dc911fe08a856488fb212422bc42b08ae1adc24a44779092212c3d9445f92d21c0220bc53d14bd100e75084018a7a2aca135c26b09b10fee4d784e287d72f9c59b805b11ea182415243d9886a2b5a1dec6411f723f021c8cbf7031e218213fc2f704fd0dfe21a8a0a81cb2f8c07480e5008a256210dcbed0a3e086a101c1b317d22e8c0a2812d04050de65fb85290e390dd644b853e86e32f8c5f289271b4a36ec7618be70cae38bc74c85e686b7041407d87dd02150d1e4888bf2866b0ff463e840286470ea42c3432197ce) (ReplayFast.packedGroup 6 0x2fb47b2852b135902a6054886e804b046c0128bef17f20ea4202402582da00945fb822d17da2fe42de882502fb1724138416d8236038c5f2415194c2276a08dcbf917ea00940a8811b17f2167c233415183e202ac5f7411b8b7a2fe2062c19b1685015e7ac8250804b2fe402b815117e203145fb8be700ae06242818025018a2fdc5f38bf900ae2fc408d859b01f605b2012c02517d905465f783a90809046e5fb818908e903162de8bf8813b046c127854a80af2fe402b80ab17dd015e5f880c500ae02745308bed12561aec543810117f2167c184409d97ee2fe42cf80c5013a2fd407dc52917e623e45cc8bf9096a2dac05e81ac818b16f45fc409d97f216f4076405797f2015c0558bee80bb02741504057a0ae2fd407d8bf30af6408c02b8c2117da3b0c71889e11b7603cc3a88bbf17ca029c17f8bf90b3e19bc7f08bf1206a2f9c46e908317ee3d4436e80c5043a04f4323838f1826391c252831303ca017431a40fb80ae2fe45f28ba517ee2f9c0c4850901f616f45fc40fb89fa03ec060821d0e6903ee6108bed17f2167c10e81e3086a0f1a02bc05717e1038e17f80e280c31af4727824713be08f40e5405780ae2d5c0308bed17ea2fe45f1859b01f6015c5fa8bf9043a211207dcbe513360c22030cbf517f226942aa8b6280af2fe41248bed17c6225c0308057167e167c07d8bf30eda12940558bef17321f3c14f8b11043a05f207dc0fb08d62fba02bcbe30d5a225c0f380ab17de29945c5867302a2015a0f4c31d17d9079e5fb8be7031201841248bed0a12167c43885bd09fa079c0f4821d04f103ee1d4856f187101861248bed17c61ab444b832d0b7a02741998bf30eda02ac5f78a650ce62e643e780fb16220fdc2cf821d00c220dc0be8be501521fe414f87dd150e173417b828086670ccc2de83a906ed0cce2358bee865b368c7238e310de21af4727824704922f8c76180ab0b7a02747a88bf717ce2f8c44b86ad17de2e2c534867302a2015c28481890bea40d45db8bbd0afa415c8418f651b461af436588dd1746106c33c875f177e0e845f6852b0efe3e8c26f892b163e04f47ac8fe100ca1fac2229025149a0d7202bcbe317de19cc5348bf300ae05640d887d284932fdc5fc8249045a02ac5f7424997c62fe45fb889717ce06242de886117e6092402b83a91009015e5f98be317de0d7433980570d550c9628b835c82ff3ee43db817f1f890c667dc87890f0a3f142748fa301e105fe370817f0dfd0afe2eb82bf06310c762218b39054904766e88dcf023a1d1c442431990261afa163cf6517da2474163430197da0ffc634428f9d5e0a3c75640238046008411c42dd822e04642c942d5825204ac2c9401b8032006c11c42c78a56303a150cbf9009f0874027424798660342115c52d1046102a10ac2f70ac107e60a5813b12ad06fe5499083111906e61a187c482fb19ac37383f7174102ee1e9869a80ff02ec3df404f97ee2fc4027817d17c6011c1dc8ad704e20dfa027c17d00fe2fd45f18bed009e2f8c5f6817d03723082027c1bf0752167c5f6804f09c21b9c1e78a28837f06b41168be70bca21820d6c5e511f22e6426984d5035906e64d7822d17ce14a454187050e3906b61168be70bca298447c83b90382134c097404f97da30842cf822d17ce2984023804f07521384252861f079e042414f854906e6154c21a8318831729842ff417d97de0ea42cf84a8809f13842b58529075206242a2804f03f2168c21684310455043e44a8b370fad01fe5fb859d17c6011c2448bef00fe0b145f3822d18da2fb421a8c9f141501fe5f88a6111f206240e0803700fe04dc56b896f12c101fe0c4803717e207042908a6111f22e645f6813708e60d24097809b09aa20b403f40db97e226bc2d040378a163142003c0370b3a036c5f6810f000e087c42282c504e22f92003c0db17da043c5f8803717ee1ab400387d9004a140a087cbef0911036e01b859d17ee02741a48a14813b0274339803717e21ab45328bf701b6087c0b48665077204843b98b23076e2f945b6885907ca2fcc04d8bec81b700dc04e8bf717e2001c620850318a20dac285859b01b62fcc47c8b990c1e186c3b180ab0d45036e5f886ad0a16001c5fb8c4114ca142404d8be717da1d244b78101061102765f783a9006e166c1844037806e1ab45f8409b97ee218461f403796ae2fe401b82dd14e202743398bf5112e2fc406d8621193e18d441980ed17e6015c47c8b990ec6026a06dc0db05ba00dc8418a9b17e224ac7f0905717ee14ac538903517ea011c5f28dbb1416308432484351eca19e436289b9136a03b45f9902303e215ec4c982151c62237456c8e47061e3b0c60986cb17461d7c20d8bbf07421dfc09e80c481b70b7401b8bf112561754538809d17ea225c354810f193e2edc31a80db17e60a8402b410f85ba29c401b809d17ea2f9407686a9153617545f88673112e2fcc5db82a100ae1aac31a86a317ae10d461d405797e62a9418e403796ae2fb45fb82dd045a2f9c2f28bf110c22fcc47c80370c1e153a01bc2dd17da2fdc2f2822d17ce2fc44308529048e29c404e8bf5000e00dc5f88bf3176e2e6447c8897106620d4588854902121f7447389bd0e8a0f2c1528bbd02f900de5fc8bed05ba2fdc2f2822d17ce00dc02b886117e62e6447c8a71013a))) (q (q (ReplayFast.packedGroup 6 0x15ec04d42018b262e320f2c91d1eb20c647b789cf17621e4c0bf81e483db14ac570409b8f2607b2003cbf70402001c5f9821317da17945ab809a8427009454d8200840b2d5c43041e796ae415c0f3420181562fba0fbc8cd0d2507d60ba81e683e73f0416e8b8c837f1e1445989cf037d07b60ba904f03cf079c16d41e582ea2a4c0f282da83cf18b40af41e594b2057a0dcd0290371078e7b28bed0a561dfa0ebc7ad2099073e1d5879a83870eac82041bd945a1e6a0dcca2d208106b67e38fda834f3f143c441a59f8a3f6a0c5c75b0ed1060633c875e8017002c3af4175a1061d520b4d08309dd057e84184cc82870ad45fb413f87c20c0209ec21904b5045650c8174821f062c5f7410b8a4a073a082c2d317e503ee1558be481f303e41f440b5820a042a055c0ab17f102b62b08bea813308a40a1405f80c2017a04bc41d17e501fe114868a80c3034431d405789be1e1a027cf5100ad00be08a86e2800f2fdc012802f17e201845fc804f000e2d5c0c487ab10c20de45b5859f013101860178bf100fe2fd42908189004a2d5c5fc84750a0600dc030836b17de0e945cc88f9135e2984416812e80bb01745f8407f804a2fb454d8bef17ea09ba027ce47005e23745f8802516ae2fe45fb8189009e38c418789e100fe109c1348ec3015a2f946dc8a8318262e8c09e87510cde1d0c1ed80970a52218405a89af14c21ef44768705164a060205acbef01562fe204bc02517e2001c5f28a8317ee062482b8b571fc22fb47b2852b153624ac487891d1f4a20ec5708c0f1ea23d641288fad012e2fbc8418b5704de0b02056cb5717f201fc5fb80b50cb602b205ac02517f22fb454d80ab17dd02b60178bf7031221842948bf106f21bb45b58089035a2fba04ccbf716ae03ec25c40978a1213f203fc02f17e22fdc5fc8b57004a2fd40e0859d00fe01840f68bef00ba2f9203fcbf917e200945f68a7f043a0f1a02eca6101b5001e5fc8b57000d013e0178bf117f22d5c6578025112a01fc213805d04962c4404c802517e201fc2138caf005e2fdc0c48bf916ae01741258b1105ee21fc0278529012e06f427e409797ee14a40f9815f02d6058c5f280b5081e0aa4376404f90fe00945f88427195e2fdc5fc8b5700ba092c5888b370eda22545f68a7f153624ac487844517de20ec04b8b4b021e253c2a989c514921f7402780b4813309a42b087f9055202640128bf1084e32bc0178bf717f22d5c02e824b1622225413485610f3a292459b8bed14fe2a6c495890f088a2fbc41d85cb0aa6251c3b68bf703121c7427e8509037a070c30d844918ee009c1d7813f07bd02665fb852903120de427e86f906ce070c09f409785ee2fdc0c48bf9040207cc0f781630e3a009c618407f966e00bc5f88bf703122fe45ab8caf17ea148421b8503038206f403f8bf517f22fc4012821f08aa1514332812106f6145c5f78acd17d901fe04b87b9089e2fbc0b4859d0a8a01fc0904097805e2fc45ab8bf5086e06f45fb8521112a06244ba82150b2d01fe04c86d2809f00945f6890f17e22a6c5f7892b14fe0a8436b85cb129e252c56d8553048218aa017cbf717ce22543b6830d166e2fc40128caf16ae00bc3cb81d7085620443f387e1009e01fc2528427053e2c4431982a90fb2069c5fb852903ee058c3e6407f97ee08b40308bee809f2fc45f68a7f153624ac2368bef08de2fd431984da805f2fc45fc8b57195e2fdc5f38025005e08b45f7804f1506018421381a500fe21fc3fc805d142d01fe0d2802f009e2d5c5f38895012e0a8459b876d0d2210ac0128bf117ee08b45f78061084e2a0c5fc8bbd195e0c345db807f055a005c0ce8163168204fc524829f0a9e0dac24885ad0b421a0c30d8a5d0b9a2e4417b80ac834f2f945418a16815b02b40fa41a597ee00bc32d807f97ce2d5c5fb822d17de2fe44d283df0aea2d6a030cbf917ea04844d281b8809f3084017cbf117f22d5c6578bf717ce22543b68b37004a2fb453f892b005e013c10282ed00fe1fe40d3887f138a198c341805d158a116c5468a63088a0bfc4a78695104e11243c88282809f00945f68a9b17de09bc5fa402f804a2fb454d8fa517de2fc44958a7f0a563d94723908317f22d5c5de8caf20ae2fdc5f388950eda0c3471789e1166e2edc7f08be51b76249c07986cb1d321814027890f00fe1e74444805d0596292476182950dae172c6d28ac5177e19bc0308997128e253c3bf82c71ea21a5426f8f59045609443c38fad1f8e31fc549878d005e2f841d48376805f2fe456e802f02420694315823315cd01fe5f388950eda0c340128bed17e20814588890f15362fbc4958a7f17f22d5c6578b37012e1a4415086d70b9625344a583b3158a0ddc4e28a490fba084c05a404f84de2fd2003c007009d009603f8bf703ca2fbc1168bed004a2fe431b81e283cb07941e8802483c707945f18bf10d5a01fc012885107a22fba0e5c50b09f901fe5f88bf903c62fd45f381e5004a072c118807e82fb05f453641cb83c62f8c0f28bf917ea00940e5859b117e0c9418441e397e22fe40f381e503c6072c0128bf7041e08c41d48bef035a05f45f641e797ca07945fb8be7004a06845fc820f076a03bc4e841e597ee16fc01241e397ee00940db41cb804a2fcc0db8bf68337240c4c8832682db002c32a411b9ea2) (ReplayFast.packedGroup 6 0x2fc42998be520ae2fd481a857b052a3f845f88533046e19041068f67040201b214acfb905da06fc54384fb0ae5013e5f6804f07ca2a1c7d685c909f611742b9806c833f3d6436f905700da190418c817f15522a4c0cf4279985204ba13bcbcf119e128213ac57509c1090671880611d0a0904262420d97ca2a0c340419980422fac5fb8193020a2f8c106819917de0d541348274841b08345f8419997ee0cf45f5413997e2097c09c819904eb0dac123c52f17d908365fa8be300422fdc182853311a62fac08281ef0aea13820f7cbe317ca2fbc1aa8a0f032a1f1c47c8b370c3615dc533419597c60d544988a690c1616cc47c8b370e4a09e43e988550fba1d842f14021820a2fdc01085b917d62fc40ca8bef0155067e1eb9023013500860108bf7020a2fc40ca8bef0aea13820cacbe317ce22641aa826903de12045f6406da0ae1e1c6008a93041900865f18be7020a00845f7826917da0d541b58beb17ee01b428f8295094e2d8a036cbe304ea26547f08bf11ea2368c35e8e8505c638bc3028ec5177e2f9c082802117de09a47b38b1f02a61dc436e8fa309be0d5482b8bf717ea40d42bd806d17ce2f8c7238e4516a207ba036c24717e22f8c5f3810500422fbc1348bed06aa2fac5fb819f032a2fa432081ef0de60b8403681a9168d06560108bef04ea2f8c5388be70c162fc435085b31fc23d446d186bd1d0a0b8c71780d10c0a3b145df810504d23d9c58f8bed02a61dc436e8fa309be0d545fb8e8d166e067c5f48e450cae07bc3788bdd00da0c0412881951eb209dc34b8200848f36e402f830d04a23d647b782f31f5a091c13b42019ede080213bd0570f0e3004549820d87ae083404d427597e22f8c5f3810500422fbc1348bed06aa2fac5fb8be5033e2fa40f7806d035606a439a42478c820bb4106caa9204507be5f38b3717c6182c13c8b9f08e100865f58bf7048d006600c8020833f2fac5f18a69020a2f9c59b860b034214a402c82f900da13d40cf8a5b0e9209d442082a50ece09dc23d820d0d9211c40f7406d85c22264555402180421fb4623806c85d70bac5f5431396ae1272096c12d00bd0b2e6d186bd1d0a0b8c302425b9ece3d4414c8f591ede36ec7428da30b8a096c09686c684b73a146d180d11d1a3a847a88bed17c60b2c5d886c705aa096a0e8c2cf030a0742186ce851c5e017c180c53d15650bce5d88c0700460b542cc8ba885db3ee47a88f6717da06fc7e68fcf11b60a3c52083bf15660792169ca9f19010b2e7b386d911c61712160cfc100362e3214cce851b760a6215fcc0917d50a660798e8d1d420a3c559415385c60602082c299020a2d5c5f5410597ee16fc14c40b7892610aa018cbf317ce04141ab80b70a12054c2b8822503260b3c01842bb8ffa081214cc0ed17e503fe7ac80fe84f32f8c3538c5a81ff3d9c7b780fe84b70efc09285f684a3303c22f802300360a74559424b9b460b4c5f142439c8a2fa46d18be71c621bc417640ff9d0a368c5f18bb10b8a0b542ec85f7025a03fa0f6cbe90ae60afc19c407b9d0a236c5b7828f00f5079e4b38222823b2fe408e8beb03ce16e45fb41e784b62fb45f181ed03ce2f945f8892b0ad107d65ba82a483cf04745fc8bf711a62f9c5f68be304b609a40f341ed97c6096c0f38bed03da09a45f341ed9f723d946d186bd1d0a0b8c1108605023a3b145df8e8d1d323a8429e8ab3123a0adc0f18bed03da2fac5fc859f117e3e8c16381a717c6096c0fa90231fc2273c5f88a6517ee234c5f28db9132a17645a18f5b04a205fc54982990b9224ac53a409b97ea40d404d41f597d606dc5fb41e7823a2fe45f5822517e62aa208ecb5717da096c54d811c8387046c7a88f65163e3ee45f6852b009e3d640f2817f1f5a411c82488df15263f041dd89f703e904767dc8e451b462f8c5f6825b059609a471886f10d7a3a1417182210c0a06047a887711eca14ac3bf8be711f229c45fc8e8d17d23a643a1853d043a167c7508b1f09462b847d1811b034e2fdc82b82c12046079c22e8773099e17240be83b71852299c5f88fe10baa14d45f28dbb176e1ff412189cf057609e4761873d1686013c7ac84ad02fe04741ce81c283cf2f8c5f6825b05962fdc160902320ae14ac6d186bd1d0a0b8c110860503023d443b88f650efe3a343a18b1f15c23a647508e4504d238c43788be717d22fd481a857b17e2079c5f6892b168a14f4742873d00ca092c3688dba83cf3f840f241c3839e40a40ba81c3209e079a176cb9d12c6092a16ec02305aa1d62121c3ed04863072169cbe51b7226542ec42cb97e60b065fc821d16ae2aa215ac53d0c2d04767dc8e4517d23eb47e0811d0e560ab615f8e5a855719a41f942a197d22d1448a4295835213ca08ecdbb17ca368c5f18c6b0e561d3c256811d11510a0e5f4877b07050a06210842284f3237c4c284430622181c511895684d323e459b8c4284b702ac5f7424b9b462f8c1258b9c849f2f8c44c87970c162cdc0cf831f04ea23d4069424b919e1b1c15d81290bed092681581c2848f2fe42dc82250aea1382120c40105e6258c02f41bd837a1e842bd9036847b123c31342218d7a0882115cfa3023508662aa83f083eb2d243c3872b139e40a43d0903b20a207d210ac01b110a06fa0f7c4c703dd084e4d78b6083ef07dc068409b9692)) (q (ReplayFast.packedGroup 6 0xa8a03dc8b3034a01ec431406580ca4092005c20d001508561af800a841b069c36a420380de1b52100c135080107de011801b0539036645981a51f9a3f3c46d8fc114822d7c06c8b8c83eb0b6414241ef8bfa28f43b741e78d3215420f2c5e9193a194a0f1cc2f07dd07565f388f506160a920dfca9307ae1e4c0ba81bf06350746825819e838704d415a41bf969206540af4145875205120d3c6bd03ee0882037c1b30c9201ba0b4d05102d1068e8288c16833f41442fc4199a09e05a20cad04f182d0616815903a82ff3d6c36f4175a0ae05d20a9cae1034d053626f81a682732b843c2406180c2106a070c0e117c502de4db80b6804b00945fa412383a22f9a07ec899027103e607e80f8823b0e840f14105856e078a07fc97f0aa1036e0fa8bee81a72fd45f680a30de6147c617821a819f2fbc5f385eb11321e5c0698280816b164c60740b19f7213a4459401997f2087400c40af8dde2fda00cc01917f1026e35e80d10d96018420d8bbf01e2303c16e8b96804b169c330816712b900660128018812f0aec5fb40258b7a2aa200cc019004a2fcc5f18703135500965f9809717e22f8c00c85bd004a02bc5f48bf5013615d4270409b97c62fbc354872c812f16f404d896517ee2f8c5f8809717ce00645f585bd17de214423c81a903561cd204dc01917c62fc404b8be717ee2fac2de8bf300da095c23c885117de16f4228409797ee234c2de8aa917e62f8c00c80970e0602aa04bc0ab17e62f8c00c85bd17ee2fc40578bf5206a415c7f08be5132a36e45f581931d8a3d446d186bd17de3e8c0f88e3101a20184365841b03021dc45df86dd09be025c04d8be91c8a2e5c0d18ab31d323a8204bcbf317de3e8c81181c3012d02be22e84730649026e5f582f1057d025e26980b080db22945f340198b7a0062032c23d2045013e2748c0080570b3c0c2820280430f0c57f40198042013c00c802b17ee11743b983b702fa1ff45f68adf06c900ae0328bef003200840278be317e21ab422e813700da1fcc28083ef0d6200ac21a839280db00640108bf70ee611741db87fd023a2b7c1b2406588e600665fa8be3009e2fc43568f51020a368c35e8e8502a60b8c5fb9057016a3b0c1c5853d01363a641648bbf0dba025c0328105012e23e46d186bd1d0a054c7a880b51d860e2c17182c9177e1b7474c853d17ee2f8c5f88a691fc2013c54d89af0c822fb47b38b1f019e08b471880d11d1a3a845598f5903ce3dbc4d58fa3058609440368fad0b3e2ec400c83be80cb2aa40558fa309be01945598ea11d1a034405781951c61033e7a880b51d86368c35e8e8505c60b245df8097009e2a6c7b38b1f17e2026c5f18bbd0c8229a406d8105176e054c1c586dd1d3214f43568fe104423a347508ab31eb2079c7b789ab1f4626cc128806d1f5a2ec47bd8f7d0f1e29bc4d381d50e4d025e4d58bee80cb23e48118fb917ea15ec81a8be317e21ab45348fe11ea203c40e181bf1f9a3f3c46d8a41077e07947b383e5125601943e789b913a60c44587829f012e15ca066ca870c69026e29e80b51d86415c5fb804f004204146d186bd1d0a0b8c5f189ab17de3e8c74c82c9177e026c5fb8fe11d0a368c35e8a9b0c822fb40678bed1b461af474281531ea20e2c36e84df1b762fdc08280f100da3eb412d80cb01fd026e554902301362acc14c8ea11c623a341348c450571026e7dc8da30d7a3a140a98f5107161b7426f8dbb020a2fd42bd90351fc22f8c7ac80f10632070c36f81bf139e3f347e788db013629041df8a9303ca05fc7b38bb504d22d0c0668242819f2acc14c8ea11c623a3411682b8819b368c35e8e8502a63d441c582cb177e1b7426f8189020a23e47dc8bf50af640d45f18bf114d23f8471880d105323a340788ea105da06fc495806511b62dbc4b0863f0f8227a2065c22d1c6102d65fb8bf1009e008416780cb17ee02ac5f78021059e2fd45f8804f016a2bfc0cc803b124a0f0a05acbf7016a02ac29e8aa9204600840c982cf20ae04145fa8be3009e2fc4356811d007619d40f78e311f463d446d186bd1d0a054c17186050ee236e45f18be5132a017c30b86dd09be2fc406e8e4517de3ee40828bf50af640d43568a691fc221ec44488870e4a067c46780cd029a042409182711ecd032e5f48aff01962f94067811e833f368c35e815305c618143b886170dba137c2b981bf01e21cf474c824a8333041447c819317c62fc43568a6905f22a7401d83c317da3344127806512c218fc2858b7b039504e640487670f2e2d2a069c80901a5048e7d18bef1f7207940788214816b00845fb8193059e2fd45f1804f17e21ab4534810500122a7417b813904062f941068be901ba048c4d58bef135e222444382ab15761f7406680b510d2207c0aa8b1682730b3c0048666809f3b146d186bd1d0a0b8c0cc8e310c0a2efc7a8802117ee234c6dc8be317ca2654325824104ea3e8c078810517de23e40a9838b0dba3d6436f822300be0c142998beb0326415c1678bf11fc2013c14788df04ee2d0c6038fad033e04e422e8aa91852266c8118bed05da134c81b8029044d013e7f08bf11ea23e8c0788bef14e23d645fb83050a660c5c17b88d317ca013c5f88bef14e223e47d18bf7060a0c5c17b88d317d6064c76288672046080456a84d306d604dc13c42019fc2) (ReplayFast.packedGroup 6 0x1ac1e78c3880db2fbc0554025804a0b4c076404b97ce0e2423b829308ad009601280ab0096298400081d101662fac0038be917e607c45cc84a517ce028c1698caf010a01b428b83b7076a2fb442c83b10ffa212404e40a3809600940f88be701662fac0038be917e612945cc80ab14c200040e880ad05a632bc0368bed0de6021428b83b710b20ec43fe8857013b134c4684085809600940f88be701662fac00381d1000202ac5f48bf3094a32bc0368bed0cee10a4169859f0e3501b61698bf3040e15245cc88f914c2029c2cf8be9168a1f3c14f81310c4617740368843127e145c09f406d83d20a94219819b0af20e1c1be84b4804b02cc5f58bf5062602cc0e8804b01560b4c5fa8a6117e6009410f813701ce2162012c00101662fac00381d1009602ac069806d05a6009405680b317d6001c72288971b4a002c10681d117d232bc41e8e31111e408c5f98bbd176e0b4c00080d3125640dc53089271d863d94042810102fa3f8404e8dbb00c22efc1d08f51013502161698824804b2fd4051802515a901b65fa8a610b3e2fa45f58be706422254056821f106620d41698caf176e2ef409b83c707ea17ec53c829f11d611f43d9404b8b3e2fbc1d482d3095100060598beb000e2fa402587a700da2fcc000820501562fbc0598beb15362fb2025c0b317d6001c0e88001015601b45f9804b01f22fa45de850917de26bc53082d3195e2edc1c8816106d624c44978c83162218cc0568753111e04543be8549055219ac0868157010a1cfa0b0c0b317d60004055806d17e603e41698bef0cee26bc5308553086a058208acbef135e2fa448b871d0e2a04543a94161814e096a07ccbed17d62a6c5f7404b80da2fcc02580f8822b0ca408a838881f302ac5f780b317d62a6c5f6406d81f202ac5f789af11f20e244fd89ff040e02cc5f5800717d21294360806c81f3167c0558bef135e23e41c48a2100022fd407c867703b6147c0f140f981562fbc0598beb15362fb2073c84f10ba02b205bc2d3049901b64d78b84800307440598beb000e2fa45f383210f2e22540568833106a152405b80a70b3e02cc5f5800717d22f9c3cb81d1112a02b441a8833043e12dc1d48bf308c222dc03680f904ee090c022829f08662fd460680010692076c0b0816711aa0f141e680e6816f2fbc53089af0aa627ec1c488eb14220a7c5db8bef14c22f9c0988603038e07cc1948577172627f405b427797da29fc2a48be7112a1e5c07c876d14920a7c2a98907129a122a12dc59f17de26bc1c883ef0f9617bc1a08329080e28841c4424d98721f2c264834107920e9a123c5b50a4a10ea07dce4501f62fa2120c6c30bf5074616980a70b3e087413f824c834b029c30e41998332074412040b181620692120c15f047b0b4c16d420397d21e94547409b84063ee47d18061177e1b7458f809b029a273c3c9817505b6057c0ca8b491526069445982ad172d06964718fb9034907d67a881f484632fa42b986bf0c99084e1668b72841f09a46d241a5836204640d240e1812a1b6c07041ff94c20f92096c5b915e202fc4e4408997f2022411885b909a2005c35940fb97ce38bc0ff405f956604b4559820101f6017a0fbc3b70b0106461f8877303220c520f9c27717dd06967dc8fa317de22cc0d282c11109068e0af8195034615ec81b88d8838f084c5f74171899605c207fc98101fd06c67d180f111c63e8c5f788b3034a07cc2b94177982608020acc36b1256091a07dc73116bd02ce0e38be704820b4c5f8815901660b4c0d88bf881672fbc10788f914c22e64095812517ee064c169823d17d22fe41188ad90b3e09d45f28bed12562a1c5a281f7016605dc6578889102a03ea107cbf517f223e45f88a6117322fdc0c9823115b209d409b8be517da0f9413882e5016507de4368517154d06c61d4820e82b3071c5f38bf704820b4c5f880ab02b206c45f88241038e2f9c5fb80ab02b207da0d8cbf517ee064c11e8be917f208c456c845d026e2f941db825b049609e20c6c4d317d905665f78a61173208f45f488430ce2293452a815917f206340d88ad9096507de5fb8be7047a2fa45fc8ad917ca07dc5f38bf90b3e0b4c5fc823117ee064c553851709a6096a0fbc1f717d90a065f28a8707c509e62738bac84b72fbc47c8a61173204bc12d836b141e24ac3b1861b090a2fb213acbf710c2134c26a882d081106fe5fb8bf5206a15ec0df41c7847a2fa40e3880917ee090459b876d05a62fc45fc827504622fbc5cc8a6111f209e430d882d0d1a2fd420481dd026e2fb4495886d05022204444834485032fe45fb823117ea10fc1db877313920b44234427985a62d3a125cbf517ee009428d41c7849609e41258bf9046209041698bf1038d09e65fc823104820b4c5f880ab17de2e640f88843026e2fd20e3c4b7038e0ee4421424b84820b4c5f88bf904622fdc59b859f04ea2fbc0a88bed049607c45fa8c0d087e1dcc0b383b713920d92125cbf917ee1c6c53383b7076a1234125427794c20fea13acbf90462114212dcbef040e0ec453088f91879093e530866b13e9092e4e4854e848703e41cd424197ee2fcc0db423d97ee16fc0038bf7042e22aa0d6cc01077a06b20fbcb45175901ee7d1807a818b008c16a81f7018908de0ca81a300ca2362113ca9304472d240ca41418282)))) (q (q (ReplayFast.packedGroup 6 0xb4c11288811112396400e876f16be001448b81e702d6160c04f40878aee15d43f181af076101d65fc801900ea021c00a80130b5501d60388bf9044a00845f48657003202cc5fb803117ce064c5de8bb70416396c72c821105a20b4c069803b0a9e134c0da8a2f17de299c2bb80750097012c0948a390bf901d65f788f914c2143416983b1148e177c1628a570182038406a858e80e30b4c5fc822500e22fcc554407197f201c409f8137044a00845f4865717ce233c46b801905a202cc1698bf70266064c18285750ae203d407b8bef19b22a9453088f90d1a01d43ba8611020616241d8812f047624c436d835280e300845f4865717ce0b4c5fb819311a604c40518070827f2fe4099857517de23e45308571027e08940108be90cae2f9c46b801905a20b4c3478bf703260c1407a80f70fa614d4081ca4d14a6040a09fc577026504de2bb8bf9044a0b4c533413397f208941698a6680432fdc46e8be700320b4c0998bf9044a2a845f88be500420b4c1e8402197de08b45f68a87004104ce169801905a2262a098c01905a6004c0834129809607ba08ac0c701b1044e12b8797057902ee74280ba802f0b4c008801717f2087439a41118b2a1a7a083c00d002a26fa081c2d30d8a2fe411283b881f30b9435d82bc81eb0b9444582bc81cf08645fa40e592e2103206cc01917ee028c1688225018616e4261866700d206ac39a40d397ee028c56c8be6818b3e8c5f7828f01b102de0ff8bf080430b4401088aa81472fdc05180b70b7208944558018816f02ac5f78bed044a2f945fb85b9077209c2051c0a317ee16e411280b70b3a2fc45f68be5150e0f1c00c82d117d203140d481ab07e1031607b82bc81472fdc2dc8019044a02dc2ce855d0aee02ac5f78bf1093a0b445f28bed17d2189454380290f9e03145f388f701a6028c3b989c908960af417b82e5030d028e5f88bed0b72006411280c517ce034c5f48be511ea039417b80a3147e03240d48b6281cb2fb45f48b4517ca1894543853b0c8a0a8448f8af502e5034e5f48b4517ca189445a881d02f103165f68be9168a00645f2862517e22a1c267892b0b962bd40c8888901e902de5f28bed17d218940558bef17e22a1c5fa8b45016e174c45a881d040618d205bc22517ee16e405b81a903561cd205bc01901562fbc5f68bf117ea2fa45a282d1044a2f943128a8717ee16e451f82bd05ee03241728187018a02dc1508bac818b089439a40b797ce2fb45f48b450c4a00640a38bad14c20a0c05b40c1812a1b6c07240bd86d621d205dcb8d018a07d205bc4d717cd028e17b88b508a502763e988f5054a1dec3bb409b97d220340fc8414810b2fcc59b861b0b0a1d9c5aa408397de0efc11c8a1f0a6a1bac2bb8ae880db14f474c8e850c920b8c164806c80f314ac6074007800e006203bc0f317d2391432b817680e32cdc54b84d280db03cc099406197de2984030406b96d2230a030cbf311f2150a02fce850c920b8c0d986051c8a2fa45f38e2f0cae304c0e1404b946628d43b740339ea203c2013ce3100be2f9a012c5710879001e059800717d5002e092812901b5000e8118bf31eca0b1c4598a9311c62e347e0872b037206f40ba81a3047900065fb82d3004e298401280b317d6002c41988350a9232ec10f800300022f9435d800717d216c41dc8bb7177a167c4b2883907ea1b141db83b5012e2f9c19086b91352012a013c0250016087c2a68bee804b0b4c0598beb000e2fa4001800b004e2fcc41988350a92087c012800b0b3e087c05e4025804a07c4030402597e62e6447c8a6117ea009409b8be706422cdc097402781562fba005c2d301da0b4c0598beb17e6001c5f4800117ca000c0058027006622d435d883d00c32fa425282070a922e6447c8a6117ce209428b83b7076a0e2429a87fd09a609d4148403385a602cc5f58bf3000e2fa40008be50006002c01384a5116a1aec41e83a90b3e2f9c05e855f046608d45b583d30e3a18c415380ba804f2fac45a86bb107a2f9c169802597ea30340b38ad506d22dac1f8400b97de02aa001c0b317d600045f28bed02fa16f4412400181662fac0038be9004a1e5c5f387a700160814005800101662fac0038be9004a1e5c5f38677085210cc37987a30f4a1e9c053859f17e600cc530810911f22e64013820710b20e243ff809500c20dcc3ee834d047e1d141fe8bb90af2043420c8003028101862198bf5181a059c0d2403381662fac0038be9004a1e5c5f3800b0cee10cc053859f17de0ea405b40278852167c1d48a2b0b7a060a005c0b317d6001c5f480250f2e2f9c3d187a50f4e0004053859f17da002c284806102120f6403582d3041213f43a982710652020c0198389065e0cc41b7836d018201040138103020e0a5c088811307f201c4181814f05ce1a7c0a1807700f2158c231406b875215bc61c40618016167c5f7821d0645002e5f680b317d6001c5f480250f461e940008bf300da042447c8b9907b2002c3e787ff040e093c1d4841100d5002e0598beb00022fb4036800717d200943d187a502122fcc5cc88f914c22edc8118f650f2e38c45f389271c8a3b0c81b80850d460e2429a8da5041a002c1698bbd013a3f841388dbb00c22efc1d08f51013502765ae841f150902160598beb0002001c5f480250f461e9408483d90752) (q (ReplayFast.packedGroup 6 0x3d445f387fd07523e8c5f78517177a2edc7dc8fe107ba299c61490230ada0ec44e7804b004e2cbc01b81cb1c8a147428a8c13045e0804001402797e2166c00082d302ea006403e8be5017e02bc06c83090a2e003c1d48bef18521f8c533808707ba408c5f6892b14c223e47d18e851b7619241718e3101e618147618bbf023604147f08061089e05bc01486db130a0a3c81b8da5071e009c09b40af80fa2f940078be702f22fda035c2d3015d003e00c807d17ca02fc2cd82d302ea03845fb830907520ed45f781170f2e03ac2198b37045a003c2cd8bf105a62fdc18483a9003201f45f283b5022e2ef45db821d07ba299c614806a801f086c00782290e82126401a8a6701fe203420a8047029604ec05e833681ff05d40148b370b362fc418483a917de145c043816481d72fc42cd80e105a60c240ba80290a2e0ea45f682d302ea2fc44958b37043a03b4614806081c308742cd8bf105a60c241d48175003201f45f280bf01c203645f58bbd176e2fb41ee8a67185201ae5f78bf10612145c0ba88f914c20f1c4958b37010e01ac4618a7912de231c3b3896d068e0acc0ee88af0b51038603e8be517e2006405f859b05a62fdc2048c0d061205ac28b83a9076a2fbc08b8797045a02e45b1821b1462014c1a580ff15ad02e62cd8bf105a62fdc18483a917de0ed428b8175166e147c007822900d213cc24c803514ce0f9c1b58a4310d6231c47c808701c20a9203ec21d05a602e45fb859b17e20b4c18483a917de05d461483dd076a0edc28b8019005203ac5f88bf705a6299c0ba859b0612145c04383a917de298447c802918520f7403e8157166e0e3404288f517da05945868add02b20d2430c8ac904ae0782075cbe705be1ff407c8159016e063403040b997e2299c2b6859b061205d4614858d07ba0edc28b8087017202a45f680d902fa2faa05cc01917e2166c5fb83090a2e0ea45f783b5076e2f9c16f87fd01f202dc1258bec815305d459b8bf10b362fdc184851707520ec45f78a6111f20ed41db851f081230340bb816b01c20a441b5826716ee2b5422684e501d6143c5f58511090e0e6405c40158fe600f2006cbed003205d45f880d9001a0edc05f80a9002903562bb898d0c3502667be8f7b0b7208945f8800103262a7401f813305ea159c2b683a280cf2f9c00c803d045202643f8806701aa2dc20c3cfb91f9a3f3c46d84e914823e8c1df8c0f029904be58f8e85026a080412880b080b30fbc097403d831214a400c8bf1017e016421986770cc204343188341065200f20bcc4cf02f106167dc851f0a4a041c5e388b082cf05d459b8bef17e2298447c8c290b120ec430d87c9047504c6098891682b70edc1da801909a23b0c5f880011d0a0d7c1648bbf025202ac7d1859f043a3ee416f81790ffa01fc0a384f7038a056c4bb8f510a1a08e458f809f11e2059a0c1c3b5076e3d9c5f88bf7000202ac7d18bef204600647428fe117ca36ec268864902f63b0c17186050286040c5df8149027e273c0838a931ea202c204fc0a7013d037e62a80de82f706cc06580f282f3006437989ec82ef2fd42cd895482eb2fcc16980ec809f06b40278bee80df391c0378be71c622fa472388dd02ed00867238020813b04ac3b3809c82e32fbc5308bbd135e2f9c5f988f9166e26cc1d880910a6a186c50c83eb0ece226c4488acb02e21082032c7a100c905b607880de80ef01dc5f341679d8605b41c5877f18aa0e5c3c9812d032a2d247f08a9282a71a4c0d3804b02cd01d6742820100e9015e02b8ae502a505ce1298c6104b905a6078805682cf18e46d2403f8046006c01f413f829a2b9402b403b8076045206fc9cf11662a4c0834051843a2fb40b38be505fe2fc409f8051014e037a0b3cbed150e2fc20afc1ad02be0a120b1cbe91c8a0dc20b0c42f08260cd20afc0ab1f45041e81a8bf517e6408c2bd810682af2fcc495814f91f20212063cfb91eca0b1c058814d018d04660f681190461028e0518be482873a6420b41419d3200460088b9d0a7a1cf209fc435150e282a05dc0bb01b104e6609848281bf167c533882507de06740b180df0d9d035616f81fd178101960c2819901aa01940eb819e826f3d947a8801d0162031e4e780c6820f1e4c08340c78f26031a083c223025901e60e4807911c63e941168f64818f089c0964081839e06540964015818e005404040138026041c5f540d581aa05a2096c0d502e9047e10e811e822f04b45f5400b822e002a07ac2d301e904ce10b8212826307945f4412f844a2a9a094c303048d044610e88fe816702cc51741038c0a0adc0bd40e18ece2cb41a340779c5e01da06ac15f0479001e7238be9000e3a141af40b381660062069c8b5141209fa016c02d0ba1030605782ae8177031c0fb400180020062051c1fb142e0a7a04fc8fb178e2b0c177405597ce226402a409197de286c2f6408f85162a14047841f076101d647180ba80e32fa4627817880632f9c216843101220442010c1a7041e0c3a00ecbed0a563d947a88fb9163e04e40a984e9045500465f8802117d2195c5f3801901660b4c038888111162fdc5fc81930062089403a800d001e004406480d3021a19843948047003a061c526808714cd007603a802117d2195c5f3807117ee064c00c80c9001a003c5fc80b30062034c3308729008e) (ReplayFast.packedGroup 6 0x8747be8f7b134e1e3c00c803f05fa2edc13d400d82ea2fc40008e851fc23ee400c82d3001e2fdc006803717ce38c44f082e30302005c10e80ab0b3e03b45f78fa320460b2402880bf03be19dc56c81290ffa2edc5de8035023e3b0c2a783b91c8a2efc7a8850d0a0a0e8447c86dd013e054c62a814302d9014600c8bf1000200dc5f382df17ca0874169800f17ea2fdc0068017104a0edc3fe80f914ce15b40558bef02ea30a41dc8e851c6227841718181059236e403683a11d3203cc44180ed20463e8c7dc8fe114c223e426980b712f2186c7b3826d0b5e05542a7897704ba3d442828239050e2c7c607813f139e041c0c28a930dda031407784ec809b2fac0c98a2480972f9c5f880010722009424d4037806e0bdc10e800d17ee0b4c00c817517e202ac2cf810b17de012c3cb88b510e6034c5f28b83051a0a2c1448287017e10cc053871f00a6013439180690546299c162854f000a0cec0b08595010e0faa025c59f17d6016451f4037806e02ac5f7403781562fc40008e85009639141af80371c5e278415c86051fc20b4c007821d1552408c03089cf020e2a4c7d180511d862efc042814302923d44058405180f6017c028807d05a62fdc00c81750076167c0998059835206ac02c405f85a62fdc006852508ca0bd47d18fe105a6003c10e8aa9204601844e78107152600347dc8ec3010a017c5f880011d0a012c722835f006e18147618bbf016a2fc40008e85009639141af80371c5e278415c86051d862efc03e800f17ea36ec0a180ae80bf22cc7e68fcf11b629041df805e816b01dc0a4408594ee017a03dc2d3043a15b4533405185a60874028856714cd01461cf80511d86017e5f880011d0a012c722835f006e38bc4f082b90c0a2efc7d1807d0f2e2ef45db8fe105a6003c5fa821d1552408c03089cf020e2a4c32b8fb90286017c7b38b45023222cc60780af02fe36ec09c405f97e20004742804b006e38bc4f082b902863a64722835f0c0a2efc7d1807d0f2e3f84169800f17ea0874554902300c2273c0838a931f7205d40a4807b1166304c3788fcd1f9e36ec6d28b37148228ec3fa81d480a30b4c5fb821d00a206a40d5873480a308741698c29001e2fd403e803700323e8c7f08aa9204601844e78107152600347dc854f00a222cc5c0800f17ea012c71789e105722fc40008e450cae3a145f28db900be304c0578135028101f65f880011d0a012c722835f006e18147f082d3001e2fd45fb821d1552408c03089cf020e2a4c00680191f722fac76282d1177e02ac7d180850f32095c3ca8af101ea28fc0848be51b7201dc5338c290a9e15b417a807d05d20142042c2d3043a299c5f880011d0a012c722835f0c0a3b145df8fe105a6003c5fa821d1552408c03089cf020e2a4c7dc817511f22cdc2bb861b0ece16145f88a611f463d4404d830702ae15cc0848f671166021c58f80b480fb22cc0a480b71ecd01460ba8bf1178e035c2798a6111f20dac042403785a6003c5fa8bf717e20874554804b001a05d402882d3001e2fd45f8821d155205d401b836b01562cdc5f7844f11f21f2430d8c28806f02ac01b8bee80a32fac469819317ca299c1e8854f0aee2fbc2858a6111f2186c04287670f6a1f245298a470fea08ec3d9403780fa3b0c5f88caf1fc20b4c0078bf517ee000410e8aa9204601844e7810715263a140258e4506be003400c81751ea22cdc74c82c900a202ec49580e5006d02ee3cb82d3001e2fd45fb8bf10002087455490230096391400681750af640d47dc8e851ece20940c1815b026236e40d881b3028502be3cb8bf102923d9c4b98241019901f6169800f17ea2fdc5f8821d155200340ba80ab0b3e2fbc53088f900fa0dac1b48085006901f65f880011d0a012c722835f001e2fd45fb801915b218145f287970fea02ac7d18bef001a05d401d8099166e3d44169821d195e3f84554902300c2273c0838a931f7204c42b988b3181e01f47b38b1f1d32014203ec28102a10186030804b05a62fdc7dc80191ea22fc40008e851c8a0854762838b06be3a6416480ab130601447d18db90dba06cc0a6814301e101860ba8b371ea22fc40008e85009639141af8215001a003c5fa8bf700323ee45db8bbd0f2e02ac5f78fa314c223e404d8e9905921dc402886dd18aa061c0f68b1f168a3d9a028cbf1000214f47428bbf0c2e3b0c44182b9036627846dc8ad91c5d012e0078bf505a62fdc014800d045a02ac5f7402982ea2fc45f58225036e299c1e88a5b0aee2fbc530814e801b003c5fa8bf705a600640ba8bf117da0874554800d015602ec5f58caf0052014401b402997e2000429e8e851d32062c0ba801901763b0c0078bf501563e8c5f7800d05a60874554902317da15ec81a8fe11c8a0d7c1648bbf023a3d441348029018d00de5f7859f17e224ac53081011006055a014cda50442050a013c1150399003600c82d317ee2f9c0148bf1043a2fb42cf800d1b762a1c1e3400d97ce003c5fb801905a600a45f8800101563e8c0068ec31d0a38c44f082e3043a2aa40798605020a2efc0a18026805305d45f581150609009e811817517ea15ec81a8fe11ea2031a007c21d015e2fb45f8800100320b4c0ba807d17ca02fc06c8beb17ee003c2cd8309076a14ac7428dbb0c920b8c71880f31d8604143028bbf003a))) (q (q (ReplayFast.packedGroup 6 0x2fdc0028beb0b720064168822500220af40d481ab00122fd41f8400982ea00145f585b900320b4400d8be7044a004415e81ab00122fbc47c8bf114c200344d78b37001600145f8801b17ce00645f585b9044a00440e682d104e60bdc0898175166e0af40d5800917de298447c809b001a26bc01182650842003c1d8400b801625e46144023824a0272004c00500120062008c00517d616e4011800517e200645f580c3001a0b942dc825f044a05d453088f90022299c006817517e2109c00d8be717ca1ae45418b370aee15d42b880910b0a186c14f8767075a0bec2ac402387a22fba00dc00517d600641688225001a05d45f8800117ee16e418b8193060a004c064825f002e0a6c0498b67028e2fbc53088f9003615dc4bc826102e5006e5f88001044a0b4409e855c8023001407b400f83520fbc401400b82ea2fc400082590c860352004cbf100022fac168822518162fdc4728265147e06a43594005801a02ac5f7801b006e2fc4000801b05a612748118fe101562fbc74280051d86002c6dd8bf7001a2a6c5f6864905c63d9c0818fa31ea218145df8b1f176e2ef40ba89b3001204a4088821d0b3a15742b68abd181e015c4e78577135e2f9c00880cf0f2e08b4471800f02c605c45c68a930e9a40dc1358052803700340558bef153600147618bf100023a140058dbb17ee2fb40bd8143000a3b0c5f880011d0a002c6dd864905c602ac5f7800d0c0a2efc08186411f460b4c7a88fe102d2003c54983d701da041a008cbe7045a01da007c0051d862fc40008e85001636ec32482e301562fbc0068a9b0c0a2efc7a88fa301e23d9c4718009177a013c0078b8c8017002400c8bf7001a004432c802b002e00b400c800d002219640158025001636945fb8bef005e408c7a880051d862fc40008e850016369435e82e303020e2c0068bef15363d9c01580090022196400d877f00462a0c0288fa31fc218145df8b1f181e04fc4e781071526013c5c6814311c500965f88001004a00d2017c0d101960882005cbf117ee003400886590056005c00c80090cee008c0ba8427116a00141698a69087203740168bef005e2fc45348023001a05d45fb80190012004432c802b002e00b40058bef01ba109c45a8005177a2edc657879700c603f444c822d0fea036c16b8bf114d200340ba89b310d212542838b4a805f012c01782ab0ffe2fc402480ac805f0dac5f88bab02ea02fc3368c29037500b65f8800101260912015cbf117ce003400880ab043a1e5c16980ed02e230a2011c00d17e2145c4d78bef0aea30e2008cbf105a62fd400885170b3a0c22008c02317e22fd40068a8305a608742ce81210021008e1698bf5004615d40a2402397ce2fc45fa800d00120b4c5f78a9b00ba05645fa8bf717da147c1698409181a0d2401680b916c500265f882d3001a05d45f2800917ce08740558bef135e2a6c5f6802f000a3b0c5f880011d0a36e432482e3001238bc0798605177e02ac7d18f51028606041c586dd001a2fbc32081691fc203c454d8f6711c62fdc29e8e9917ce2fb411680fb1686057c54983d70cae3914609807517ca017453089af02ea26cc59b8797116a2a0c5de8bb7195e1fd401581250256028413e869700e2369453785bb06c205741358022805f2fd42ce849d0b1a15742bb856d010e02a2015cbef17ce2cdc3cb8be5116a10842c584f1054a148c49e899f134212546084009801a2fc45f28a8305a60874004859d02420ac40084009843a0b4c5fb8009032e063c39a4011878e2fbc0288bec801302ac1698bf1001a2f945fa865910c2408c0008e851b72192417188b5000a3b0c5de8bb7195e00647a88bf71fc22fbc7d18a9b00ba05ec7b3860502062efc58f8009181e04fc4e781071526013c5c6814311c500260ba8bef11f22fc4530800d135e2f9432c8001043a0b7c5418f7d007e020c49d8577010e25dc19589f8800b2fc416980191ea22fdc0068009110222240178be51b7200140c98011003202cc0aa8bf1000208941688c0b000a024c006800917ee064c1698a9d005e2f945418881110e05d4131826504de022c4728bf501b2198415380410072109c1ad8047014500465f78a9b00ba2fb47b3836b141e05640bd802b1d322fc40008e851b72192417181810c0a1dc404c877f1c8a14f45fa902317de00344d78fa317ca08940ba8fe11106185c58f8c0f027e06fc0278b8d11c600446098e3102621fd40b34005815605d443d888917ce2cdc02d800d17e200bc5f28a83110200641688009044a2ef45db8caf00022fbc4d989af14c207ac02e83b10b1615dc04a84f104aa01cc1f58155000a10ac02a8471092a011449e80e9024e1b8a017c88910f60064168800d001208945f88bbd176e0b4c5fb817500022b645c08be703562cdc044805b17de26cc4d78a6103d60ec42c58577012a09540aa842b00aa11c4407880b13fa1254022842501d224f401740238492008c81b8064804705d42bd808080372fc4000821d02ea23e453089af00320b7c011801b007e020c2c18577011a176c51083b080a72f443d082370259014638285bd15a900de54d8bed17e22fdc28f89af02ea0b4c0358c290e3a03041d889fb0e0900d600b8096801f003454d8bed00322fc44d78175015626cc0078577010e023c1df400f8046006c5f880010b06) (ReplayFast.packedGroup 4 0x3b0c7428007061e18145df8a61056e3d4436e800f1b72304c5f388dd0016408c7f080f1027e273c0838a93025e3d9c1be838101490046002800917d22fdc001822d17ce03ba007cbe700323ee45f88bf70016408c0028be900023f8401e801500ce024c7d1803301bd000e5f8817500062fb40078bf50af640d40068ec3000a001c0008e850042040c3028bbf02863d947a88b1f17da14ac0048bf70016408c0028be91fc201e409b400f97da2fc4004859b0612145c138800517d2038c5f2400397da003476180191f722fc40048bf70016408c002800717d205d40008e851fc22f9c0c48605020a2efc007859b0a4207047a8801d0612072c53088f90a56273c1d4817d12c23e8c5f28dbb1332007c037804316e2000a007c00d1d86003c5f6800902fa2092007cdbb1ea22fc40008e85000a001c3028bbf00de05d45fa857b206a041400590231fc2031c0558fa2801b00640048bf7000a2fa40ba803b05a22bfa004c00b000a2fa40ba8bf117d6089400c8bf70b7206840048529039a0bac0098a3f0192072c52d800f14c223e42278045001a299c61480290ace15b430d8be702aa048c01881d303b201fc330804d06820e52007cbeb17ee16e41e88bee801b00145f480e6801708742de8aa8801300145f4817517d608942dc8026800b)) (q (ReplayFast.packedGroup 2 0x26bc0ba800105a6005c00c805d14c223e45f28553017e19dc08689fb1756024c614810e80070b4c5f8800917ee00145f480011d0a00347618003045a0c3c0a1800500122fa45fb8003045a2f9c1bc800701563e8a003cbf1000200245fb8003078200441b483ef08ba19840028e4717d208b471885e5001a) (ReplayFast.packedGroup 1 0x2fe40008bef015500060008bed00122a6c001400185a62fc40048bf7000a2fa41168be7038200240028be917e22fdc1168be70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040400000020000040000000000000000000040480100000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040400000020000040000000000000000000040480100000a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040400000020000040000000000000000000040480100000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 76, 87, 90, 98, 182, 205, 234, 242, 251] 0x8040400000020000040000000000000000000040480100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

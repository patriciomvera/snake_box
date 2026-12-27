import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xfbdf03de)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1568fc)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x12a64d276)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021f43c861) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x112e1e26a)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1de1fc3782f) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x149e8c288)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x108e0a264)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea1b432863) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x134e6227c)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a626c49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x11ee3646a)) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0x14c868)) (leaf 0x5b036)) (.fork (leaf 0x1d22a452829) (leaf 0xf25dd3b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 28 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 31 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x101dfc260)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be1fc3085f) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12fe5827a)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1922a444885) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x11862926c)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1546a128e)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1822844e821) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x10ce12422)) (leaf 0x19a31442845)) (.fork (leaf 0xda1ac3182b) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x13ee764ea)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1ae2644b887) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x124e42482)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x150870)) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1e2304588a9) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 40 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 33 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xfe5f525e)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x2b5)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x12ce524a2)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3105209411821441004) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d42a835) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x14fe9828c)) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x10ae0e264)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xce18c23827) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x140850)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x121e3c272)) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a83d) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14e86c)) (leaf 0x73)) (.fork (leaf 0x1d62ec5582b) (leaf 0xf4de23c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 22 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(start h 2 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 25 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x105603262)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x13e84c)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13a2344280d) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11be3026e)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x14a864)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ca2d452885) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x10f617268)) (leaf 0x1ce32463847)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1438d6)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13a26c4988b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x128649276)) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xd0599244))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x1538f6)) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0xf95eb3d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 27 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xfcdf23e2)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x18c7112ae)) (leaf 0xc216410819))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x12be50278)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12621441803) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x113e2043e)) (leaf 0x19e3346584b)) (.fork (leaf 0xf21d432835) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x14ce9228a)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13a26c4a88d) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x109e0c264)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xd219c31847) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x136e6627e)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x13a2644a893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11fe3846e)) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x14d86a)) (leaf 0xc3)) (.fork (leaf 0x1762b45582b) (leaf 0xf3de03be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 21 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 38 4 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 31 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x103e00260)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842f821) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x130e5a27a)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13623c45883) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x119e2c26e)) (leaf 0x1aa34c49853)) (.fork (leaf 0x1f22043c875) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x1576a7290)) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x10de14426)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x141e7c284)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x126e46274)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x152874)) (leaf 0x11221404805)) (.fork (leaf 0x16e2d4598a3) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 23 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 30 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1005f925e)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x2bd)) (leaf 0xfa1b41e82d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12de544a6)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19226444887) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x11662526c)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1478de)) (leaf 0x1fa3d47687d)) (.fork (leaf 0x14227c4d88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x10be10266)) (leaf 0x19a32462845)) (.fork (leaf 0xd219424829) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13b66f280)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a25442815) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x13a844)) (leaf 0x1f236464899)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14f86e)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x17e2c45788f) (leaf 0xf5de43c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 22 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(start h 6 (by decide))⟩,(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 29 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 26 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 39 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x106e06262)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1a432863) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x133e6027c)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1a626c4a893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x11de34270)) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x14b866)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e29c51827) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x11161b268)) (leaf 0x1b2324638c5)) (.fork (leaf 0x1da1f43682d) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x144858)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x13a26c4581b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12964b276)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x1b21842c819) (leaf 0x15587a)) (leaf 0x12223c0880f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0xfadee3da))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 37 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xfc5f13e0)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x15787e)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13c848)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021e430841) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x11361f43c)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1e43a855) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1458da)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1422744d88d) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x10960b264)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xde1a433863) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x13f84e)) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11f63746c)) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f43d875) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x1656c3298)) (leaf 0x60040)) (.fork (leaf 0x1d22c454829) (leaf 0xf35df258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 21 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 28 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 31 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x102dfe260)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc217c2e821) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13065927a)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13783e)) (leaf 0x1ae35469853)) (.fork (leaf 0x1f22043c877) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x1488e0)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c62cc528a3) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x10d613424)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x142854)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ae2644b817) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x125e44274)) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x151872)) (leaf 0x10a20c02803)) (.fork (leaf 0x1e230458831) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xff5f725e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x2b9)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12d6534a4)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x115623444)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1e43b857) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x150e9a28c)) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x133836)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219c24829) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13a66d280)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x16a2744a885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x122e3e272)) (leaf 0x1b235464899)) (.fork (leaf 0x1fa2043e83d) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x16c6d129c)) (leaf 0x7e07c)) (.fork (leaf 0x15a2ac5288d) (leaf 0xf55e33c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(start h 4 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 45 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 61 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x105e04262)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac33863) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13365f27c)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x138840)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x15e6b5294)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1161a5) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x110619268)) (leaf 0x1ce35c63847)) (.fork (leaf 0xda1942682d) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x145e84286)) (leaf 0x1f23dc6c879)) (.fork (leaf 0x13a26c4981b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x128e4a276)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xc216424819) (leaf 0x154878)) (leaf 0x11e22c0780b)) (.fork (leaf 0x1762dc59833) (leaf 0xfa5ed25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 37 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x12f8ae)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x18ff182b0)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x12c6514a0)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x18a29446885) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x114621440)) (leaf 0x1d63346584b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14685c)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ba2744a88d) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x10a60d264)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xde19c31827) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x137e6827e)) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2744a893) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x120e3a272)) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec2e83d) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x168eca29a)) (leaf 0x6604c)) (.fork (leaf 0x1762ac5182b) (leaf 0xf45e13c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 35 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 25 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 38 6 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 32 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 46, 30] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1318b2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x13165b27a)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15a27446885) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x11ae2e26e)) (leaf 0x1ae34c49853)) (.fork (leaf 0x1f22043c869) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x15aeae55a)) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16a2a452885) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x10e615428)) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x142e7e284)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x13b846)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17aeee2a4)) (leaf 0x9a11406805)) (.fork (leaf 0x16e2d459833) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 48 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1308b0)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x63e)) (leaf 0xfa1d41e835))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x13d8ca)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19226444885) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x11762726c)) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1dc33837) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x153ea028e)) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1822844e899) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x10c611420)) (leaf 0x1ca32462885)) (.fork (leaf 0xde1b435863) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13be704de)) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e2644b893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x124641274)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1fa1f43683d) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1706d929e)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1e2304588ad) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(finish h)⟩,(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 46 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(prev h 26 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 39 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 33 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 54 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x132834)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd219431845) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13466127c)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1a626c4b893) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11e635270)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1f61f43d83b) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x161ebc296)) (leaf 0x42004)) (.fork (leaf 0x16e29c43827) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13583a)) (leaf 0x1b232463889)) (.fork (leaf 0x1de1fc37867) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x148e8a288)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d81b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x129e4c276)) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3e861) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1857032aa)) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ea2d459835) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 43 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 34 6 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xfc5f125c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x188f0a2ac)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x12a64d498)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021f430841) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x11361f26a)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1e43a865) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14585a)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1422744d895) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x108e0a412)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431845) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x134e624c2)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4d893) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x11f637270)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x14c8e8)) (leaf 0x5d03a)) (.fork (leaf 0x1622a444829) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 21 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 34 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 28 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 25 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1025fd260)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1be1842f81f) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12fe584ae)) (leaf 0x1f23c474869)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x118e2a26c)) (leaf 0x1e234466851)) (.fork (leaf 0x1f21e43b875) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1546a1540)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c62ac528a3) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10d613266)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13f6774ec)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x125643274)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x173ee02a0)) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1e230458891) (leaf 0xf75e73cc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 36 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 55 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xfedf625e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x2b7)) (leaf 0x620b414825))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x12d653278)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11562326a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b867) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x15069928c)) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x10ae0e41a)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1408d0)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1aa2744c895) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x12263d272)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43685d) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x14e8ec)) (leaf 0xf3)) (.fork (leaf 0x1da2c4568ab) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 22 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 45 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(prev h 25 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x105603404)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c619431823) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x13e8cc)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11c63126e)) (leaf 0x1b235469895)) (.fork (leaf 0xfe1f43d85b) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x14a8e4)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x10fe18268)) (leaf 0x19231c43847)) (.fork (leaf 0xfa1b43282d) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x145683286)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762744d893) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x128649490)) (leaf 0x1fa3746685d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x17e6f52a6)) (leaf 0xd212414809)) (.fork (leaf 0x1762d459833) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 24 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 27 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 42 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 34 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12f82e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x158900)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x12c651278)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14a23444885) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x11462126a)) (leaf 0x1b63346584b)) (.fork (leaf 0xf21d42a835) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14d69328a)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2844e895) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x109e0c416)) (leaf 0x1822fc588a1)) (.fork (leaf 0xd219c31827) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13766727e)) (leaf 0x1e23b4688b1)) (.fork (leaf 0x13a25449885) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x139842)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14d8ea)) (leaf 0x64048)) (.fork (leaf 0x1762ac5188b) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 22 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 38 5 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x131832)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x130e5a4b2)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a23445885) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x11a62d26e)) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e43a869) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x157ea8290)) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16a29451885) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10e615266)) (leaf 0x1ae32463887)) (.fork (leaf 0xd618c2582b) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x14267d284)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x126e4648a)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1528f4)) (leaf 0x5a09406805)) (.fork (leaf 0x16e2d459893) (leaf 0xf85e93d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 36 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 33 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x130830)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x2bf)) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x13d84a)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x15226444885) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x116e2626c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc2b837) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x15369f28e)) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x10c611266)) (leaf 0x1aa32462885)) (.fork (leaf 0xf21a424829) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13be70280)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a8c4)) (leaf 0x1f236464859)) (.fork (leaf 0x1fa1f43685d) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x14f8ee)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1e2304588af) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(start h 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 46 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 39 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x107607262)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xea1a432863) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x133e604be)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a62cc4a893) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11de34466)) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x14b8e6)) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2bc53827) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x111e1c268)) (leaf 0x1b2344648c7)) (.fork (leaf 0x1de1fc3786b) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1448d8)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12964b494)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1021fc3e879) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0xf216424819) (leaf 0x1558fa)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ea2d459895) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 31 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 34 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xfcdf225c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1578fe)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x13c8c8)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11621441803) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x113e2026a)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1e43a835) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14c69128a)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x10960b414)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee1a433863) (leaf 0x1fa3b46e8cd))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13f8ce)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x11fe38270)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43d86d) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x165ec4298)) (leaf 0x43)) (.fork (leaf 0x1d22a444829) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 21 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 28 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1035ff260)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc217c28821) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1306594b0)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1378be)) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e43b869) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x156ea6290)) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c62cc558a3) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x10de14266)) (leaf 0x19e32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1428d4)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e25c49817) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x126645274)) (leaf 0x1f636c6989b)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x1776e72a2)) (leaf 0x5209404805)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xf7de83ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 36 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xffdf825e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x2bb)) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12de54278)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12e23c44887) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1368bc)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x14785e)) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1338b6)) (leaf 0x19a32462885)) (.fork (leaf 0xf21a432829) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13ae6e280)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1aa2744a885) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12363f272)) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x16ced229c)) (leaf 0x7f07e)) (.fork (leaf 0x15a2944682d) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x106605262)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0x1021f43c875))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13365f4bc)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x11518d) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11d633270)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x15eeb6294)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2a453827) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x110e1a268)) (leaf 0x1ae31c43847)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x146685286)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x128e4a492)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xf21842c819) (leaf 0x181efc2a8)) (leaf 0xda1341680d)) (.fork (leaf 0x1762cc51893) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 37 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 31 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 49 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 34 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xfddf425e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x2b3)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12ce52278)) (leaf 0x1de39c718c7)) (.fork (leaf 0x3105209411822042804) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x114e2226a)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1d432835) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1468dc)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x10a60d418)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xee19c31827) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13866927e)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x13a2644a885) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12163b272)) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1696cb29a)) (leaf 0x78070)) (.fork (leaf 0x1d62ec5588b) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 22 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(start h 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 25 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 55 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x104e02262)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1c619c32863) (leaf 0x1021f43085d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x13165b4b4)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a27446885) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11b62f26e)) (leaf 0x1b634c49853)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x15b6af55c)) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16a2b452885) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x134838)) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x143856)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x13b8c6)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x153876)) (leaf 0x11e21c07807)) (.fork (leaf 0x1762d4598a3) (leaf 0xf8dea3d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 24 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 36 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 48 7 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1015fb260)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe1842f81f) (leaf 0xfa1ec1e83b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12f65727a)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x13222442809) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x117e2826c)) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x153ea053e)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x10ce12266)) (leaf 0x19231442845)) (.fork (leaf 0xf61b435863) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x13e6754e8)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13225c49817) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x124e42274)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1706d95b0)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1e22c456831) (leaf 0xf6de625a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 23 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 46 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 40 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 54 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x108609264)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd219431825) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1346614c0)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11ee36270)) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1626bd296)) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1358ba)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1de1fc3784f) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x14968b288)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x129e4c496)) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3c861) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x15687c)) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ea2d452835) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 25 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 43 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17025afc5570aed2d662e581b303ca071a513c945163a251a58dc80b163620325a6cb490e8e2d345134b49968a2d245ac4b4d96922d3438b4b4596ba2d1437a4b49968a2d2437c4b5d8dda1bbc5adc06d0b7e0d6403985bc96b31c4c3938729153a1c325a2cb45145a1b925a2cb45162e1b525a2cb41168a1b125a0cb5716821aca5abc6ab0d5a2d4602685bf066201242de4b4f968e2d3c3cb4b478f122c843c54b4f969e2d345a4878516aa2d1c39587150e2e1c0c37b808d0dd92d1e58c8b4f16822d1458b8b49145a1e145aa87870ee22d4c3ae8745168e1acc3628b510daa1b9437c4b558eea182c38e4b538eea1d34307874e96a32d045a28b17145a1dd43a287470e661cd43938713168e1acc36286d50dca1bd437686ef01620e0c2df4b478e6a1ccc3ba86ab0d5a02cc1c285be969f2c645a7877296331d9458c8766969f2d3c5a48b4d0ec21d8c3a6874f168e1bdc38b8a270e8a2d2e399860d0e69289e513872a968f1d3c3a686ed0c0a1bba5a6cb49169a1bf25a4cb49145a1b9a5a4cb49162e1b5a5a4cb4516921b1a5a7cb41169d2d165a08b450d692d065a08b150d412d065a08b43167a1a2c34686830d0a19d4330865b0bd219725a7cb4f168a2d245a68a2d162e1d2c513872b0e921cd439986b50d8e1b5c37386fd0e2e1bdc37c86ed0dde1b9436a86c50d661aac35680b5071216fa513cb4d16822c545a28b49162e28b454e8a27167e1bec34587150d421cb435a87110d8e1bdc36b86e6969b2d3451686e8969b2d3458b86d8969b2d245a686c896932d145a486b8968b2d1458a86a2968b2d045a2869096832d0c5a08676968719bc5898670967f2cfc38e4b4f969e28b458b8b4d16922c545a2872f0e621c7454e8715144e1bec37486d90d921ae4351868f167f1a0c2f88684944f1c7437686030ddd2a7638e87030c0e1c125a7cb4f16922d345168b17162a2d0438c871b0e061c1454e86a30d721b2436c86e90df61bf437686e70dae1b1c35a86a1144e19dc345808f0d05289e3378a270ce12a765a28b410d1e1a443428677153a19c25a7cb4f145a2c5c5a68b49162a2d145a08b3d0dfe1c0437686e90db21b2435b86b90d561a8c34786910d0619e4007865b0cc12d2658a8b490d492c5634c8b150d352d3e5168b4f0dd528b636e8b1f0dbd2d3e58b8b4f0db52c5e3668b170d9d2d3e5a68b4f0d952d365a68b490d761af435586a50d3228b434d4b4f969e2d3435f4b4f969e2cfc3544b4f969e2d0c34b4b4f969e2d1c3404b4f969e2d2c3364b4f9436286432c4b4d967e2d243534b3f96862cfc34a4b43968e2d0c33f4b4796962d1c3354b4b9432285c32b4b49967e2d143494b3f96862cfc33e4b43968e2d0c3344b47942e285432a4b45967e2d0433d4b3f96862cfc3334b43942a284c3294b41967e2cf43324b3f942628443284b3d9422283c3274b3b93ce17444f24b2f965e235a59ccb2f11a92cde59788d2966b2cbc4684b33965e233a598c8cd165f171c4654b2d801218d40054b2b801218cc0054b29801218c40054b27800a18b40034b25800a18ac0034b23800a18a40034b21801218440054b1f800a18040034b1d800217fc0014b1b800217f40014b19800217ec0014b17800217e40014b15800217d40014b13800217bc0014b118ba617242f14b0f8ba2171c2f04b0d8b92174c2ef4b0b8b8e17442ee4b098a56002a583c52900152c16293800a960714440054b018a1e002a57fc50d00152bf6285800a95f7141c0054af98a0a002a57bc50300152bd6005850100112bce00584ff00112bc6273800695df13940034aed89c6001a575c4e1000d2ba626f800695cf13740034ae58996001a571c4c9000d2b86263800695bf13140034add8986001a56dc4c1000d2b6625f800695af12f40034ad58976001a569c4b9000d2b4625a8006959f12cc0034acd8962001a565c007095e0012564c007095a0012563c00709560012562c00709520012561c007094e0012560c007094a001255fc3d900052af61d3800a95770e940054ab98746002a55bc39b00052ad61cc800295670d140034ab18686001a557c341000d2ab619f800695570cf40034aa98676001a553c339000d2a96194800295470c9c0014aa1864a000a54fc32300052a7618b8002953709ac0044a9984d2002254bc26700112a5613280089527098c0044a9184c20022547c25f00112a3612e8008951709440044a89849e0022543c24d00112a161258008950709240044a81848e002253fc245001129f6121800894f709040044a79847e002253bc23d001129d611d800894e708e40044a71801208dc0054a6f801208d40054a6d801208cc0054a6b801208c40054a69801208bc0054a6783fa0012532c1ef0009298e00281eb000d29860ef800094bf07740004a5d83b6000252dc145000129660a1800094af05040004a55819a0022529c0cb001129460648008949f031c0044a4d81720002525c067000929260328004948f018c0024a4580c20012521c05f0001290602e8000947f000402d8002947b000402c80029477000402b80029473000402a8002946f00040298002946b00040288002946700040278002946300ec0004a2f80720002516c037000128ae01a8000945300840004a27803e0002512c01d0001288e00d8000944300640004a1f802e) (ReplayFast.packedGroup 6 0x31ac2758cf499f713ac64e4cf389e233ca67ccb5100960e3a67bc075161533d65588b0c99e714d42d24b818bae2d3615a85c296df2ee417685b8967b2aac5568bfa953b0f9c2044b558366173258cc37306f62c3258ac5bd0202041400a4b5785660bd25a9c40908060fa42ac8c38967f2cfc3914b4f969e2d1e5a38b53168a2d745168b1716822d5c58a8b430d121a0c5be80930e052d4e5a98b4916321e045aa872296a72c643c18b890f022d4c3ac4b3f967e2a745be8724967f2cfc5a18689162a2d5c5a08b17145a2d7454e870896872d0c59e8b6d0c9619245b7865b0bca197258ccb19169a2dfc39a873317021d34306874e99e3206c0a4881c99df33bc2e18cf10b8a229c0cb88a499df33bc2eb88a7088e2292678c8a719062292677c8a719022292676c9651646259a675cceb0b7e263c106898c99d7263c5fa898c99d326c459489b299cf270c2e78523138133964e48b2d1395338667085c319ca17544fd8bb113f133964fc89fb19c2338e2c685c299c327ec63389f899bf27bc5dc89f0999315746644cdd8b9e147c2a94cdb877a176a66ccbb90ace2e9a66bc0fb01e6176266ac8d908b2236a669c8ed11de11cc23385da99a3155c2bd4ccf80fe02042ec4ccd80d201c46474ccb99120422664c59b05bd2fce102807117e532fe2e18435197d331e2e6832f08ae125a662cb271619330e1f681570b8133065038a08997f0f9c5fd4cbd93d215744f54c8b87ce322a573cae7161932ee0c485c2997303b407485d8996f170c0ce8157031132d6644810e996703bc07f8b0e98a707a46294cb184e62c3a657c0d70275328e65185d6995b04f42fb813a995701dc0f64ca98f560edc3d64c95992a04ea653c2070ba932962e684950c86124a651c567193d328658a8b56993f16dc2eb4c9991b2118446d4c9b9936326264ec35d06c62c3264dc5cd0c7e126a64cc4950b9931fe2d985d69907320c63f4c978b42175264ac5eb026d324e21d84410b86052c2e04c9187be0f740d74c8f8426085c5854c23875a308a646c0a5014e2c2a645c5c1086a104a524c5c3030a29240c44c8981ee03ac5874c8785c61752642c14b02ae1022641c19f087a170a640c19b0346171463fc4430b8131f6231846b186931ee26784d516192fc60568bf1161531e607880f50bb131de21d845098eb1704628817b010203c42ec4c738b7a0c5431d831098e300a403480a298df17040ab817a98db07542e64c6b872e16fa634c06900e22c2a633cc650586175a632c5870b1e175415e85c298c331842ea4c638baa1604630c52d0b45317e2908bb90af931760eb85cc98b72ee414b857c98b32bc45864c578b8231441f981570b85315626d8c4298a7128c2e64c5182f21702627c1870b8531361ee83e501b204d2625c5d70ace11042db4c4983660752623c5bf072a18f41c94c45826a04f45278a91161d310e28f857698830eac1f7840a987f175c2c2843b0b6d30f60e385ca987716fc1ca8641072d30e629f853b162130de0bb85c0986b0dbc1bb85da98670f742264c318b7a0cbc22b830e985f0b9c31382e4985b150429e8b10985718641724c298a42148c0844c278b82068c60f4c2581ae036406e85bd18470d542014c2182ca15742014c1f82ea170260ec5bd0bda306260dc2e90ba9306600985bc982330444b94c0f981e26f260bcc1112e9305660889769827303c4df4c1192de2c944b84c0f93722cac4dd4c0d97f22c341f5840897b32f644c34c0b97b22622604cbd91315301e4cb82211331301621a843b087a17042eb829702e9300e0a483e10221300610281ec97ff16fc1bf84e907252ff621d845297f710bc2e14bf9869a0d6c5864bf782fa17025fac4f709ea175410785cc97e72c8c14281ec97e30df405785c297df17141ce844c97db155c2ae8beb85be17525f4c2b505c52f9e0e585ca97cb10d42294be383ea172a5f0c5c50882114a5efc2e50ba92f762ab855d17b70b842ea4bd993062c9c4c24ba9879a2ea25ebc0c30b892a365468a9702752a3e5478a9902752a4e1788a9305e92f560a5818d02d12f4e06e816508052f4627484ed16192f3e06980eb02212f362da85d697970f9c2034aed8bae16c457685b697932a1c5874bc7865e12425e2c4d3099a2c325e1c25b178300c40834bbf86560e5a5dec5510b9d2eee18985bc977315c42b485c10542175a5dbc287051a2ed62d185d49767039c09a4bb1856e163c2eb4baf82762eb608c8121161d2eae17b85d697530f4408e8b1116562c3a5d3c2f50bad2e9622685c49747283450e4a27944e253a5d0ca2712992e7e513894a973b289c4a44b1b963620625cdcb1b102d2e6658d8814972f2c6c4094b95963620425c9cb1b101d2d3e5a787a8968f2d1c3ca4b91968e1e4a5c7cb470f212e365a3878e97172d1c3c64b1996321dc25c4cb190edd2e1e58c876c970b2c643b54b8396321da25a6cb4d0ebd2e065a6875c96932d243a14b7f96921d025a2cb450e1d2df65a2870c96bb2d743794b7b96ba1bc2516ca2d0dc52de651686e0962f2c5c3694b77962e1b425a0cb410d852d5e5ab86b096eb2d5c3574b15962a1a7a5b9cb150d392d0e5a1867496e32d0c3394b3d967a198a5b7cb3d0cc12db6507864c96d7114c2e24b69802a16f25b3c3e716c62d9614b85c096c70f9c1f98b6182f6)) (q (ReplayFast.packedGroup 6 0x1ec25c5c79f0f6d32f665e8b8a97072e0c5c54d139a262dde5bb8d3918233044605cc0b181330246758c139826339e6738d1719cb33945c68d15197b2cfc65e4b4396862d025becb4316f92d165a18b449b432d0c6d04d139686344a5bbcb4316ed34e65a18d3898232d0c6084c0b9686302a604cb43181133ae5a18cea98272d0c6094ce79686339a68bcb431a2d33965a18ce4971b2d0c5c64d159686345265ecb43197932865a18ca0967f2d0c59f4b4989fa0cda5a2cb45169136865a2873c96fb2df46d04ca199421ce25a0cb410e7136865a0873e967f2d0459f4ce199c2280a66fc9df19bd28b64ee8cde9a3334644eb4d1f9a3e28b25c9cb931459367e68f89a0944f24bc5134d49925e3522655c92d1a91338e481891696db240448b4b7392062462597cb2f11d5349e59788e89a7734ec4744d2d9a5a349a692cd2d1a49305e60b8d2496eb20ec4284b859076214a58dc7f1163534763f88d1c969f2d3c3ec4b89969e1f5a5bfcb7f17112d265a48b84994332843904b4196821c8258bca0514112dc632d8b7096f319745b84b3b8cb62cea5aec65d167533a667489d49a4334845ae4a2d9a42268a5bdcd21133933b6676899a96bb33b44cf4b4196821c225a2cb41168932865a08ca099c327dc6704cdf93c6337a68cc9ab1a31347e4ae8d1e9727256c68f4a279286289a6a4c941144d2e8649f8ba09a8f24f45d04b9f92762e7a69ac939173d2e7649b8b9c9a6724d45ce4d139a2623ca5bbcb7711c1344e5bb88dc965f23245974d3b918e2cba59cc8c5167133be4618b38966f230459b4b33917e2cda59ac8bd166934e669c8b32966322e45994b7796ee2cc269ccb771175349e44a8d269a4b224c6934d29912234a2691c88f1a5134ae4468d2a9a23222c6954d3d911234f269fc8871a7930466088d3e9a6f220c69f4b7796ee34da608cb77110934b64368d2c982f21ac6964d2f90d234ba60ac8671a5d34c64328d3097b3218c6984d4390c2350a6a2c85f1a85302e6058d449a83216c6a24b7796ee3502605c85d16ef2ddc41f4c0990862dde5bb882e99d72ddc4194b1b900e2c6a68ec80916352e6e4028b9a9a37200c5cd4b9990022e62607c7ff17312e5e3fe8b96972b1fec5cb4c1398262e52678c7f717292dde5bb8cf098271fe45bbcb770fbd339e3f18b7796ee1f1268bc7c916ef2ddc3d74ce58f662dde5bb879c971b2ddc3d04b918efe2e425c7c77d171d345668a8b8c97171de45c64b7796ee2e2a68acb770ef52e263ad8b88970b1d645c44b878eae2e1a65eccbd17092e0e3a98b8496ef2ddc5c14cbd8eaa2dde5bb8736967f2ddc39d4b45968a2cfa5becb7d167d2dde38f8b770e0d32865bb870a96872d0c6504ba394162e8a5b8c64916e12cee3258b7099bf337c59d8cbc9a33346468a4ce999d2339268ccd191a2d33a66748ce69a3334646094ce999d2303a68cc9af1a3133a64d68ce89a3f347c68d4d219a423472676cced19d5347e68f8c089a4334846054ced99da2f6268fcd1f13013486690897e99db33b44be4d1f9a3e3052690cd21182d33b66768c109a3f258c68f4d2192c23482676c95f19d92cc645b8b309a4f349c6884d299a52348a695cd2b1a4934f669e8d389a7f34fc6774d379a6e220469d4d4190b2350258dcb1b1a252e6e5cd8d3297332e6469a4b97972e351a5cacb951a9133c667887f517252e2e3bb8b8a97071d445c14b4196822d725bbcb7716f52d065a08a2c96ef2ddc5bc4b4196822c5a5bbcb770d822dd43438b7296e32dc45b6865e98cf319c6714cfd809633f2591cb2319552fce0f88bf29b3b147c2e74d9b98ee1712600cb2318012dbe5a8833498cb31945b74d9988a6171260ecc1d16d12a4e54985d69b2f2c4c0114d95830a170a6c9c1810b85364617885d69b1f11442e24d8d8aa6173a6c5c44f0b89362621585c29b0f10b42e14d858392172a6c1c5b10bad36061ca85be9aff10c42e14d7d872216fa6bdc59f0ba935e624c85cc9aef2c7c1a34b2b9656144a6bac4830b9535ce17985d69ae3060c2e14d6f85de175a6b6c4870b9535ae59485089ad306bc2e24d6785ce17526b2c3930b7d358e1c785be9ac307642e64d5f964607b26aec0110b79356e24085ca9ab312142e54d5788fe172a5d4c129175135560a883f50b8129e609b81350242046453c8b0e9aa7156428d857c9aa312442e64bb198ce2ec42e14d4f80f6021c5854d4d964612da67ac38f18d62b345758cf49a970f9c62b4b4396861a22678ccf1103d352667888209a8f33c44114d4590de21ca6a1c86f10e9350643788709a7f225c44d4d3d912e227269dc897113133be67788aa9a7333bc4564d3799de22a2676cced12d133ae675899099d333a44da4ce799ce2712672cce5139934d667888249a6733c44134d3190de21da697c86f10f134b6437887a9a57225c44f4d29912e2282693c8971145349667788ae9a4733bc4584d2199da25aa68fcced12d9347667589929a3733ac4ca4d1999d226da68bcce7138d345667289ce9a2733c44144d1199de22ca670cce113f92d1e5a387a6997b32f44f64cdf99be27ca5a7cb4f0f81343e12980f7021d343613d827d161d342e049816d0221342601485bc9a0f175c5698ad70b6934161d883ab1621340e29185ce9a03159c2be4cff8a9e173a67ecb5119f2) (ReplayFast.packedGroup 6 0x3ae2760cec111dd3b0e1a98b0c9d8311c44764ebf87de102275ecc891d7705345b04e11875e0d542014e699cd238442de4eb99352346275bc7ad1c5a1eaa75ac56b0afd37b6415882d1bda0fcc2e14eb387de101a758c8ef08da23b26e2c2771b8a173a757c20704ee3a3a629cc530b9d3ab621a843b0b820a5c2eb4cb184de32c2755c34f0b7d2aae6b18aab18d52e465e88d649793293c5e44b1b9a060aac2bb4d13990206646c74def8baa0ac41368c1a95730f5455c83b2985717546158c1a9b3f1754158826f18353a4e2ea84351b6e170c0c78bde9d233a447498d9e99573a447498caa9a433a4c6904e5b9cb637bc6894c0b9cb637bc6054ce79bde396c6734ce59cb637bc6724b8997122c6a68ecb891a392d0e6f78b4296fb37bc5be4ca19bde328259fcdef167d2e2e72d8b8a997b37bc65e4b45968a2e426d0cdef1b412e4e7498b9296ef396c6f78b769813396c6f78c089a3f3a4c68f4d399cb634e268cce911a3133a67488ce896f73a4c5bd4ced9d2633b26a0ce5b1bde3502608cdef1cb63042609cdef1cb6304a754ce5b0f453a9e72d87a4968f2d1c3df4aab95562bac5864ea58a6e39fc09a4ea397720a942bc4ea18aba164c5d88bde9d3f16fc58c8d809d3b13442b7857a9d1f3a3c2ea4e1b9c3616fa74dcbb90ace2eaa5e4ca9717913a661aa83ad08153a5e5a8833302693a5648e848d12352dfe1588b0e9697033c06d8b0e969f16fc2ea840508060f9c6d885c31ac60ad45fa8c86968339845a04d5582a635542e14b89968e2e243e18b4f0f5618543d64b459bde2d143a7874d16962dfa730c9311cc224ca749c97903f225ea748c5cf13a639fc4e84b47968e396e3cc80dd0f352d3e3de8b4e96ff36845bf4e119c22396c2e54ae995d22c32747c28717d53a3608785f3022139967078e650b853a2e2b285789d1305345874e83829e3a0a743c5d51762359a742c8d9036e236a741c07b18a12cee59d830716e13a062de81b31ab9317662e86211ac139fe13c85390ba939f6701813a9b9b37342eb4e7b9b0e2ac46bf4e79955e2acc5fd4af98afa19142bd4af795ee2be273bc29916c139d61f884049caf095c72b4e278b7e0d546b18b51065e04d47138c449c47095c1298e231ce139ce5578bba9ce3095c1298bae954f358c5538d649cdf16fc19683551ac534366868baa9c2b170c0aa8e149cdb048465d4e6b91de188c4764e6991b206fc46d4e678e6a0df43994e658fba2ea43ed4e638e0602243824e61923a189448d4e5f823e00fc09b4e5d96760c245b84e5b91b2117c46d4d6b8a3a11746b54be79b0a18845f34e59923a246c0e981cf0bb1395e1298b0e9cab0a6c6284e5391de070c4764e519a7e255c59a8d3511c6249c727c8f51215393653f8a97161d392e48e81d11235392638183670e0939161bf8e449c8f2fd427985bf041217326cfcb31122224ac6a38d43121a249c6cf4e4597e20dd45928b0c9c8714542b6857c9c83116c6a64e3f807e010c2ec4e3d97e2313a71dc1b118d933161b48cc5161538b61df8e2c9c7328940884e299c52175271bcd03021d38d65a8804b1af938ce1a5835716192af62eb8bfb1b0e2af46e64e318f5a32cc3d54e2f8062372c0834e2d87722c42715caaf161938a62c28c969c4f09d42e64e2593b634344ec4e2384e22c3a710c0c30b89386e27584ef1c35387e1aa85bc9c3b386c2de4d078bae1594683857a9c3716fc5868b19069631aa70ccb190b862c340a58375189d385e1bf83751619385608c8cba9c1b0db47064e13945a3382708c8d9036a236a707c7dd02461f6a706c3710bb5382e0d980471ab931be5b18c6f0b8538260cf8c6e9c0f10ec64985c3033e2d82702c0db019e32246e581089c070f441e68b1095f32be42bb4e01869e358a6ffc02d16b137ae2908dea9bfb175c6408d909bf732042eb4ccb8bce03846654df983562e926fbc5bf163231aa6fac5bf163230ea6f9c34f0b7937c64ed89d9050209fc2ec4def8d0600cc3424ded9056330c4164de3923a246c6f184890bb530b64ed8c2d13b137ae681851f020e00c42e54b81887211145c04de98f5a03e43d54de78436078c1164c498b9a011c6244de58e6a02a43994de3923a123c48d4de198a22a245fb4c49989217326efc5d70ace312c2a3857c9bbb322460f4ddb94a22f226d8cb511b61376622b8d569baf36dc5b54dd58a5e2c426e9c9971b82266257ec57715fa15ea6e6cb11187237326e8c4d91885373e6448b609b9b158c64f4dc189f637026e5c25904aa2c3a6e4c9db0a8627626e3cb0f191209540864dc5894217326d4c5cb09b2172c22b851f063a36a266bccb919ae2c3a6e1c46f08ca176a6d7c5c3176236dc6d74dc189f22c326dfc21d044617626dcc91d0916246a655c8ff11f632ac6dc4dbd9a0604326ddc5150ac615f26dcc913121e24a44928d471b3f34d44ac89571b3e2dec4d48d189b6f10d42208b809b6b0ac415c8db38bae10ec2e14db187ae04d26d7c3e71afd36b6644810e9b5700b42de4da98942355a6d3c149180617cc0874da5856a175a6d1c90912452d06484891e9a87237c4784b7796ee23da598c8df11ed30466088b309a6f34dc5984c099812350a68ac8411a8535066048d40971b21046a04c13982620c2678ccf11061345e3e387e099d71f1c3f34d398f3e))) (q (q (ReplayFast.packedGroup 6 0x175417e8be8948b07840f385d89767037476e80470c2e2eca5a2cb451d0b3c043ba4c9999323a142de4e0b9c1616f26cbc351080529061f5840495cf15742ab8d6695bb2b745734ef58b7a0eb477a4b7996f200345ae4b698702170a523ce0f0fc939ae47f8913122a241473588f8991b21245ec4a4d991209c409c8a99152e2eaa6b5c55f076235aa533ca670ba9343668685d69537358454d813894cf2a3c1378d6698bb16fc2788c5c98bf254c62989509d7b095c2e08ebd1cad290e798816899bf0cbc66f4b059af62c1464b4a2f8b8a363c772843d16c131162ea8c970c8e2ed2568cd6315a22aaa539ca85026a29cc6224dcf8a3e00c42e54e8191ea34d448889249b5736ac7404f319e62030c2e24d718b8639146b84b7f8a42173a5aac5bd16aa3572798c5cf1e620f846fd4f319e6237ee78080c317493cc62e78f310b820a1c30e815d02ca0a3c2ae814907ba3c0465980c3017603046fd8d8f01d6322407b8a8d04de311409d8baf1456170c63c843b0bae0bf410d8b7e94cb32ec6278bc914ca0be2798cf310c3a05740b2828f196637e46e785cb145e290c2e18cbb18be00c40834c5f84aa2eb2521cf0101863b92517cdcf0b960a1c798861d02ba05941488167051e15747808a2f086a11541f085ce945f28bc2b3857d0a42173a517ccb31976313c51785c31e0237e452181ad0bae173c1f08c5f0a4211545d58c810afa2f2452c8a61081a29945338217149a323458585bf148e3a642de802d022630645b481c51482365c2ec4a6594ce29945224a439de6173a6e7cf011b9e030c77985ce9b9f0a1c6fc8cb31e023cc430e815d02ca15746e78111021e290c681857d0186159c77285d7189e32ec01280bb05fa28bc66c8e9b14c229642ec4dcf850e32cc7808f310c3a0574147855d0b9e147c061857d1dca159c2e18cbb0bae2eb417e8a869e633c047988db70186363a798cf310b960a1c6fc8cb30c3a05740b2828f0aba373c2e74dfb96c2043c5dc8d030af9373e2e08f010a3e030c2be8c3317722a3c6e74f31850e37e46598f010c3a0594148828f0aba3cc46fd8ddf0b8236bc22a8db31b6a10ec79785c30b9e317c7634daf8b82173c1f083dd151e3cba6efcbb11b6e11546ef85ce9bf73cc41438df91e020b2430e81650aba0ad46fd85c31b6e159c6d785cf08aa354c2be83dd0a2a39f2798cdf919663c0416282c90c3a05942eb82b50562170c6fd8db71b5e3b9422a8f31192204ec08e8e2e992332442e74f3187c2173a6fccf01029237e26fdc5c105620a1c659815d02ca0a3c2ae8f2f0b9e317c6448b6099673c9c6598dfa9e5f32247464f2d84de2eba795c5c11a9e3142659c1a71e02366c79385c30892067c2e04f1f9e3e32ca794c355005216f2793cf01034e363a792c2ff0bad3aae5a8804b1d56358a597c857168a1ee45a387cf0fde346c41c884d182a348c5c48b75182e33bc59788e71b422e1c76487b50f961fac607883710922f646888b3311ca23fc5b98b43170634e46758b95106a21146a28d3f166a238c47d89151a922e3a791c56f0af12c7e0fb8b1e9e4310842e14e4783e6357a62ec3331ac5384e28f8cfe9b93175429b8bb4962f175c58b8dc91c252a462e68a911536317267fce7f19fd3abe75785d497eb2fd472385be9e3f2cb47164f1d87ba173a78ccb511e313c6e0a4814717493c665fa80b71ac53c5e5d6813c9e2b241c73589049e271514788cc3f15ba31fa5fdcbfb0b853c3e24f8d5a9e1b3c342ea4f0b9e161752743ce7f0b223a1a786c2771e17081c5f54ea18baa3a843138e8697f7161421d8bfa9e130c7418f85cb04b6041a651c2b519453c1e0a48e97065e037c2de4db385660aec6d94f05950a29445874f03991230c40884cff9b8a33fa66fc2770b9939fe73f85ce9c4f16fc5fa8e9e96ff36446b9829d16fd39be7378e2699d333a466f4b47968e1f52753cb470fa52d165a28ea69c8f391c10885d49e0302fc2df83a1018a1712703c4411c0d369e1f08da699eb33d42df4c31805230c2778cef10b7d3bae77585be986730cc2e24e09881e382258dc55d163536c606e8db09dff330c65d4dd58a66375277ec5351af53bee477847711d93b6e485890d1db6241a77cc9f50aae28046704ef783fe08146a74e5188763202618c033006230c42e54ecf8a6a2f1e2508bc69d532f142bf4b8f9b422e1c5c78ea90b82215c7318bd9168634445c18b3317163b3c47287e511f22e544878835125621146a38d451ca2347a6abcad70af92b566ac8ad51aad3bd62de8355064230c2779c5c507c22e92778c3551ddf0cbc6b14eed81b216f266ace6919aa1732775c39d06a2358a5e0c0d7178129ee6228a7b02693ba62b082cb1dcf319c5da4ee58b8a10d46c74ee39772319c2d38c818bae32045d34ee18b8a3b7e2208d8e9dbb011c09c4ec78b82052c7634ddd9bba170276dc9051cd6350a76cc21b0bb13b5e5d08d1f12ae3b5669a8b9f1cc22482769c56b0af12c7e14b82ae9b83086410a8dc1163e2c2a768c5c30b0a35fa6ffcdff0b952f1e2e68457178d29165228b0a9d9f1f346f48d38950f2a245438baa96470a2c0f8820303762c8a5f8c7350e66399c5f885c29d9b1c0c03e87049d972c742ed4ec9971e3aa2763cd4f18a13b1643f842910f93ae63ee83c90fb5347e4ac8d1f16f6) (ReplayFast.packedGroup 6 0x328279bcce119812e8e5dc8ead0af12c5e58b8ba2998333045d14b419b462e7c5bd89a916823a125e6c58508762f3279ac4351e892dde72d8b77121a249c5c94d1b8fd23cfa5cdc7b516892e4e6d18b92966309bc15c82ea9a7334e47b48b309683269c5a08cec9e83373c0834dd9805237625ceca8f151a2eaa76dcb311db534861f08ba49d7703ac75d4b93973e2e4c4d48d2116833d4c5a08b9c9a333ba465d4b93972634625cecb9d1e813cfe79f8b9a968f2d1c68d4f339e7e346a5a2cb450fa12e2e5a287ce992332443e74cbd997a2e2a5c1cb83171534e665e8d3897432e847994b9f973e3cd259ccb391e6d2cde59b8f3897372e6c79d4d1b9a363cea5cccb991e79303e6078f3c9c9729ac7254ec99d92170a64cc3dd19313d167a285c4944f29b45134ded87ba37b2784c31b1e112ae606e8ab8984303746104bd38aba2f4a61bcc370b8135ae2988d6a9d37052474d4f2799063c9a750c55d1d4133265fa8cc89d0f15747434efd8baa13c477e4b698fba04a43ed4e538b96241c7298b689b83265c6e089989e8b0e746c74e6b922639ac4834b97972e3d126a3cd471e6533be6778f36966734445998f3919d62e547a288451a8a34fc59a8f4311f6347460b8d3b11fe2dcc5978ed5145a34dc4ed89d9171a1504665ccf11d4e345a7abc90b1ead397672e85bc9bbf2f3c6ef8e571995336e3d687ab0776336a73bc5c1191239dc5874f878a9a15e2727c7e51c9e3d6a513ca7101a23cba72ac0871ca935266a48a271cc224a276bcdd31dad31b65a88c6c9c9339245868f858e060da43824f838882170414c80f71c0d3e062ab8402981338945908c2c9943338c5974e8b89a23a2a7adc5c310fa3a9c69f8f5a9c9f393c6a24f6d96863db2764cbad161e0afc65d4b87968e346c79d8c911b422e1c76487b50fa21fa46078f3d109e1c746508b831a721f343f28b951e8a212c6978d2319de3cdc68b8cf1108e34c46888b331e72347c7a18b351a7e35146048e6310a93dae5c18f6a9d073a0c2e04f7f8b9a24cc72c8d1e9e3f1eb478f87aa9ab72e1c7644d6d9ada18ec6ad4ed19aaa324c7684f7d8c722f6a6ecc5bd006200cc6e78dd90b953d367a68d389ef71f94727cf4f10893b5e76b8e4f16193b36381870501163b32736c2b91cd93de606c80291d0229cc0884e8180523a027bbc1090c26042a7bac27504e232227b9c109020e036c6444f1796963c5a7b8c09302213dbe2348d5a99d32b842dd4d15920a172c38e87c31cc637a468a4f5f8b8a11046c74c37983e186c61b4d33935234cc7af8ce8998b05c40514ecd8e061c147248ecd19893db65c18f6c9497292c5854f699ed234da7b6cd371ed734e47b4ccd517193d9e7338b429a6b34d479a4f65970634e277fceff0b8531862c48c609ebb160c64b4b17962e173a725c9330b9a29c47258e251eb92ff65fe85c49b5b09c413a8dac9ec7173413a81bd18d92a6e2e6827115353d860de8d5c9ebf269c7a08cec9eb7345c59a8cf11e862e3447d8d371eb52de669b8b791a813d7668f8a2c9eb724547accb3112223b6c7abc92b1ead2de65bc85bc9eaf289c76b4b2996522c3a7aaca4f14a232ea7a9cd331e813d465998f389d4f1f7470187da9713172c4828cd3121e2e2276cc21f1db13a467488b311e2a24447534f4f972a3d125bacb33166a3ce45ba4f4d96862e0a759c3a91d653d2e2ea858518893d2659a8f429e8f2eb477f4b759e86347a6f2cde50e652cbe6758b951e8a21146a28d2b16663ce468f8f43166a34f669f8d3d10fa2e347078cd59a2e33c276acb3112223b6c4928ed512423cd46998b7b1e8226a467689a71d0b27846744ded8292036409e4c5f98be37b47428cd5165d3b6e66a8eda9d933a147644b8f9bda3a1466a8c5f171d3a4666a8c5f1d21396e6f68e8519aa396a673ce8519cd33967428ce4997b3a1465e4b839d0a2e0a693ccd51a4d350e66a8d429727317c5c94b779bda3a145bb4b3199aa2cc2604cded1d0a30226a0ce851bda3502608cded1d0a304269dccd51a75304e7428ded182533c66f68cf09a3b34746f68b74970b37b468e8b849e8b37b441a4f4399aa238a7a0cc5f12a92d1e5a387ec968b2d143dd4f3f968e1fba79ecded106d3cee6f688389e7333544724f3799aa239a79acc5f12ad3cce62f895899232d143dc4e7d8aba0a1c2034b1793c22c5a6a9c8ef08ea23b25b4c90f11ea3a9e4958ea69c9f3ac47274de58e6a37945b44c9982920f846d38a73020d3a0606c81069baf375c2e24cf780d633da655c5571481347e62f88ff11f624544948d47144e347c65589571e2a3a02605c0d7175d2cee14b8b609853373c6144aed95da2c3268acd1d168a2d1c66a8e851bda1fb468d8839109a36845c38ec90f761f3c3f48c0f106e21246978d2319de239c3da87cb0fca2e5441a88451a62344459988e51cd62dd46928d2719c616f45a18b831a72345c6788d151a7e2cd447188fb121e24ac5138ed7121623d45988cd31a6e2cec6054b8991ea3a9e4858ed798be249c76b4be797ce172a68ecb471a3a3a9c2e18b891d721fca753cb471c1e34725a3cb45168e1ee47538de90b813a9e5a28b470f723a9c734cca90f85335666a85cb1cd232642e64d1d8fda34726d7c5590805377e0838bcf1cad31de63b85c49d370f0c019810697d3)) (q (ReplayFast.packedGroup 6 0x243c78a88f495df063c7384e6d831e39b2597c047189931c603d8c709aef074c6f84bf383762fca785c2071e16187c60d4b3d990601d467b8db31c7939e62e18e791d3e13ac5864e798b8639e459e8b191aed37662ea8f31006600a40188f291ca616f42e58c310bae0cbc22b83ab07620ffc5dd81951bb23c345978bf5041635f45578aef0b9d37661808af90b9e158c2508c391baa3372597cbeb1cfe173c61c8b2e9ca700c42e580290b7a115c7948c310066394c2ea82fd1e6206547868dd917ea2fac73f8dc5198e33742e78b011b9e35626eccf29005216f41978dd9017a35f26ecce530baa3cc401885cb05fa0654786803300523ca42de832f08ae2eec55785cf15df00c42e580290b7a115c2508aef1bb1394e01980291e5216f419780310b96115c5dd8c3107fe02f42788d7d155e173c01885cb094233cc6ec8af117893bb61978eec96af084c5ab4d798566080460d4fa7831e3e9a7a6cda11ab62e2c3f48c0f0f6a1f2c3f28f4f10962f646988855108e33c47318f4c95df2f145778d7898b318241164acf959e3162554caa9156235f27b4c5c310fe383c7b44f7d8baa3df45f54c498b9a07946244d1988763d12545c5d504ee081c5ed4b7796fa356c5c587e9181e21245ec8d111ea21ed43e587e51e9e21146a28d3f1e9223ec4878b47109a30546918cef1a3a305c69d88ff16e639ac6a48e5d06ea1cd45bb4ec386923b0a53ec5cb0b8632b409081191b96043461e8be714fa2a2c68c4dc19b82394a5c8cb910b7d34662e18baf175a39fc68c4e6d9cda170a624c5cd040e3122729cb7d1ab62e2c3f48c0f10922f646888f510f6a1f2c3f28f4f108a351469f8f4911f62d1c4268c151a4633bc68e8d251a7623fc5b98e6b1a92394c7ac8bf11ed92aae17f8c770bad3efe7df8aaa97232c645c84f1d860a3c745d24e1d87c22e92653cca71bdd3a964d28b929b17390458c4f4b9a7e34f443f8f671ec934ce5288e569d2306345d68cac9ddf16fc2788eee973f3b6c48789271b4624ac5d08b9f16f63a446994ecf8b9a13c47674e739ce631aa5dbc5cd09e2358a7dfc5bf09de0d4c6b14e3d9c7a170a6e4c0c31b92035c7df85d71e02058c14385d5017a16fc2ae85851c522edc7a5843b09de13ac2e68d8b0292173c752854516a2011c7888e1c9b93170c143855d0b9e3edc2e68dc91e023c6a6e4cdc901ae3efc2eb8f0102c60a246568bad1f06363a6e4c5cf0aba0a1c2ea8fbf0bae3c040b1828907ba37246c58c670b0a320c7c18c9319762eb42e14fbf85523c047df8fc50882363a7e2cfc5050e17547808fbf174a05240b182890aba0a8c2e78fb707ba173406b8cad1442094c5d68ee50b8528865d283dd029232b408781071792295c5108d8f190637f45d58adb1d4a3ba27e2cf01174a0f842e74fbf9e02058c14385d5017a16fc14582890aba170414b8fbf1f8a29940a48fc301ae343c7e3815d14f606742e185851c522edc7a58fbb09de39fc2e685cf026a011c2a28caf0a92152c2de8e7b15ae3ee253dc5c1052e15746288b3b144a322407580f114f62a3c5468ec905f23d2c10f821b1c7e17327e3cc83192610ec70380eb1d913f0e144828b02c63c042e082971f7e29941f085ce94cb17046c58c83192610ec7038c510b8629941608d4e9f8b15741438fbf1e023f147e18d8a9f8b16ac6e485ce9f870f742e74fbf9e02173c7df83dd17492b6e10f8ada9f7f3efc7808f1a9f7f035c7df8c830aba0a1c2e78fb70b9a170414b8163051232b47e0815d16753f066448bc915322eaa7dfcf011b1d32be1e981491cfe14c45d48cae9f7b030405d85d89c0316fc1978e0099d32d4409c4eb79d6e37a42e04cfb89de33ea56dc21b1c7d2b5e56b8d6d15b633a27ddc25b178131f62e58c7d1ad93dae6418f6a9f73170c58c8b0d0b16361a56bcad315ae16ea7dbc0bd1dfa16fa735c8ff1cd52cee59d85c09d57011c2de839d1d55302e0c68c0a989f313c30b8d92978f2f1c2e64ca19a76328258dc0dd0aee2c6c1e081069f6b0f9c2e0819916cd3ece6418441087638542e04f059e0a31426bbc3f11aed3ec66448b4b18053ebe12982571f4d3eb612d8f769f5736e476a4aed8bae0fa41f58c3915d93ea62de80d902193e9e5a58bae9f4b1574798840299472ec46514fa38aba3cc45ca4fa1823e04f27cfcf3108093d367a68d169f3b10342be4f618b7a03847b04f9b98ce36dc64b4f998b82353c5858c571d06101a7b5cead1755347e5a3884d182a348c5c587e9181e21245ec8d111672347460b8d271ea223fc5b98b830f961f947a788451a8a34fc7a488fb1a3e24547ac8e951a6e3adc7b54ecb9d9631e26afc1b91abd3e5e6d681349f2b30142e14f938b52175a7c8cf5f0bad3ce679c81069d6b145475a4f8f87d20eac2044f478b86036c7a38c7e9f1b03540728b0e96d70f6c21b8b6a98ff037406b840895bb040c72b8125027130fe2eb858508760fbc1f88c39187e2b7463f4f8b856a0baa7c4c9971b7e2662597c4a119b93d0e6e98e909cab39542e04ee7859e3b9a645cc8b0b813ce679c8110966b03741d681069adb35b42e54f3b9d5a3942580cb011e75330e66185c29937105c2e14b099612326a5cac3e708093cf62b783eb16193cee5838d04976f0a1c2ea8585176d3ce60818a72979b2f342eb4ca199de) (q (ReplayFast.packedGroup 6 0x3c242788bf5184a3eec0a48cfb161a096c68185cd0afe0a9c2b2856f15c2175c6898ebd15263a0c54d8b2318a635b42de4cfb87c2096c2e58257073a170c55584f10b9a2fd47dd814906920a9c67d836b063a00cc2de8c031dd22f3c7ba80f501e2078456e8fbc99f7170c1b984f10b9a0e7467d8aad06be2fec2eb8d131bba307c7e082710271365e1f081491b2e309426c8bc30b95365e7848fd709e2173427784eb07c230940a4839d1b2e170464e8b15020e00cc1b58e811be52c5664e8fbb0292094c12d82570b962eb409c8a8d04e20dac72b831d0066300c529809b1629365e7848fd709e217341f08c251f7605241ce8d0f1b2e095c7488bad027a04e4546818b04e23dd42028d8f1f62330c6418095081e2fda6cbcf091fae13c42e683e1184a3eec0a48f971b5a365a784cfd709e2173427783e1184a0f8c1ed8fbb02920e7405e8b510bee011c2de834f18d63c247df8f6f19f62b64572836515be0d8457185c10af63f1c2028bcd0b86365c738809f020d2f365e68d131a953f1e5e18fc717aa170c7878c3497ab06345ea8e71013a041a7dfcfd7017a0e745a884f10b9a011c2de834f02923eec1f084ef1e12309467e8df71f7e10142e1836b031a32b408c81211c5e13642e54f09808e16f41a785f716a230941ce80bd063a00cc7848caf0b962a140838d5704b233f46fb84051816170a6cbcfd709e2173427783e1184a0f8c1ed8fbb02920e7405e8fdb0316185c0c685bd1b1e04e46cb834f0756320c5a8803f008610146358cc3083233f45588ab718f63b9c6c980ab06f23b2c7b7831d1e123f7a7b7c4d106d53b2e67d836506c217047658bf698f713ac0a4854b0a923ee46ab8f091786172c63d8f6e9faf30947dd81491fae170c7ec8fb71af6173473f8eab1f932c0409a4fd99fae170c1f08c251f7605247ec4fd787c2309405e8fd71f920d447dd8149073a02f46b18b5119763ce401485bc9f933eec0a48195151a3f242024fd7984a3eec0a4839d017a3edc6bd8c970b9a39fc75581351fae2a342028d81032228827ebcfbb02923f227ecc18f017a3bac5a88cbb1e7200a42de4fc9951a3f241ce8eeb1b022d447a28c971af6109c73f8fd89e8b063c0c985c3082a3d125acc1951f6d2c2e10281ff16152d962ea82b505f6359a542c107150a0442744c5c1191237745fb8a811d1132a63e587cd0f8632a47b24d4b9a960f9c5b24fd581ba04b477f84089683301c4d28b4096f339ac2e68e591252351c5a18f651a2e33c44238d451a7e3d2447d8f7f145a3b545bc8e2497c7037406c80d717c616f26edcc1f1bb631426b4c5c5028e064c6b44e3f9aae145428d8e3f07de3ee47ea8b109c7f355c29085151a0602f42df8e3f0b9a02f47808ef10b7a37ec0a48e809c7f172c01881f51c7e2d6420585bd18823f5c6824e3f8b960d5471f85bc9fbf355c1e080dd1a06172c0188f1b020d355e6ab857698872f146214fdd9906170459d8f6b163e03ac54b8e569fb73eec0a48b2f0c2e3b727ecc1390c2e170a543cc890b82320c6db84411eaa2a1a7cfc55d1f3d330e1f98cc2985f30bc2ea4a8799122c3c2e08db7150d3f5e7dc8fd58b1216927e9c5c51f762f826d7cb111a0a36ba699cd33020d3f460a4814717c93f3e47d8cc69cf339e42df4d199a3217127aecf5d0ba93cd679a85c49f9b3eec5f74c6198c217526f2cac31bc93f2e2ea8c67192d29fe2ea852d17692dd67b38b749637157458d4b91808a2e426c5c37b1b152b760808adc95af2b5c2ea4edf9dbe17125abcb570bad3dae21d8f6a94d329a453f4ea59d4a16f2785cf0b0ba92aae1828aaa96d72dac2e24b31831e2cc2736ce6d0b85313e62785c29bcb2b1c6f24be597ca1712734cb8b1cd22e6a787c5cb0a3e3c3c2e54b239646323a7e4c0dd02be100a55ecb1915793d066818f409c7f07d46ff4abb88062aec2024de59bca385c2df4ca19a523282546c35115192ba602280470b7e3bf42e64acd976a35ec5668ae89b2f365c546c0bd0b7d3ee6296853116212b5e2aa853117693eae2e689311f553d8e7b185cc9f4300f47d04e1d9c3a17125c8cb51008e2e442e64e7b820a3ca45b1840497c70d5454e4c5598aa2f8a636cc6b187631b2657c0331a060f1c0834fbb87ba173a53dc55d0aae306a739c4e90b7a2f447198e729f8f15746e4857a948313345e28bf914813f0e2b185190afd29962b284cd0af13ba654d8c890221311e6238a218842363a7e2c5571f6d32ee66f8f8396a20cb409a4f6d9d1a1f6c5278b691c5d393e43e85c31d4e2d1c4268c151a4633bc68e8c171a7623fc5b987c31bd21f2c7b28e4e9c2f1cd470b873294ff2f2453f810e97e33d5c5164e4189a6390263ecbc518f9362e7198d8a9ebb13ac7ae4f63808e3d8a7c9c999180e3e4a752c1bb00e235727b3cb7d1ab61ed43e587e519d6383c7b28f670b853dee6888d2b10fa35147078f7a9eaf23f447a89131ead2efe2df8371177d3426684811096eb32445be8d5b0f6a1f2c3f58f3f109a30545cc884917b234a46778f4f108a35146958f4b16e9304601280f51eed2dde6488b7d1ab61ed43e587eb1e7e213460a87e5173221245ec8d2919de3d3c4228d451a563d4473588fb198e24ac6a38d1d1a5a34ec6718d491cba2ddc3998c111cb63b6c4938ea49603185c09c4cc79222) (ReplayFast.packedGroup 6 0xc7418c8f39027616f47068041007a05fc08a8b1d18a137462e08b51026a31fc06d8c8918dd3f365708eeb06063f32775cae10b9e0e747758fbf1ba2063c2e14fbf81863bca6e8cae11ba23bac7df80dd1be6173c58a8a8d073a3a3472880c319d218646c78ee51b36320c64e85c101d638ec0188b1b1bd62e8c0838c2b1756372c78c8a97027138ee57080bd1d1a0e7426b84d11c4e37dc6fa8b510b9a04e40f28a911c7539465708eeb03523f326e8cae11be6172c26c85cf0a3e15e45dc8eeb073a030c0c78d8f0b86374416682251ca13746570839d0186363c775818f0b8610ec2eb84350b82173c7798c8317de0f8c7e686191be6172c26c851f0af22ee46e8855b0aae15647df83f90aba037458a8a8d1836367c5d88db316062c645928ae506d600cc74d831d022216f46448c6914ee30647238a4b1e552c0e05e85c301ba30ec6358d8916a204e47018b0315460c2c1868d7495472a8c55c8b6f16920ed2775cae11be6173c58a839d1dd6030c6748d8f1de637742e6827717da321c6e88c9d0b9537762e78ddd1b5300a42de80311b51377657080bd073a173c0618ef31b1e2fbc7e68df319d23bac7df80dd162a2a3479c8107150a2d446818e011ba215dc6ab85cb19ea32747cf8c2a9c0315745f68a671d2609cc7d885c09dd702f45708b151f7e03745fa8eeb073a173c06183d71b623bcc13b8e010b993efe5708df30b9e2c54546839d1f4a3efc7dd83e10186363c6748ddd080630946e881950b9632746158c2f1c0217326eecae10b9e3efc7dd8ce9073a030c6c783e1151a3e9458a8ddd0b9a3d1463f8409032a299c7008e9317d617041398f029c032b8405e8a8d17ea3c647008f39005216f27a2c0bd15c22a341ce8ddd0b9a30ec2e78fbf0186363c1f08b15082a3d14681851f0b9600c47bb4f45817a2b84546839d18763efc0618d8f082a170c5588f450b9e37cc6748fa51af22fd45e88bdf1d1636926bcc0bd15c22a341ce8c3b1f763d142e783e1162a3bac7008b511dda3a5c2de8ded00523c4a6eec5cf19d22a347d28f0d15c202f46ee8fbf04ee173c674839d0186363c1f08a8d1f4a2c540c781950b86102421d84150bae36046bc8bf51b3e306c6af8c9d0b95357e05e8ae1073a2a3420a8d8117ea10d42e08cc3190613645d18c6f18ae3cac6448091012e357a6eecae11f7e15642e78ce9073a030c6c783e1151a3e9458a8d030a3e14542e580311e1a063c0ca85c3086a3afc2e08b11165a3dca674cae10aae3f5a7dfcae101862fba6f9cae1162a2a341ce8df301863f346c78c831f7e3e7c1418bd319862d8c2e18e6d031e2a1c04f8c3e96c702f4641843508763ab45b184150b8232247e08c6b04de33a27dfcae101863f341ce8d8f17de173c58a8fbf086a10ec2e085d7163e02f4570843b0bae3ab421a8c83151a0e7412b82531bba29c41378db51ed63934556813916a23c646b18d9f0b363f5a556cc7f02022d8a6eec5c11f6202546ee4fbf95c2030c7e6839d1b1e37cc58a85c3031e3efc12b8253013e2ab41378a87187d2ab60c78aad16623e9a7b7cae1017a16f42e5832f1de2115c2508ad51ce53efe57080c30b86063c1ce8d8f1be6173c58a8a8d1d0216f47bb80310142172c157851f177213646d4857f0b9a155c7864f778b86063c6418f77020e31fc06d8cc31cda2a1a6f7cbf51bdd37ce57085cf073a030c7794b1595c205240d58bee993b00c464e4bfb8062030c6c78f5f1e362fea64ecdb717f736d470fce050b8129e605e8ae114f22ebc5a885eb1c3e358a556cae1175a29e464a8e1f1e312b7605e8d631b62100a782cdb51b6636dc2e08d4f1e0a307a774c1191a1a2a045d64f23899a3c8a539c18f032a29ca6b6cdc902d129ce5ca85c298ab07dc62a4fc59f8a17527dac5d5056a0bf46b34a539d02294c72b4c3f82223ddc1298b4a96cf047c08a8a451db23162526cdc9055d2c8e05e874c95c302f42df4c51999e314273ccb2d1b5d3c4e097812b025a3ce2797c0311c0b38145364a51950a04445288cb094db38bc5368f2e9a9723b47ab4f978242325267dcf790b79291e5238b989d8717147dd8ba49e6b2ee414b85789f9b3f342e24bf1981e2e643f98eb90fc92bd64f085cf15ea3b046168bf098fb0dcc1bd8c7d16312af655e85c29d3b3c046c74a9b8c12028a6cbcaf90afa172c681852117813c260238f789c2338442de4fd79fae030c5f74fd782923eec1f08c251fae2fd427584ef09e217347848d971ba2172c6d381e5153638ec2e08e9d1e6a3b0c58685c3195606340188f389e6b05241f08c251fae2fd42788f091b2e37442e58da70b9a07947dd8a9b1c763cd42e04e3b8b9a3dd471d8f2e9e6b030c79a4d979b2e170c67d85c101863cd267dc39d1fae365c2e18aab1e1213c42e684ef07c230947dd8149017a33ec0838f971a96175c63b85850876064c5da8a8d1e2639e26a5cd131a96372458f4d4b951a101404a8d4a99f70e747eb8d970b862aac78484f10b9a30947dd814904b6095c2e584d919f62a342028ae11646175c6898a4d16cd2c8e1ce8fd709de365c2e1825b0b9633ec54684051e1213c42e68c251f76052463b8585164630fc7da81a914e52c8e2988d6b176a16f413b8193165d2b866818ba30186363a67dcfd709d613bc6cb825b0b9613641ce85c31556))))) (q (q (q (ReplayFast.packedGroup 6 0x28ba711ce230b9a29542e78ae116b1388e6fd81490b9e37ec1f080d71806041c12b8e2314aa06342e180d701863eec7808f271b1e31dc7728ead0bae170475e80f11eea03d454c8adb1525388e52a818d0b863c045554a5594aa17347118c731f6e173a711ce2314aa17345338dd11aaa35b406b80c31e0237e46fd8d8f1c023a5c09d8c731aca173c6998cf302423c82711cd551ada035c06185cf1e0237e470e8a5094cf17541808d551ada035c0618dc91e0238045d28df914ce173c699cc0307c234ca52acd551ada035c0618f011bf237ec7938d8f1c02173c6498cad07c2175c52a810705fe388c72b85c31d5a2e726aacd6d01863c046c78d5519263c926aac0290b7a035c6e48c731ca235b46aa840b075e3a6404980bb1e0237e40178025018607dc6c78c930bae394c2e68cad14aa2a240828e231f292a2608782af15123ab473785c317ea2d9a6b6c0d71ada026477a8f0118e60c042e78fb70b9a035c0618f1d1de63c6c5558107150a170c12b8e909deb3bd46e480d71d5e17345268dd90baa35b403785bd00ea3c047788bf518563a3c1378f010b9e096c2e582571a06030c67f8f271b1e300c7828ead150d3bd606b8eaf0b9a29346ec8d6d00de030c77a85cb0b9e3c046fc8ef317813bd677a8df9020d293675785cd01ae35b45ad806f0b7a3c047774eaf9bf63eec06b8d6d00de16f403a806b16b6030c0a48cad1d5e323c7808d8f1906293414982951d5a33dc2e182c11d2238f413a8f8318d529360618d8f01ae07dc526825304ae3a442e18a2f1792366c6fe4eaf8b9e035c6b6806f0b7a3abc0a483e11786172c6b58cad16b631cc06185d7155e094c12b8e910b8631dc21d8c410b0a2ea461c8d871e22327c79685751b152abe06b81490b9e0f846b68099020d319e0a481ab17492ec65d88c670ba92b867808ae101863802639cf0115c2030c700c5c51f762e92570c0c308023c0457085cd1876173c1fe83ff0aba17146c78ba51de6320c0a485571f8a31fc61881951e722a145a88f191c023a8c17e85d71b363b7c6498e6d0b8205a4702806f167a172c5928c73155e2f42570cae10aae1752570c5cf1e0210041fe83ff0aba065413b8ae10186363c5d28ef302922cbc2de8c7f0ab6155c09a8cbb1e3233e46358f7d17b62bac2eb8c9d1b36324c2e581691c562cf2570c5c515c235a418185c495c30c0c06b8277032a3c042008cc919f2069409a4e2b98e62c947154c7d98fa2b825f1cbe315c1308e6118ae0957b2af45704b23964632a25bccb2316f132ee65d8ae099bf337c5704f839f062b82739c0bd1ce62b8273dce7b15c131b605e8c6c9c9f2c8c7274c47817a311a520ca4115c12efe05e8bbe955302f45544dd99bb22b82767cecf15c13bb67768ae09ddf02f47774dc195c22c8c6e04b7796462ddc5704bc7978e2b825bacae116462dd271ece3d15c12cf659e8ae09e972b845918f4a9e9b2c8c7a64f6795c22c8c7b34e539ca62b8270bce1715c1362e6c58ae09ebb3d745704d1f9646347a77ecefd15c13d965918f6497072c8c5c14d5b9646356a5c3cb23170d34565918d149deb3bd45704c5d817a317262fcb2318bd3ca67948ae09ae335c45704f199e322b82618cc3115c12e3e5918b8e9c4f02f47134ef1817a3bc2783cf0715c13a5e74b8ae09ca30d545704e1b817a386a74fc0bd1d3d358e05e8d629d333a645704b4f817a2d3a733ce6715c139be05e8e6e954f02f45534e459c8a2b8270cce1915c137de05e8df69c6738cc5704df5817a37d272dcb231cb5339e5918ce699cb2c8c6724d4196463502609cb23182533d605e8cf499e733cc5704c25984a2b8258ccb1915c133e667c8ae099fb33f45704df398462b8261dc0bd187530366068ae097f32fe45704bff817a2ffa628c32b15c138362768ae09b0302f46c04bd197a22b826bec0bd1af92fee2778ae095a313ac5704dd189e22b826e3c32f15c1381e1c68ae097df0d6c5704c8587162b826f5c39f15c136a61a68ae09dc30d545704a8d86e22b82796c38715c133a61c18ae09f670dec5704d1986e62b82635c0bd18d5359605e8d649d4702f46b14fd795c203641aa85bc9f9b3ee45da4e1195c204fc09d80471c213ae605e8d62972f3d3c5cb87f31d72345a54cc1391f922a645e48f6b0b852c565708b150baa3f347eb85ce9f9b2c542ab85d49dd702f4202840319ea0f5c5804bb7817a2b845a88047176d2c065a880dd160236c258acae1162a0e742e78eeb1f9a030c6c78ef31d460bf431785d709b234642e585c3031e32747d98ce90b7a036401481071b96095412c8f2c99d32b8405e84d90b9613446748a8d073a3b84137827719be372c2e68cf51b5231fc0834ee195c202f45ee8bdb184a3e7c65d8cf49d472b841ce85cf0186363c6418eeb162a3a8c28f85cb00622b846818ef3151a0bf42eb8ee11a3217042e18deb01ba32147368f729d472b842e78ce9073a030c7798d8f19063bac58a8a8d1d460c0417e85770af2175c2ad85ad0aca3b8468c85c10b86063c5f78e7f04e609bc13b82c71b1a32242e68fb31b8a381c6d485cb1faa371a5f7c0bd15c23f340618eeb05fa175c68c85c3031e0e7477085c10aba18bc2e78ef31b1e320c5f783e307b62c545468bdb1b6a37446b18c6b15a22bac1b58b0d17f600cc55885cb18fe) (ReplayFast.packedGroup 6 0x30c6c78edf0bae0bf47494def9e02030c6c78ee51b6e170c0c78bda9da714547694ea59faa27d261ec5cb036600ac0f281f5187935c66b88d7c98e316f40148c7115d23a946474e778a42173a5b2c0c317492c7e6fc8e7b9a06035c0838dcf0b9d388e2ea8ad11c453a567b38f4f108a35147a58f4913c22bd45168b111d2a2dd25accee10b793f560618f011faa3bcc2e74fd58b9e3f540618a551e02363c6418c6716b239ec2e68b1f01ba3f5c06780db17a61024661830116ca10d46cd8dc91cee37bc2eb4b659c02170c5e5818f16ca3e4473b4b1f860239ec2e68fd501863c046c78c831c02319c5ac8b1f187e044471b8db517962a647b58f3b086a3ab40238043007e298452d8a970b8216f46678ee118ae3ec261fcb1f1e02319c7ea80c31b1e320c7008f29187e3dbc7cf8cc316c6170c736818f1f5e38dc0874f6f9e523c040618fd51b1e38046338f6f15de04142e18093180930fe7808c671faa030c6c78c831c022d447e481390b8610d46cd8ead0b82175c7e08b3b1a16301258fcf0118ce3f540618d8f1c020a0c12b81071e523dbc5a88fc90b8610d46cd85c1163e175a7b7c0c31e023f546c78b591d462fd45f5818f0b863ab40fb82ae9cf73c046338e7b04ae036c7408107178600cc6e78f6e9cf73f540618f011b1e320c7008c6716b239ec61f8db5179610d46cd8ead0bae31bc17d8f6b152e3ec47948fd702213ec67cf8c7f18563c6409c4e7b9faa030c7808d8f190638046338b591c6e36d45e584351b3617042eb80f501e20bec79d8e7b187610547cf8c7f18563c6454c4e7b98ce3b847eb85bd153200f40208ed8979729bc2e18e6d031e2ebc6618fd718fd38de0618f011b1e32242e083011dca170c0c78a869fab030c7808ba518ce09dc13782730b9e17341f08c3f191217047728fd4987f30fc0198f29005200c46188f6f01ba38da7eaca5501863c045d285cf07c209dc2e682730c3209bc6c78c8318ce0c046db8a87187e00cc794802900623dbc7ea8e36994715146514b5996b22f2c29b85ce97972f2c16a8df901862d6473f859905b20b3c0c785c314aa165467485c10b9e14d42e68f0103ee29545d28d8f1b3638746418ead1e763dac2eb82af184a095c1298e7b02223ec452d80f515b62a62674c5c319d23b925e5cb590b3a166473f8df914aa2f2c2de8ee11e022b725e5cbcb0b9a39546fd4bcb96b214d42e74b599e022d645e58fa51dc216f42ae8e7d05ae0b6463b80c31bf2173c70e8ba51b1e2cbc61285cd1c5e326c6794bcb8aae3c041808a5516b231dc5e584071986100c77085bd01862fcc2eb8f5f0b82363c6418e6d174a2fbc2e1818f1bf22d5c2e68dd10b4a2ec477f8c4f1c2a3914175812d1962173c70e8d0e9c8b17041028ef71c8a37846b28b511f192d5e52a8b5908063b8472a85bc97e729545ac84071986030c63b8bcb08063b842de8d8f1906170c15a8c4f031e3bfc17d8df917e60bac5ab82070b992d5e0618b5717492fce09785cf1c3a3de25abcdd11dc216f45f7818f05d608147228d6516a231342e74e5584ee2cbc2e74f8d9f1a32c47e44bcb96b2030c52a8557080e100c5e58ee10b7a3c042e08d9b0bae0a5c17d8cc31b1e344c20b8e550b4a37442e68b5717e63e626e4cd8f082a36025accf0116b22d446e480dd18ee030c6fc8a551b1e366c7728c831d5a175c2e082fb1c0e173c0fb8e1d0aae33ec2d282d905ba0b3c62382af02723dac2de8e7b152e377a703ca5501863b946cd85d705f6363c5a880dd1bf237442cd8e070b9a101413b8cc31b6204e416c82cf1fb92d665ac8f011f7e173a5accb591b92037463b80c31bf232946b185bd1e123a040148edd059e0b5412b8111149e39347b58f011b1d358e6e480c314aa3b847808d631d9e166c2024ecf9b1e10546354ca59bf203745e185cb0b9a37446528dc90186173c76784a10b7a3544740802906022bec681825304ae04446c68b0716422c3c6868f011b1d34366418ead087636d46864b2196422f3c0778afe96b3372406e8df904ee09bc13985cf0b9a37445ac8bc30b963b3c6e28ca50b7a35447098e8100522bec68182531cae30fc7d88d8d164203bc5838aff96222bfc6454e2f8b9a374471785ce9b93037463b80c31bf2170c0c78dc9050618dc16b8baf14de28bc5d985bd075a2bbc0878a871e02363a517cdf918ee170c6e482d701ba173c2e68dd116b238ba6e4c5cf0b8637245d8818f01ba37e4517827704de2d645e185cb1d9e16f474080291cae30fc7938f5496b3173c0618f011c3928be18085cf1b92165c5d8818f01ba31dc0618df905d6081c7178f011c3938be0c7813b024204645778e811c5e16f45e385ca9b930c046e485d70b9e07dc06e8c771bf2063c517813b0242046408a8fc914562d645d980430b7a0eb41d883ab040e38bc61c82eb15de172c08382af19ba00946328c531b7e31625acc5cf0b9a155c6794a2f84ee173c2e6855719e537266e482770b9e17342ab8cf29b930ad417d818f05d62fd42ab85a498ef3eec0618f0117492e565a88d6499d3170c65f8ce9172933ee5a88cbb19f5388e2c58c9694ab29540c68e230b86030c2eb8f0118ed388e7118dc914aa06342e180c305fe2c7c2e08f011dc9388e0618e231e02363a711c0c314aa06346fd8e23020a170c2258ead02b2)) (q (ReplayFast.packedGroup 6 0x28a466881f917cd3a4606b8bc1150a09647484a5194a23c6c0138fb91e02319c6c78e0118223d7c77285d70b86063c6db8c831e623c046338e0b04ee07940fa82071f1629ec5e98f9f1f3a2d3c6618d9d14f93ee67808d2094a33c045288d210b9d29466fc8a509c8717542ab8cab16be2aec6ab8e431f722b32528c0271c163c6c5288c1104b209546818027162a28ec51b8a3514663eb406b8fa915c204440fc8d01144a32e405185d71e023c9c0ad81611dca3b227d6ca3b146e28d45198fad0222335c1388a8b080a15742ab85d5040e37ba545c27107ce170c54583f90aee355c7808eea9517100c7c0855d15153eb606e8be31f59304651d8a37146a28cc51c85c1199e31e474680dd01ae3f5c2048cc31e4e2fda528ca5118221702528c0271782382c78d8a3b146e28d45198a510aae2aec612810d145207940fa8be7039a2be40d981b10ada16f473c8cd69c172d6c7708fd71c1529462ea82771782009c528855d05a22f4c7d1810d1c22170c07d8a29175a06c40f281f5039929462ea8277040e37ba545c5d50b86063c15c8a8a9487042408380fb01ba2f8c7eb8fad97a62d2c2e18f810baa0ae40c78a8a9e372c540138a551faa07ec2ea8f1b1f5a28946fc80a317862d6c06e8f809e37173c1f08dfa9e633cc478d4ebb9d76170278dcf0114aa173c58a81950186348406b8f1b0b7a01bc0148a4315c22e946018e011b1e319c5288c4d0276320c6498d971456010452b85d717720bf454d8a2502da3b642e08db7174d3c6e78d8ea50b9e065406b8e5119763ae45fa8f8b0b822fac6648fbb07c204ec5d785cb1b4e2f045368a2704b239345378a8f024204a40b5816f17b63b441148d6e975f173c06b81951ca232ec75c8bf51f162fac7dd813b175e0f847a08d18975f170c0908bae9a3329547288eb918d62bac68c8bc51f512ebe2e085c302962eba5f5ccc901ae39442e7827704e609bc1698cdf0b9a3e2c75c85c119122fac0a48da7180630a42e580330052128422b8ad51ce5332606b8e510b9e332413b827304de337c2e68c6b1d7237447068bf51d2617046448beb02920f8c1ed8da7166230a42e584a118f92fae0618ba49993065406b8e5119922fac5fa8eb91e363e0a664ce511dde1734103819501ae39446648eb91e363e0a664c195018633245fd8df702922e926fbc19501ae39442e78cbb166237dc52a80c31de639ec6ab4b318b9e3e2c2e085c302962cc45d74b7f96fe355a5d7c0c31e02363c52a85c1175e29b42e58ae1032a290c5ad806f0b7a3c0465d8c6b00ea170c6418b3d14c63b1c5dc8af8975f3c040618ba507c2173a537c1951e0229ac5378f0101862ebc5d283e10b9d2ebe0ca8baf151e09bc52a8a4300de16f47808b5b19763ae45fa8ae11e622f6c70d8b1f1aad2ebe78080c31f762e92537c26f14de170c5d780c31d853a960618ba496d724ac5368b889b9b2b5c6e64eed87960f3c5884cc7998e3bb276ec0d91db93bb606185cd1dda26945b54eed9fae3bb47678c7e96d72b8441e80c31dca215c61987f31de617046f48e67162a1c747318b431eca1f0c3ee8d1719e22e3445a8da11ab62e2c799884d182a3d9c7a787b50f961fac5cc884b17b234a46778d1d1a5a34ec7bd8f5111fe2dcc4228d451e963d247e788fb1cd6366c2eb8ba507c62dac6c78c670aae15747a08ea5031e3e442118cfb17ea3592752c92b1262351c2e68ea50aae28040618d9b198233842eb82fd180e2c5477285c11b1e10e46418c670ab622d443e8d371db63d644938fab1daa34d448d8de316f626a474289a719da3d4c61d8b191a323bec6a18da3120e24145e28c9d14da2e8c54a8baa9877155c2ae8c3b16b60fec7948a9b1b123bdc5d88c2a998f2b8441e80c31dca215c61987f31de617046f48e67162a1c747318b431eca1f0c3ee8d1719e22e3445a8da11ab62e2c799884d182a3d9c7a787b50f961fac5cc884b17b234a46778f7b1ea239ac4228d451e963d247e7892b1a3a34b469d88ff16e623ec75285571402366c6608ce10aba175c17e8d8f08722e941f18b6b18ce156c13b82071e1630ac43e8bb1193a34dc2e589051db6249c5d089a5198e2d0472d8d431d62334c58c8d8907f63b3c6288a9f16b9331e66380c3116a399c6d08d5b0f862e2c799883d109a30546918cef0ab2363c6cd8c9d0bae172c4828c071eb23d5c69b8ec119962e327b4cf6719222df46ad87b50f961fac5cc884917b23dec7a88f4f108a35147a58f4911f63cfc4268c151a5233bc7358d1d1a5a34ec47f8b731a92170c43f8f691c1e2ddc7a14f9d8aba3e747cf4fa995c215da6b3cbf5040e3bc42e64b9799d62e5a617c5c3031e30bc6b385cd04e609bc7788a871f513e2e0618f8b1e0238727c5cc3f1faa030c2ab8c2517ca175c17e8f8a97cb2f8468081491e813e2e61f8557184a030c7c5861904ee09cc13785cd1ba22f947808d8f18ce3bc45438d0897cb030c7808ee49f173f5461f8557184a390c0618f8b0b863b945f284351fa20f9c7968fbb19d22fbc0ca85a51afe04ec1e68fb89e5b165c7968cbe9f17063c7c54ce9987e155c0618bef0b4a33a40c782eb1f36328c6eb4bef9faa30fc2ab8bb105d6063c53985c317de36a42c58e3716192c267708f8f161236ba71bcc431c7d30fe7808e929f230ad417e8c2a9d27) (q (ReplayFast.packedGroup 6 0x32343f98e671b42356c70187c317163ccc3da87cb0fd62fc44278b85172e212c6978d2d1a6234a46938e21086a215c6a28d2b16722dcc62a4d3d8fe6399c6d08d5b17163ccc3f58bf1109e2e5c4258d2f1a5234ac59c8f511cd634f47a48fcf1256351c47f8b851a5a349c5b9887d1eb62ccc516891d1aee246a65ac5c1196a32247b88e889b2f33546c08e0301ae173c77e85cd0b7a00a4574806f02223d846444c559b02335471084350b82398c52a89f513fe10ec6608ce110ae10e421b8c8d1c06035c2e78f4118ba3bf42e680c10e3a38a460387c3126627847118e670fe6175462a8d971aae316c78080bb018637ec45a83e31ea226947e58b19176a2b5c73f854513b628b470d85bd00523f6c574806f022221f47b080f11cca2de270dcbfb161a39ac6a48e331c362efc5a88fc910fa34fc7a48fcf11f6392c5b54b198baa2fec58c89a51cd6352406188b501763c046c08cd51c42320c70184351d063aec2e08e6314aa27d44ff843b1982338442b8439086e31742e78efd0b9a3234060871d1c52301c06b87c313c2388c212887d1a7e3d247e788fb1c9624ac5368905161e09d47718c71191e089c71981b918d93b8e2e682751266351c20e87dd084a21f45d88bfb161a2fd47808c071cce1fcc7718d6f04563d8c2de8e5d1c66386c6a08bbf16a234dc5c481391daa296472c4fcb9b02335471084351c06320c2e08c8d01ae173c7a08e2918b63aec62a843b1dfa173464b8fcb1af6311c73f85bd18e23b74740802915d201bc6b78f611c9933560a38b409a571fcc6888d2b10fa35147078cd5108d2dce5b98ce31e2a23f2714c5d71c5205240a38bfc9c5317542e785d70b0a2ed42988e2917f636046308e231c42295421d8d07157a2c3458c818d01863732701ce210b9e0f846fd4dcd98c236042e28a55191a17542eb85851b7610ec5da8ad71b9a39fc06b83f70276380c2194af395e62bd2587ccb51c4a2c3c5168a831a9536066c080c30b8936067808c671c4617546c08bfb1556100c2028abb1cea03745868e770b9e30f45e180c30b96363c5e284171d6a3f3261ec0c31a4139de6ab8e771aae340c0838dcf0b9d2aae2ea8d811ba217346338e231dc22fe42de8aab1aae340c61e85251d012aae77085bd0baa36046e885cd1c4607dc55585cf1bfe2fe46d48c67178a147c2bf8bb90aca15bc2eb85c11a26377c1f08dfa9bbf2c542eb81f71dc216f46128f2918e22a4c6ef4d8198ce388c64b8fcb1c52175c6c08b5b1dc22fe45af840701ba2c145aa85cb0b9e388c6d48bc515562c540fb80dd17f23b8477e851f0b9a15fc2b785c1018631c479d8d8e96ab16f42e7802b1dfa2ba45aa4b058baa2c142668e3f0b9d2d7e64b84170186363a6c0cd81084e1012582cb051af617545af8afd15ee340c5888eb315763ca46128106991b030c7808e009c93392473185c09bff172c12d8dfe968337e42e24d439a86249c5a04c5d98ba173a7bdcb7d1ab61ed47b387cb0fd63dec5cc8c8c994329042bf4ceb9a3a33ac5cc88491a5e34b47a788451a62328262ecc5d144a287c6ea8c2518063c045b24dd58aba317404085c100f2020c6ea85cd1f8a2c2e5858f8a9bab157462e80810b82155c2ea82071f152d065d08b4098bb2c540128c5d16b62a6a62ecf0118b93e3e2e68f8f1baa2f1a62ec02518ce31742e080f5018634846c7811119062fda62ecc5d004a3c6c2e5851f16263b7c7218c9d01ae03d46018b649dbf319c28f80c31dbe34845d28d8f1dca175c1ed83e3190610fc6db85c31f3a063c7c58bf51e3236047518aa105fa359c10385db0b7a173424e8c4d1bda39fc13982db1b1a3ba46174c9d90aa3c6c2e58c5d162a009428f8f230e3a32745be8d5b1cd227d42ea89ff1c863edc06b85cd12662d9454d8fbb180601bc3f98a2301fa3ccc5b887ad167e1ed459187eb01863b7c77285d71982170c43f8ce1031a2e1460b8e0f18ce2c540128c9d0e3a3c6c48288b51a4230cc69d87c302221fcc7848f39144628a407e8c0f19f22dc447687ad109e2fec5b68f6713c230544d28e171e9e348c6038f4d182635044238cef1a2234dc6a288fd1ea2350c69f891311f23d246a48b9e98bb31742eb8a37052e28d451c8a3314762c546678f0118ce07dc061802501ea3bcc6c78c27022238e42078c7e946f29547808c671faa175458a81f71e36172c51d8a37146a28cc2e080c3004a3bcc6c78ee51c72170c28f8fc50aae17342028c251486103408882570afe335c26682711dd531767808b1503ee28ec51a8a331472319c0618ef31b1e3d7c64185c1004a333c07a8e3902222fde5fb8cc318fd372e08c8dca9ddf09bc5e54f1b83ea2c5478d4dd3980e374c2eb4c9d8e0602143824f1b9e02030c78d4c1195e2359278dcf1b1a42173a78dcf1b1bf2304278dcf01004e3c6c2e68cb31bf238e464e8eef18ba155c2de8c25176e3ce42e78a731f89327601385d501862e946c78ee5193a32642e74e3996b63f5c71c80a29933170c0c78c99020e042407d8f469933170c0c780c31b1e3f5468182551f3a3d1c7c58f19193131b66c08bf518d93c6e0618f1a94f3063c53c4f1b9e02173c6908f1b182205245d24fb78baa155c7db4f1b9e36348452880271dca3b0c6338d8f0b863a4470585d50aae390c7c08d030a3e0374202810d081a) (ReplayFast.packedGroup 6 0x321452a8df9191a309470185c31c423f242e78ae915e23bf42e684051f7a28f451f8f27007e03046618a41054e31d2520cf011ebd2ba60618e030b8617146428a5515d237e42028cc30bae0bfc7de81a114822cea574cc8515d2175c17f8fbd01e229042e04ae9990a2bc468180c30b8a29546468c251c06170c7108fc90b9e2ba42de8df908060ec455d8c3918c634147168df30ac62caa6f9c0c30b8a321452a8df9080632346128e030b8638847e485cf15d216f41d88c631c5a34146f98bc30b962c042ea846919fa2fec22d8c9708fa353267ec0c30b8a321452a8df9191a309470185c31c423f242e78efd0b9a17542028f0119f92bc66fc8c8d018617146428a55184a380c2e18e211f92173c77e85cd15e22ba42de8df31786172c20183b1160217542028abb166a043c0198f3d05fe175c61c8c631a0a145c7168c9717f638d45958469161a2acc5dd84790afd38d62b185d6992f172c06185c5190a29542018ae90b7a318c682851715760ec461c8efd0b9a2bc42028c971af638d467c8aa9156a37ac5528b2b0b4e15cc6cc8b0d0a96116c6ac4e2d9c5a03e42e04aa58a2e16f42348b0d08b62eec6a68aa508f6370c1ed8bbc9e7b323406185c5190a29546128e030b8638847e485cf15d216f46f9810f1f7a03c42e08a419bf2323406185c5190a29546128e030b8638847e485cf1dfa17345788ae90b7a37cc5e185cb080a17547a08a410afe3cf45fd8e4095e317545688c9715e238d27decc850186171452a8c8d184a380c2e18e211f92173c57485bd1be62f0c2e58df91dfa173401f80c118ba3ef406185c518ba3bf42e6803f190a295457485bd08060ec42ea8405157607dc0f08e7f1db2175c7ae8fc3158a2b247808cfc9cff08b47808f189bf3030c2e28c8d184a388470185c31dc237e42de8fc915d2173a698cbd91a6221544228e631ece3d3a7e1c5d718c62c445e28fc2990b173c06188b51c0621fc64687f30b86383c5a38b85190a355c2bb8e7f1e0231546fd8dd10b9a3a442e584d31c2e36846ad85d513fe38842e289f50afa37e406080bb1e4e363c4998bb1192e2b44724871d1fb62f1472e8cbd168a33943e687eb148e213c6928d3b0fca3d3c4258d2f1a4633bc5b98bb5031a397c4d28c5d07c229fc56b85450f863adc4f089db184a04ec08a8f891cb22e1c58b8a2d0b5e3cda5d8cfdb0b7a063472f8c5d0fe62ec42d38f930bae33046f88ce10b9e0f841f187c3184a04ec7c181150bb22c747198ad1182138ce08a8e590b7a134c70b8da11ab626940c6871d1c1e2d1c5c28bc51c922d0c5c18b450fd2303c4278d251a7639747198ce5177e1f343f28f4f109634bc6918cef16e631ac55b8e1913c2170466d8b8714593f6e0718fdb0b9d374670185c3031a38842ea8dd1188a3c1c6b28aa7159e3a8a748cdfb018617146fc8e7f1c06170c64685cf07c200c47484c85818617146fc8c25190a3d042e74c858a42173a73fc0c30b8a39fc6428c251e52390e6818df91bf60f140834c85990a05246fd4c859cfe100c1e080dd1e82173a73fcd571cfe17046428e430b9d321606185c5191a30947108e030b8617545fc8ad11e0237e464b8fc915e22e5273fcc8d0186171473f8c251c06170c7108c851f9222d443f87f31c1e2d1c5c2883d109a349469d87c31bd232443f48c0f18aa398c38e8f671e9e212c6978d2319de2dcc4228d311a223d442be8bb913ea31744ff85cf13c23bf457485bd01823b844d284031576101472183b110ae30b46a28d3f1e92315c6dd8c631b5d315e2eb8cc1180e06746708c5718de28b403f80f11efd32160618df90b8939fe2e780c31e023bca710c0c31c423b842de8da91cfe35ec6428b5b0baa37442e685f704e22b442e785c51de6319c6128f291b5630742e58c4314a60442710cdfb1c06170c710818d0316171420285cf1cfe04cc09885d51af637442e68bfb15a20f847a08e311786172c6d68f3d194136b613882750b8236b464482a71c123a72718cc8d0baa39fc6bd8dd10b9a09c413a8e310f86380c2e18e21031a062c2028cc3116a20f4099813112662fec5688e49134a173c62a871d0fe627fc4fa8e430afa355c2e088571772385c5368c89168624140888b611eca00a40ce85d71ed22c5a710ce7f1c42173c2ea8d7b17f62b445f28a550806101406e8d0f0b8232ac79e8dfb02920f845e18f411d52172a687ce7f1c422f9452a840301ba32342e785d51af637442e682751c06170c6fd814907c232b46878bac97cb39fc7108c8d0b9e17546bd8dd10b9a17dc13882751c06170c5f285c11bf605241f08c251e2e322479c810f1502024c61b4be59bf639fc5da8bb11c4232342e78c5d0baa35ec6e885cd0bee09c413a8e030b8605241f080c3184a030478b8cad1e822f945348115023e15f42eb8ed9177232cc6b74c55962a2f5a701ce03162a2f5a701ce211c0637a42e0843501863c046c74e03991a380c3e18e670e3a31545a18f650fe62e5c6788d170fb61f7408b81271b0233547108c5d0b9e3bf42e680bb148a3c045b48f5b0b82365c06b8f6d0b96339c52a8f411c52388c6ab85771886344c71984d31cba32d47138f629eb7388421a80c31e02363a62ace211cc6170421a80c31e02363a5cbce030f86399c6d08d5b0f6a1f2c5cb884718aa030c7808d8e98ab)))) (q (q (ReplayFast.packedGroup 6 0x3f5c5e98f811e1a2b2c06185c51e6220f406d85cf184a156473287c3162a1c7406e8fd717a631fc06c85bd1fa637a46488d1b109a34743f48e631ece2e644248d2f1a5a34ec54e885717b234a46778b7316fa356c3da8e211f02280456189f5162e175c2ad8b411262269461885c310fa399c52a8bc107e234445a187f31ba62c347a88e4f14ca39ac6a98907171d30c67eb8c7f186210645f04c31818617142e68fd70b9e2c5406e8c311e6230945e98c7f01b216f438e80db0ab239947e98a9d1682330c6418be09987330c06d8e6d1ee62d2c6448a8118dd2f860618f011b1d2a7671085d70ab617147c08ac3153a2f842078411187e2d4c60685c317ea312c6c18ad31da6063c7508e871f0e2c227e9c5c51f02280456189f5162e175c2ad85cf0ab220f456587c30b8221547e98a9d0ace30fc78f844116a61fcc2e1887f17ea2bb46258d83134a063c5698f851da63a841028f8f1b8130264f085cf0f8639946048d1f14592f062e78f411fae0374681851f0b962f046e7851b0a2a3afc2048b1107ce2cb470f4f299e5238840838bcb17f1390e7948c251c422fe47218d5695872b0c06185c495873f547514acb818622d27ddc1ab16812bd62e5890515e93b367318ecd0b812f2e6818d569c4338845e58fd5018617125e5cf0117963eec71080c30b8a2b2c2e785cd04ee2b0c5638b4116b2363c7798c830062382c7028a6b1dde366c74f8e270bae2b4454882fd194e308409c4acb9e0238845e585cd040e26947dd80c30b8a3cc441e8b15116a27d413b87f315962b0c6e98de516822d645d28d8f157e173c1f083e31706063c7078fc9026e313461281230aae2f746638a0117d22e0443f8d15162d2e0e06188b51c423eec2e28f31107a1fcc6f28da11ab62c54731871d16862e0c5a28f33109a347470187eb181e21246978d2d1a762e945e585cd16b2173c1f087c31bd234c46948cef16e63d9c7a788451eca03046c78b41134a24142e58c5d04ee24cc5658ac31ba6170c6cd84350bae330442b8d4501762bcc61281351796173462c81e10b86278449980c3116a38847dd85c51e6220f43f98de51b42356c58a8e630e3a2d0c5c18b451e66213470187eb181e21246978ba516b2173c1f087c31bd234c46948cef10fa34447a88e6b1ece3d3c4228d8f086a215c6a28d3f1e923f3c4958d471b36175c17e8cc11eca03042e5851f19062d044d28c5d13ea09dc5658ac31ba6316c61280bb0272089c5498c811b220b3c5348a59140239642ec8ce102362ca45994c598b8638847dd80c30b8a3cc441e87f3162a398c5d28bcb0b9a2d642e783e11bd21c743e18f671e9e21146c7843510ae35146cd85d705fa330445a8de51b42356c5a18b83168a3ccc4268d1d1c061fac60788491a5e34b469d8d311a5233bc5b98f650182172c28f8c831682081c4d2890518ba09dc4998acb1586374c62c8d61043e086c5798c5b184a04e45188c7918ea342c60f4af393c221f46888f511a7e3d247e785c30ab23be45798d3c96b32d440238b5915d52f3e0148bce9c4338842ea4ea38baa155c5784fbb818617147dd8f0117492bae5758ea297972f2c06185c497972f2c7dd8dfa97972f2c7e285ce9797173c06185c517962b1c5658bd1164e32cc5a08f011de216f46908ba5162a3c9c304802901b23a046018bcf150a32c45c885c3031e29e467d8a7514ee3a8c5ad8a9b1802353a5c8c5bd01b2171458a802916822c9c5618ac715963a7c5c88d9b16b604e454d8d5d1a9e05c40e08fc099672b1c5658bd106020bf44fa85d7162e280429a855719653e5e1378f969967160c2d24bcb9796030c65985c497972b1c5658bd1179632346bd85570ba932362ea85350b9d38862ab8af09797030c5e58e21191a2b1c5658bd11f6616f47808ef09f67171413b8fb30b86063c2e78b2f1bf53ece7d985cf04ee3c042e2804716822b1c5618e011a4237d46cd860916b603640148f611dba33140884e219c420c0c5e585cf1e02171413b8ac715962f447788ba50b7a2cbc0c785c31b360bf42eb4e218baa155c5784c8d962a030c2e24bcb958e2b2c5e88f0117963bc42de4bcb97961f0c6f28da11ab637a43da87cb191a03645638acb17a23c047108d7d0bae0bf4574883d1bf224c46dc8b271cc6030c30480290b8a2d040888e8d162a344c482871d16863d9467580a316b631a46668e9f053e2d345d34ceb818622d46f28da11ab62e2c3f58f33109a2b2c5618dd302e6215c4d28cea97973c0406185c51a42173a746cf01018618247468d210b9d3a3658a85d71a26030c5a08ac3158e2b2c06c8e051d1a29ac1378bcb172237d409c8b5b198b33147e04e9f95862b1c74f4d7d9afa2f5a7d9cac715962f447d98dc69afb173c7108ae9107a34746fc89311b722b2c6f28da11ab62b0c6e980c3116a2c5438e8e6316862e0c7018b450fd63ccc607884d109234bc6968d3b1bd235f43e18d311a5233bc5b98f011ebe215c4d28b749afb030c7808d209b8f371c7708d7c95d33cc406185c49c4317542ab8af0991b030c64685c49c071f346f48f649bf31fcc6fc8c8d81863eec7808ba49bf3030c2e24a559e02030c7004ac195862b045fc8404971f35245c74ae195c220f2575caeb18d535c666183fb1ae13ed62ea818f1f692bc60618b41190a2bc415680c30b8a) (ReplayFast.packedGroup 5 0x2d047008f311dc22fe42de8d570aca3e5c6818af90b9600ac5bf8f729e632bc40618f311c022d046168c850bae10ec2e1818f1faa101420180dd0b9e34847a0857719f6355c67a4c859e022bc417e8c851fae308a642c0c31de6173a611cc230b7a30b464284350b8238845788fd514aa3cc40618b411e52173c2028e751d9e33ec5f88c430c323122611cc2d190a10d42e08e2115e23f5452a82fd1e62030c5a08c231dc2359c7eb84051cea3b3c2e78bf118862d4466f85cb02722a445364c8595e20bf479880c3168230b46418fd518ba170c0c782b51e02182405d80c1190a3f5c2e78e430b7a3b8465d8d67080a2bac6358eff1562045408f8c430bb2379c2e54e4395e20bf47ea85c3190a3f5c0618f311e02380406080bb0c120ad40c78b41185a320c7cb80291f42390c2e08ed9022a32b477f813d1b2a32542e6840515822d445ff82731b522c345438dbd1aad3b6657882fd18ba3b6466c85d89c87170c642802915e2030c7988f011c020ad40c78b411faa390c7bc8405176e3c645f48f13196d33666168c8315e23f542208cd91ae62be42be8a5d14be340c6c24c8581863c0477985ce989331242e54c2d81863c046c74bf197e230b464283e70b8130b65f880c3116a173c52a87f3162a1c743e18e671b42356c5c58c07158627842ae8ae11d460bf47eb8fbb07e20fbc2ab85590ab626941f38c2d0b82215c79f8e211bd2398c7bd8931161a1ed45a18f5104ee366c6538f0b198229b477c85cb145a2f147698e4e97e3030c2e24f3f9d461f0c2e08de91922399c6d08d5b0f6a1f2c3f58f3f17e2213c5c28857182a34b42e78a550fe62c5438e8e631ece3d3c4258bd91a52349c5a18f651a562ce45b98c8515c221146a28f4b166e15746038e2115862b2c17e8f491f763f5c7e78bc107e20fbc2ab85590ab626946168b0d184a2fd46cf8a6d0b9624145328e951df23302612c0c307f63092642cac3190a0bf40618fbb1fae2f041f88f291aae2f447808dc8984b3c046e44fd78186171479880dd1fae03646128bd318fe3e042de855b1fa638942e1818f056a2b9c5ef812d19be2fd41028d709c4b033c06d8fd31c4a030c2e28f31184a1564732855b01b216f47eb80dd1f0231fc5e9883d1a3a2c5438e8acb158627843e18e6714aa2f8c1f88da10fe6170442b8dd31ab62d1c6f48e63171621347a68f6716863dec60a8d291e9e3d947a88d2d1a4e33bc4228d171cd62dcc6a28cf11e962e347a488fb134a3b1469b8f59145a3be46cd8cc09d8b21f4762818f1f223c345fa8dc70b99366e7808d9a9fa7030c2eb8fd3031e170c7808d9a9fa7030c2e28f3101ba)) (q (ReplayFast.packedGroup 4 0x3cd417e8f911f6a0ad45d58ef704e6376a7c5c5c3031e030c7798c8315e215740188f2f0b823e2c6db8b0b17ea18bc5248dcb185d385e43f85c30fe63a8c0618ef315962bc42ab8a010ab6156456189f515c2157458a871d1c2e36846ad8e0f1e5e170442a8f5f1f16175c6608205040e301c7da8ce11d9a1734498827316863022535ca6b1ddd383e578855b1c2e170c707887f0fe63a8c0618ef30f862b2c2ab8a01158627d4570855d162a1c742e589051f2e16f46b38f8b1f22170442b85d7162e38847318de916863d9c7b28b7d1cc23da27cbcaf11d46170c0c780c31de62e941f183db0aae157406c80291f2e3e847af8f8b0bae18bc7da8273150e300a7d0c0d90b863a8c0c78fa1162a00a448285cb15e2156c70b8e0f10fe1fcc3e18acb0aae280456189f515c2157438e8c5d0b8238847318de91ef22f3c5fc8b0d1e1233ec5428111008232c44988c6b01e23ed455b8a8d1f122c5c6698c5e99231f0c6f48c911e66213468e8c151a5a34ec5b98fcf15ea393a5cdc55715e12df65be8d5b1736346c4268c151a4633bc3f48b9910922f646888f511cd624a468e8c171a762dcc6a48f4f108a351469f8f491f9e3b5c4928ac91cba2e8470b8e5b1a7224345c94af19e022bc46168c850bae10ec2e1818f088217047108fd50186) (q (ReplayFast.packedGroup 3 0x3eec2e589a514d6385c5928f8a95872b0c4fa8fbb15e22b842ae8b150e3a15642ab8ea314022b2c0618d8f174a3bcc70083db07c61f0c3f98f231cce10d421d8439198e36842e088570bae330420d841f1ab6398c6f482fd19c22e2c5a18f671ef63f5c7a78f51108a35147a58f491e663cbc1378d9f025204e45fa8b949e6721f43e18e671b42356c5c58f33109a30546918cef1cd63f3c4958d1d182e34ec5b98de91eca1ed460389a50b9624146488af51d4e3bb468b8cd319e223d45c6890b1a6e350a791cea30186363c6418e0115e2155c56189a51f7615742e18a6b1c2e2c947c585cb1e46299426685c10bae) (ReplayFast.packedGroup 0 0x5eb85cf1e023eec561852117822b0c28f8b9b0baa030c6c78c831c02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10200000100000000112000000000000000010002000000000100220202000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10200000100000000112000000000000000010002000000000100220202000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10200000100000000112000000000000000010002000000000100220202000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 33, 41, 45, 56, 97, 112, 181, 184, 188, 224, 249, 256] 0x10200000100000000112000000000000000010002000000000100220202000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 16 ≠ false
    have hv : Q7.OrbitH7.ext p d 16 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)

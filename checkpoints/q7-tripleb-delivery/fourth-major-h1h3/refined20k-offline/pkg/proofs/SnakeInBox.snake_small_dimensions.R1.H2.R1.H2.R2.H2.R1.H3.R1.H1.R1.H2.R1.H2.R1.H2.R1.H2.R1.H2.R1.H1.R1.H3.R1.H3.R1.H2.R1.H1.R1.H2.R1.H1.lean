import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43d83d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x85)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15787e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xd619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea39452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda19416825)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842e821) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220430841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b9)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2b45582d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x11518d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1558fa)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x102159) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x173ee02a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10815f) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x4f01e)) (.fork (leaf 0x15e29c4782f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1548f8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e195) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1528f4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1161a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x63e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b62744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2c45682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1141b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(finish h)⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x172ede2a0)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10115f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be344678c7)) (.fork (leaf 0xee1d439863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x87)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1131e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e6f52a6)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578ad) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bd)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b45282d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1518f2)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842f851) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2a452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x2b5)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x181efc2a8)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61b43584b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac32863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1762744d81b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c48821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232463889)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12e25449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744681d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43685d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17def42a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69897)) (.fork (leaf 0x12622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629451883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x151872)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13625c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2b3)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1816fb2a8)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x115195) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10d18f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a6ed2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232463889)) (.fork (leaf 0xf61ac3184b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1736df2a0)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x10615f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba1540e815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x154878)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619431823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bf)) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2c45682d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x185703604)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0xf61bc3582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822e45a899) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e859) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x5b036)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b7)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c698cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457831) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ea2d452835) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153876)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10ea1b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c71863)) (.fork (leaf 0x1b22644a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2844e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10c17b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a899) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a42ab852285eb27fc5038ba885b326a416c42dd97322d144558aab15210b16162897d05b326b40c142d58d362e1a168c721147a1bf2167cb8d0f3a312c3cb42cd967e2ccc29542cb96962e52164cb8f055e2fac15542c7884628e45cb42c5972625e409e897c85870ed41d9817a857f412482c41f383e63a8215ec1f31d3d0ac60f98e9c854f07cc74d42a383e63a620d1c1a31b690a7e0d18db2853b068c6d8429b834636ba14bc1a31b5906460c88da6852b06446d242938322368a147c1911b410a1e0c88d9e835b06b46c44285835a361a13ac1ad1b0909ce0d68d8284e306b46c0426f801635e2136c1eb1a41096e0f58d1e84af07ac68e424183d6346a11ec1b319fd073e0e78cee8473073c67641d983b233820f7c1d919bd06ae66881ef0356330a118c1ef197d08b65c0871684572e042e7417796fe05da056cb83015901965c180648427275463489d884232e645a588b5151d083e4ae8a0513a508365c6879d18621e6a105c71f0f3508263cf87090ec5080e36c86db175108065cb889b154229aa0fac89b15422332036c06d02f507ce74a80011d2d07b649f89411751076e1098b8c8397024c04541c597161d8c6138760838333dc67c80a18c4602845c941b78c6a2e520d6cd7d032a35fa0c8cd9b1b3a063e0c78723171e06445cc418f971a063c5c741a99b162f8c6c641a79b6e36e40d2c1c103962e2c3a18b8c834736a40cc8daa81a335a46b38d3b17b634f2005c00b1ac63542005c1f301a207ac69181e91a2a076c68281cf19ea069c0d281a9035a06dc0d1800b20ae4154642400b8016324a0d1c1a3194106de0db8caa835b06b465c41a9835233220d2c1a519b1069e0e28ce681a307ac0f481b3039e076469b8d391a4e34846888d131a1234046778ce103da06ac0d38cc1198632f465880d1195d07b66688ccd03d907ce0f581e9036635346a78d3b1a7a07c46998d211a2633fc67b8bc919f107c669e8d3b1a4a2f5469341ef83de32b40c48cae83df069c65841ed8d5a2e220f5cd17032e34620f4c1b303b6340a0d9c1e903d606cc0d581a719a633546668cc1198632f465880cf195d07ae0ec8ce283d3073c67841db83b607640e28ce483b7073c67941d999b6000c66e41cf99d2064c67541c5834a06cc66b41a58352069466341a9835a06a465b41ad836e06b465441b7836e071482a9053190507160058c90836f068c64f41b3834a06ac66241a58352069465a41a9835a06a465341ad835a06cc8299051190106ce0058c8e835b068c64e41ab834a069c65941a58352069465241a9835206ac828904f18fd06ae0058c8c8353068c64d41a7834a328c0d381a9209a412c63d41a9801632220d3c1a3192d06960d281a7209e413463e41a78016322a0d2cc9903472e0c64a400b96fe321a004c009184a002a0d0c0091846002a0cfc0091842002a0cec009183e002a0cdc009182a002a003c0091812002a002c0051772001a0ccc005176e001a0cbc005176a001a001c0051766001a000c0011762000a0cac001175e000a0c9c001175a000a0c4c0011756000a0c1cb8517022e920bfcb8316fe2e8a0becb81170a2e820bdcb7f17062e7a0b1cb770015057e576800a82b72bac00541599452002a0abca2700150556465800682a723240034141918e001a09fc8c5000d04f64618006827723040034139917e001a09bc8bd000d04d645d8006826722e40034131911a000a097c889000504b644280028257220c00141299102000a093c87f0005049643d800a824721e4005412190ee002a08fc737000d0476399800682371cbc00341198e5a001a08bc72b000d0456394800682271bcc00141118de2000a087c6ef0005043632280068217190c00341098c82001a083c63f000d041631e8006820718ec00341018c72001a07ec637000d03ce305800281e3182400140ef8c0a000a076c603000503ae2ff800681d317f400340e78bf6001a072c5f9000d038e2fa800681c317cc00340dd8bde001a06dc5ed000d03662d9800281a316bc00140cf8b5a000a066c0070b560012065c0070b520012063c0070b4e0012062c0070b4a0012061c0070b460012060c0070b42001205fc0030b3a000205ec0030b36000205dc0030b32000205cc0030b2e000205bc0030b2a000205ac0030b260002059c589001102c62c180088157157c00440a989fe0022053c4f900110296207800881470dec002408f86ee0012046c375000902261b98004810f0d2c000408586920002041c347000102061a2800080ff0d0c000407d8682000203dc33f000101e619e800080ef0ccc004407583520012039c1a7000901c60d2800480df068c002406d82b60002035c157000101a60aa800080c7054c0004061818e001202fc0c300090176060800480b702fc0024057817a001202ac0b90009014605a8004809f021c000404d810a0002025c083000101260408000807301f4000403780e6001201ac071000900ce0368004806301a4002402f806e0002016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xde66f98e0886d738f415d8e3e868b00f40208027171200ac5c389ef005200fc5c5837906f6178c1b5834506ee0f74202831310e604bc3cf83af0e161e545cb8ae708950dae5c4800303120daa1c7c73d066d0dae233836a831b009c0128b89007e00dc020803d000600a4015818d171e2e2c1a28b99170e27bc205838f0d4612721c7cb8713de2e3420586c9158e2b441a28b9b15a6130c1638b99098a2b8427686cd0d9e0e3c1d38b8d07fe063c10e8312874f060c2708313043a063c1d38a1d0819102e5c383790c9e1a521c7c6cd0d9e102a0c6c037007e00a40138025007a01040c4802b071e2e3c5c48b8717160de40c6811d02360ebc4f7837b171a0ef409584a701da05f43a283130809129e0c6849d173111362268313080912765ca895d142a0efa1c7c027004a2e2401e803f171600dc020800300522e3c5c389ef06f206341bd8b9906da2e545a5895d071e30e407e849d13450e3e5ca8a15071d12865ca8b4b12c622c424fc9a31872267224ec4030305126e5cd842909ca10e224cc98117250d9620e8364825304a446a89da892322d456f8368891312445cd412b973204ac44a8ae109111246214848f89ce10e2097cb8711a2193c47d86950d920c6a094c129025e23e2245c65512d6276a244c44b172d11164f7844488fb2a4c6308a9688e71c1437e445190e21032225cb9b0982305c26243fd973613941fe443989822e6a200c0fd020a1b021edd001033a400a1bcc85110be0de41b9439793de112a1b9cc0305c90dae5ca83730c660daa1a2c34517350dae5ca8b9906e62b7c45a8b4b063a0d7454c87210e3e0e444d1810306d50e4e189839682270ef45c58113075e0db40c183db11220e4a089cb99173a2e5445a811308a204745cd8a910ab21002089cb9517320ef45c5836d03060cbc1ed84391122044c0be87450eb90ede1db846f91a2276a236cfd11fa62ac4559818287df2e5445a8b4b07dd06365c6818d0432139c5cd438990a20e22235c18311322602232cb9514120cba1a4c3bd1716187430b8349113211940c1817d0f3e1cf43b04465877a18742324467942a2e52232c617069222640be86ff03050f765c389ef1716214439f811b07b90e1e1c38b9a836f06dc5c444639e523cfa230cf9503363e5a218d0230861117e50a8b9488b3304c2954453883a1492095cb99115e04ac098444d971621441de83491132187430b844c88a304741d78130889b05f40c187450235112e32788d113b631cc1c644458cb62da446889d68873100c203813087730ee48164431877240aa1bac3751725106654f8a9d1751104e327869488231cf4390833c881f2ab45d4440d96c62df2205cb4716822ea21e6c417079910264338873072e2e3a098ca951731044e098811287f70fec3604407827e054c47b440585ce2ffc1714403826604d447b43fb985a1b0a1aac35507f510065ce84390a46300429643fd882a13021d3c3fd17322ea41d38aad152d0ff65cc83f9151e2ab41fe43ff973222a41fc8a8f15560ff65a38ba887f7228c5cb411b97161d7c08d875c823b04745c543f997322a4463c8a9486db041c1b68182875f0ebc5c543bf96960efa1cfc39f170d0fc6324860e823b047c08e875a873f27bc1cf838906f50fbe1c8899887d314fc126852886db0db40a088f687bb196c468869511f6041418d43db972a18440788183114e26821e7c7c70df90f365ce855706c90e3e5ca8b4b065e0cfc083818286eb0f5c60583d886db041c1b64373972a2e641ba88b516960dcc1c743cb8f421e945d443c99fa2121c7e943c7a02e153480c43c595ce13021e0c9251862248a1dfc8b513310ef647c8c6511ed0eee4dc8ba88773409c0cf902887430e845c443af822a045c3ad43ad91a20e321d4c7d30fa205f21d3cb4114f60e0c5d48ac70f722bba1c8c96507210e8e4968ac711f50e8635d8c3b0d790dee1bd8b86873f2e1c428864d0d250e7632a8692871f0e3c5ca435b91a20d6a1cbc26305c50e4e0be8745021e1d721c8c96302f90e3e3908b4b116a05f44b18998843b08745c6438d8c9e0e2e50789d68713217c12a82e4870f2b2c5698b97083a130a1c2c793189a1e521c1c92b125a2ea21bdc69318761a421bcc85f06690dde5c5875d189a1d6a1bacb9517322b7c45a8b4b06ba0dce4b289988227044c0be437196862d245d4436f88b2302c22d434595a60d1460c84c286cb2e74126836486db04f40c1436b82aa060a1b4c91d18ca246a1a3cb8710a20d1a1a2cacb15a60d145cb4367913e2cb453342c5858a2e4a1b2c53b0a550d765cc831d04210d6e4ae8a0513b90d664b4817c82eb05d43898b9686af1074211821117390d2e2938b9c8693233c44988f8868f2e1c4f7865b0d250d1620a84c68687060c18d88a7124501c65cb845508ba01c4241817e86832e2c2e287a30ec90cfe4cc8137133d0cf60ca87cd0e061bf219dc7b70f7a0b6219cc2f904aa0ba219bcb8d0e421e4a19ac24705d90cce5ca88b113310cc61768c0705cd0cbe4d08c63133d0cb65ca8b4b12922662195c73d05a10ca656f8ae1042f085c5c6432796ba2cac5688b74864b215442d8ba88647247c630892286432e7458d8c73162d0c7e5c3809d05f203ea18eca3b147a05f218dc92f1252060a18acb4b17390c462e2892f11f90c0e34b8b868603) (ReplayFast.packedGroup 6 0x2e1a2fcc695170d17de0cb86468beb25fc5c945f393422e522f8c99b172917be4d18b948bdb25ec5c9434d80020d322f5c97d172517a600186008bcf066c515445588aa2e5a2f2c19502b90f461e88b9287ab0f545c943d787ae2e4a1ecc3d9172517560cc873a8ba7064c04540f581ea2e1a07fc0ff170d03de07b8b8681f303e45c3403b831200ea1bec00506f9117622e8b9688af115c5cb445b88b62e5a23dc47b173111e623c8b9888ef11dc5cc4215842a2e32103c207171508161028b8a899313245cd44c389862e6a263c4c71735173e2628b9a8b9b065437e42a985522e3a155c2ab171d0ab61568b8e8b93132c5cd45c194d62e5a2dcca6d172d16d63b08b8a8b671d6c5c545b18ec62e2a2d7c75d171516b65378b968b5706845ba45a9933e2e522d3c9991729169658b8b9c8b472c6c5ce45a180122df22cfcb13173916765328b968b372c745ce459996322e722cbcb15173914962928b9c8b2b1b045c4432f865e2e522c9c1930c1d16463628b888b1f1aec5c4458d8d862e222c5c6bd171109d635f8b8884af319c47e4047808e17345c541d984ea095c6b88d7301a22e246a88d571a8207642c4cd250cda349a12bc2571aa100fe7ac803f1eb507fe0ff8b8a8b0f0dfc1c0817a865b2e5445a832c8b072e340e3818703b516064e98c6713b115fe6f687a71bdd0d9e1b38b968af7283c4688922884310840bd45758312234c2f085b484172e343cf820a8adb2e3416783590f46060a2a2c545199d095e12b8d5a8227044c80e45678226406a0e0c1c119f5145e28b8d0a8acb1e545c6456384fa2f9414045619736135403484150991157e7ac89af1eb5156e3d982430306154e002817e8a0339ec11e8e7889d339347148e3088eb3c144988f0680d32b842748b9880c701a403181da876317945c44319863614040c1421b84362e32137cb2b164a2ea2135c9ab134e2ea2134c1bf05ee0baa12dc5bf11f108f618c8b8e83e30bf417241eb85fa0b940f4c26b04d205ea0d9c1bf05c906b607180e911ed06a61f389af1725068e23a8b9882eb06242da417382e605d45c541919e0a0ec478340df93ae31b44e9400b8352154c0d18191039e36640d6825b047a002c0d981e903d635e46bd81f104de349c6928d691ace33dc67c80df0cea2e1a137ccff1a2609bc6938d691a121a7c5c4426f9a42343c68f8d351a9235446af423d847a34bc13780d11a89096e13780d104b635246b0800b1af5154e0d38dc28353375c6ea85531b8a06a46e34553839e365414a829f050b069c6e041cf850a154c12b8d61039e096c6a545539aee095c6ad8d5084af073c6a38d4503e207660d58d2a839f06ac11e8d308357095c2a9855b039e07642a281aa8ab7070467e45538a2e34322a2cb891996179466645439d0e001c74445419d820014761453d9d9e237476840419f1601047c445338a662e5c7f78acd1fd914ce7f6836f1fdd044e089901909b6405a089cb970226406427890168227044c5ce4529a072068481d426da0820024821425b847a34d4136851703d2344211ec25b0a52070411e45298a2e343a0e0ccf703822e1c04f8cf88a4f2e5475988b71d690a961528b8e8a3700f40be88d913a501c65cb841500e1145e68381b71a1114566b38d690dda1b9c0c1450f9dfe3c4c78a8f051e0e3be46088ef08a1b235c4f785bd11f1141e2e389ef0779140e38f879882732e5c09c813314c9140644c890089ff23ec48085c50266060a27ec935030513ee0c781b7054912367e8848d1fa503ae5c6879706b203ac0c144f9972e29ac62e8a6c89ef2e24081810b0d7913d64bb8b9289e709145d34359971a0d6408b8796855f0abc5c744f18a7a13b626d8b9689d714a45ce44e190ce1aea26fc75f1715136e59885411739135e5c486bf020213063658182897f22d44d144b78d322e1a25acbcb04fd12c615a816b05010ae62a282b904f9092e125808a82c30ad41248161050112be5cb84d5083e1152256c483090a05fa254c0d301aa05ea253c437086a05ea24ec4d109b22e9a233c93d1286060a22fcb93113e279c4a88b2d089911465c9897d18ba25fa080cb890d7e040435d444d92f22e4a206c539083a14ba205ca67172d101615a82ac87ff0adc0bf43dd8dd21bac5d443c795462a7c54e8aa103061b8c3728ba8873f3f445528fd28713276c62189dc870f09ec5e2827e86df135c5cd416d82da0dba1acc79317190ca65cd84c9181e130a163cb6912d619bc4e94219858e10e20c6c7c10f7a2ea201ec96b06b1009601e8b9d004a15cc5cd412f91aa05f2095c96911aa2752089d01720320f1c59a8b9281db1e6c6168798807b2e6c012803d0af22e1c5ca89ef06b501065058b94807f26f44db818280532f9c10c4025807e2e2c01e8b870082000c014802b004e06245c4818d173a0e1c1c4839f004a2e1c1bb8b9d13de2e2c22f8349025e2e4c385853f04aa2e5c3278b9b083a0edc2924025805600a40c68b9d171a12245cc8b8d004e00ac014803d008200fc0128b89031a00dc001818901da2b84194821917ce2e3a076cb8d171e2e2c5ce8387170e0e241cf812f075e27bc1de811d0256046c063845f089a102c5c98c3b076e0e4c3a2817d01da044a1d3c99d172904be5c389ef025d06360c68b8e868b0c6c47d418d868a06321bdca1108a1))) (q (ReplayFast.packedGroup 6 0x39c2d9472582fa1c540ba4723909203e639f8842808b2e1c022814d01f11afe29c86be891f06d4247415180d2139448d414f82a2053c5d347178b7a05d238ac74d0e9605f2389c1bb02f51c365c68ad90f4a189a37ec10104ea03a4362447d88fa2e6237dc31305dd03ae48d891f026a03aa37cc7470e8a05f2311c10b021a188a37bc5bf02e91bd65c98619167a1bc2379c669170e212c364861b13de0c0a378cb93113e0c9a377c183063622a449246ed972e16b42dc889b0e1e060a09fc5b9027e102a375ca2f146205f2374c8950c19136e26d85390b311b9e12f815c8d8b2a8455181828d87108c20a8429172e2cbc2cb46c18a121afa050c0a1170d00a65c68029042d1afe26d85968d7b130c5fa85c88843107c21046bb973a14fc12e84ea87d30fa45ce46b986a20d3235bc1870bc91ad6110822502fd1ace04e83d28a9b0c4c17e81b105dd136e26d854d172d1aae33085928d530fdc4fc8b928d4f30a45c3804713e2279c07b809d17251a8e51a8a3702f91a8651a88ad0c190c9e5c989e7089906864f681a110b60c9a34ecb87028e026407d42a79f4a3e0415346459eba3dba320cf331e9d18f67998f488c773c2c790463984723bd231bcee11de914f67708efa8a03140429e46359c8639622e8ce431cbd0a5e14b8e2c8afb385c716455b9c2e38ca143c2871c11069e0d38de48ab3372c6f24543834e377a2a0cdcb1bbd149e293863b1e69149e15186391e450a8e14785431e190a3e11c85411ded08e62938239051e0a8c75545278a4e3b8a11cc545047218dc73845458a6618d472d45338a5215647224529852e15147174297852e14cc70c4297850e14a4705428784e20a5c6fa4271834e0a1c6f041cb8326004c16181ca834f09c40d38dcc8a2f1eb411d855a879f1d2c51881950e421c1c1e743f192ca18540c987cf0c660fc2281ca210ba105e62be8178835706ac32241ef8356355c0f785171add09c60d582710a063562089c63d02250f6e1ed86408d3718f432046999f9a3f7a34bcfcf1fb91a567e68fdc8d273eac7de46919f563eea347cf7905791a367aa8f6a8d173d5c7b4467f9eaa3da233ecf291e8119ee7958f3e8cf33c0478b46779e063c5a33acf031e3119ce14e8eec83e739940f9465d9cce07ca32ace391c9d194e71d8e508c933844711400b80163802323c00b1bfd19166ab8270835719140d58d2c8c8b34a46a1426da06209b214fd02f04d90a568189034850b40bc81a41cf839e37a2118c1cf1bcd002e0e7800b1bd507661188dce839f1914142829f052a07640e78d968c8b08c46e9464384623742136d03304d90ee681283b8822740540894641a026044a2b3d0110acd18fe807856687b73fac1ed463d9fd20f6a265cfe7099511867f284ca885f3f8c21742bd9f0e0af2158cf85056101067c1846100823e3a230c4611f3518ee78f86399e12150e77985418a4e3b7a14eceb105390a6e757829a85273ab4149453d9d520a3a293c2a30a7a150475385271d6d15062a08ec48a7b14f476941f39cee07ca139ce7504e5090673982408a0339bc11c42a38c6e0a8c2a18e6d0a0239f22a1c5431d1518de72b86359c82156671585459c2a14ce70385299be20a5e6ee8287834e3722138cd6d03dd069e28b81a7052e0a1c6c78d6b04e1069e0d38dba8a2f3554281cd291a7d070665e81c0857f32ec0e0426d857e09b4294903e84db09b482342bf857e140c294903c8a0709b482243db87b63ffc2998ff487b70f6c80444cb89963ff42998ff289970f6c803442f885e3fec2998ff0885f0f6c80242bd857a01047c942bd88c23e7a158c2b100823e42158c4611f390a9e15380411f190a9e2308f98853b0a7415385271d7d0a9e2a08ecc853b14f476d429b85360a742938ebc853b1504765429b8a7a3b62149c2930536149c75d429b8a823b22149c53d1dad0a3e14782930a4e3ae2149c5411d8d0a3e29e8ed483e707cc14785011d090a3e2a18e9284e70af413985011d0509ce2a18e9084830ac412085011d0109062a18e8e84730a9c11c85011cfd08e62a18e8c846308c414e81d91b260a4a118c1a71b7d07be0f7829b051e09cc6c841ef834e36f20e0c2410a2e070411c81ef04621512211c42f1732108c5198b96898b3fdc0348ff8869330d41a444b597122e3443286bf024a1e52258c5570ab212fc5cc406d97362dac26284cb03a601b20aec195038e061c0ae4473837e07c2203cb8d0f3e140a045c1930122022a202c1950836059c0ae416b856a05ac25a84b087bb0654239424b8326092a0b6cb97090a05b21e3cb8f030210121bdca9d153e0f741e3400980120dea1c7c38f17190d5e20a8356841308245c5433585f20cd20fac00503e90b460ca82d086570654195430186022e7212bc13f02a6095c203462b8f5a08ec6b48d670dae1b442ad8147170d18a64ea8c4113b902b61728bf305d1012e02581b7015910062008b88867f0cfc5ca4411947a1042064c1970191189e3cb8b8c8c4b1e745c6452b8a562e72291c523173914b62968b9c88e311c45cc4623800e21f2308c7991719183e3b28b8a87a70f4c5c9460d8002223a305c19d15dd18265348b968c0f2a445cc460595322e62301ca931731067e0cf8b5a8c03001446645ff951e2e622feca97173116160d0858481f703ec5c345fb8d26) (q (ReplayFast.packedGroup 6 0x5040c148378cc61cea121cb8d10ca20da11dcded1bde08ec121817e89831b24260495991a227bc4eb494f84f201bc13e494d8bc609d24a3c8670e45114e5ce853908a5250e5c3865106051aee5ce8943086e1aec2534943973a14fc295852d04b20b0a35dc2c30d750fde1fb88d1071124fe0688d50909f19943a387dd8bbe1bda3c6c53f07a51a3e507866913a5190e35186e88bdb2b6449687e8898b2e4c42785ec83b313146ed8b8d1716371c40d81d91bc637da15fc2bf0f19044e15f81128b971f7434742a78b961f74153442f857e10ba020c7dd00811406262864284731e2c28041c1898a1e2c0e082391df50a4e3c582928a6713140e085331cbd0a6e3c5829a8ce71e2c3394231898a08c249ec4c503b1069e0e084c5034d073e26281ce8a4f07043c584c50a4e3d22147c4c50f1607041474639838213143c58638852f13140e082968a5313140e0852885470704262878b05463c822a1c1c1098a150a2a2c4c50382151249bc1c1098a14cc72c4287898a07041434271898a070413840d1898a070406846498016192234dc2bf0d350f6e15f83da89970afc2654461857e1182349c5cb0d251a462e5869085631f7415842bd8fba3dec15e49358b963e9a450c5cb1f510d5645083551725245e0c585e483ff198c4b589d2806f07fc01b8204922b10545cc491383a2074c0bd490f898e2fdc2e4490b86d6392a484cb89018a175c26b47fd90021ff40c149059732060c36288a9026123d65c582fd037e07fa474c8af0fe123362f68c590bd5232e5c5860f188e137a10ac21517ea0872464cb9b09de073421c48c78bc62b7c48d40ad85f202b2368cd690da2359a462c6c5145a11f2461c1730e220a02312cb8d10ce1892460ca2d0d8a16e2323c6a30c8e05f245fc1c9117b0c4c17548bb913a060a45cc8590b5d22ce7e8887f1fa522960e084c504e20de4143857f1bb5228e50289de912f027404f844c901b20345ca4891812e0adc14048038a96200a447c31305d9223677c8edd1dc9222e46788d302f9209e55284971731191e5cb8b2d112e102a005c4c50c8e209c6ec87df1116002a413c23100151f7e40d8dc48b972e6c7d084231f4513166c581731b190afe2628b9a838307044138b870b960afa3c5c78b0fbe2e4a3eecf7f1efa1f744fe8b86911707640e747618ec22e4a266c4e50999222633385dd0ded221e5c380d505fa010c07b48858afe371a441c4e508e122065c5804309aa05c40ff4053837a21a2012c053004a00ea43fcac1157e060a43ec3f307ea2e9a43dc9f10c5121e633385dd02e921de44888a50c1921d65cb870f10e72254205486f971204f6331866702f904ce09e81330bdd21ae0a081350bdd21a6021803a90c327c44ed485d8b2a03742c7485b970e1b2c2e18763186617e2429c6cd0d9e2ea23b1c763170d213e61a8498908f2e240c185d909ad0dbe566836e908b2e2c565871106ed0dbe1b78b968dab23ec09d88f8870b0e145c64565971a1e7c38f85648da71b543698ba890832e6c0df84d5098501d603a817e8fab0c6c3ea47c58f8a240241fc069123d1f8e49787e287570eac0bf483d8aae14ba41dcb8b0f3e1c241048c2b0c1d0d8e189836290731e7c0c141038b4e1e6c2f78103030520de3d08626900702744014831820a03f42c541ef9bda08dc6f741ab8afe376c2a040d1835603440f74829888e11e2413c2bf008e0702411cee51df120866f687bb1bdd207e7e88ac11fa500d607d803501ed206e6f682291bdd20665ca82d9093e0cbc455863103052056319817c893f127c5ca48139732068c606847890232e2c38487bb0b6120364d686310b51202e7d98fc4900f0a1414f48059bda1ecc6f7480382e209e23ffc53b0a5d1fe60b8845a8fef1264083844c8fe3224c30647ef84be09840bd47ed84a2094c0bd47e9923e317c49047e58bb2247a3f1c5c515a61df23f0cded0f5a37ba3efcea306aa3a923eecf7d0d523dfa3c5cea311423a92240c4810f151f662f781030b4d1f5e37f85cc8fab060c18c88990f8b30ac47f47c18bc62e223dfcd691ace1ef60a3814d02fd1ede2e6817c8f3b3d447b2436383920b8a1a6c36306991e6e5ca88a70bde050449247998636060c3cbc8a712490c4656583108f2b3edc3c9cfc91fb11e3e0d4817e8f1b1a6c23083b90c7e0a14218829e8f1711fc5d347838e7a1d040be47819c3638c235ec6bd173513fe49780c101860f042ed891f17362b9c1e285c9037e2e2c56984fe8efb23ec62c88fc8e6f2e6c27387368ef7178c2484777820612c45c747738c3e260a3b7cb9505b2060c45385ee896f2e1c2e188fb0e6603a461984b68edb18542c947698b2230e413a4765913e039647c80e5120111ae5c982c505b2187c23547638b861b2c25b476185b2060c44c85f48ebf2e6c0df875d97361354194475b97121b2431885948eaf2e7412a87538a7e14923a4cb93113e2cf4226454f8a9e2e6a3a1c5c7159623e239dc6330b251ce65c389f70b8e2e1c31088590bf51cde5cd81c90871153e0e484ef087103e642880f889db153c27647359726187c378473381d203942fc4731970e1b2430d83028e5f2e5c36286ec8e5b27944f9841889fb13f43fe88010e5913f63fc880110061ff427e8ba88e5b24dc0c1472b80d213bc48d4729972e16e436280e30e4f) (ReplayFast.packedGroup 6 0x2e5450288d114f20d6c5838b0b17162e345cd84ff027a2e2227fc73d0fae0b4427f87d494f704ac3e8899a8c1f04f40be88d713b5122e3078c2b0b610b161628b8686930314065876085a30b4453d85cc858b0ecc5c989e7173614845ca896106b629e41858a91172a25841d98b9313ce29e432c8001140a2344245817d06b62c1c5808b0b15ea29d45c68b9b0a2614640408083010e1e0c3eb82c5172a063c390888308e213fc034879b0c390b1653a8b8d172a0ecc5c989e706b62c2c583896114f219640008a0511a2122c0be87830fae171c57a8b9b0a1601ec04385cd07ba05cc22a84af06de1f8c1a482c495232e2c0df82f70d252a3e4f38a78951320343b74a858bb61e8c313467196d202dc05a86711309187630e8b9295071e843d282f4950300140c1494796d21f2c4a34a7f8c66163a53ecb69075225c230ec61d058913165c989a90989220e4418b9894f72e640c7888294eb2e3c28c8521172a0ecc5c98a7512c2279c53c49c196d2270253cca0508dd29d65cd830b06c62da44f3835a94e71f343e7817c88cf3c142338f0694df199c5204a6d856e025c2134a6b973a259c2cf478b9cd60c1c73441cf8f16073c5348de2839f073c6fd4a699bda37bc6ed8bfb1bb1121e7e884871fa5195e32b871694cf2e5c388889f14cb167463a840a8dbb1b5c36e818294c70924216891684ef2ff413b40318062081a530c8fd0d4e240252fc23d05de091c5c74753973a0b0c3a94609972e182462d85b886cb0d945ce46618cc219940be4227844e088c5d34a5d8c2e164a02bc17f07fe026c028c05700ba01440644a5b9b8e15645c58df71bf2206c6ec854086e72e3411e87c10c4d0b9e1b982e694b30bdc3f682e48df7091c37d4a578c9a210a199cb9512c60cca52ac061149b3d847b1855f1e8a18f24d8c2f909520b921ddc9b1077529265c5879f0e1616c245bc8b71729291604e827892cf259c5ca44c5913a131245dcb9505b2060c45585ee8e8722543a140a1972e2cb436288c101421c2c45d4a4384fe2f2c1404a4192ba28244e94a3f8a92161249acb39033d194e3298e291c6922865cb8b2f0815223e2fc81050bf5217e12a82ee871f2e3456f838e8d271a4c2bc8b9a8d272da417246918392223a2e5c5cb0d250af615e869285270af4348424184820a4a118c2311bf51e2e0e78dfc8d272284349429d91423ee2020c0411eba3dca14dc29b0f160a7477746a185363baa336c29b1dd10106020893485633ddc15846518ca22e222aec55d171d0c2e3368b88860f0c1c5c5830b10be2e1a335c66b1711049e09386a09297030c4a5412b98ae04aa321c0bd0c8523164628b98918323045cb46478c8e2e5a41bc9450c3220da4c1c9f713051ace5c9854b0d6522263a088889213030c484491597362b9c56f89150b9123a646788e88d9b193443186cd04e9123e2478b9a9473258c35041cb801a072a4c0c95f106d15d64b48980892716fc2ba448d9fa23f4c2468492890f129424348cd919a2e4a10ac2151719014e06a8052921f243c5cd46ab8f9218b430986aa89e315dc2788af509d515662808558946727ac32789d8945715e45cd4a299696166a25fc42b085a05ea164cb9505560b245cc8b51097d289e5ce84a70a4928965ce85730a49260e310889f167a260a511c8b5173128860df8b8a943f23744f389da8cbf2d2c19040d793b60e24173865f01ae2e1a50dcf750561252e50d8b9685f72e544a58633065d0bc617d82f1174d286e362870f0c11286638385cc942f2e3c1898187055d284e5cc8aa11156180a3ebc71b0fad20f6131883c884f095417c827c884b1094213817a9423172c3484a0b873e2e62503c271050e0de440d8dd887db0fb45ca855f17250146028805504f9280e7b08061926a3dc4020405f956e3f4a02ec05d00c209f202bc05700be09f241cc7a310710fb67ac83ed1eb52806010801f0f7e2e1c3688b8893ff27ec2c08a05172911b61e4846d173119167828c111e0d0a9e32282a693fb274c4fdc961172904be46b812e923f283c2f1891e909b2e340e4884c8f2f28143cb49f99712283c2c741bd837206f40bd4481890205140a584ac93eb2c1c586862880b709e402d827e93d338c472348b99716171c45c42838a960274141479591421e524f2ca0f171127864ee8c3d13a50ffe15a83fe811311c40448478939b2e5c385840a938b256c4af817c80e32e5c2a5835300e1270633489be85c70bac5e982e2937f25745048580935f091c15c43fb87f62e224c5cb8710b21ff2249c493174d15d63a085748ffb2e1c4f785c70bf1128e71e87fd1c7d121e24384a3173205fc558898a934722847db484d89de076a2d5c84d159216aa095c12b13aa235c1d449a1813a117a4cfc87f0d8a2e644cec18b1025187630e8182892b12545528b98933719c4337817c933321ac1e04327813a027c1934997940a169a4c6c98d172d26565cc86051896180a050cb97165a28b44c6409f813e02824c6c609188e16b24c5c00303051836458860c930b083c50288db0a3512465028490930328d44bd497f82ca25f6182827892f72354374421195be0842439cb9702fa1a8c439497993e2279c1e9497782fa0c7445888d50c1925d65048b94868f2e1c2e3834692e328b45a58b1e92df19a45c4496d88ea3c3a072c90101ca)))) (q (q (ReplayFast.packedGroup 6 0x6e40c54bbb8a2e37ba5dccf0f16ad2ede0cc86dc976b080c3624bb38a820de25d8c25904ba05ea5d7c9e70c5109ee13d8bdf04f92eb61bc8e1c8acf0de42be44318ace10c25d5cee71df12e967878b571e6d2e8e6f68def0476065c3d64ba19e9a280a5cfce5d04811e4e1bc8e1d1c61109621287fe8a8b151411c42bf8d2a268c3c982be9723227c59687f6964b3f445928fd2970b1e7c38585b4950b2a145c64b838cc205f42ef817496572cac5cb45358aa214d4295463b8c6e18ea5c0c0c1172a0b64318846496ff0f2c16742c19c7a0b0471f4b7d823218121c7cb8d0bc60e3a5bdc1690bc92de61898b8e96ef1764399891c96e31a542318b7095132e5450a8a8896eb082c5c681830bae15b224fc8ab093d2dce1808b9896e319fc5084b6d8c9e2e22287cdd90a1e2e325b2ca0f13b52d7e07183028a1f150c2874b5b8bc205d23a4c6210e910aa61ff82a896b3091c45f45eb929217aa287c379110a1622265cef11dce143c77c8b4d12da3cec265461d972e22743fe44c5898a18723d6c7ad0f66060a531c16514c5242626089090bae164661c859089973d445ab8f651e6e132a581c1650bc9037606e80e70c4d2bf60cb818285e70bcc18782ea8c7318e431d4921924230bc49247178bbe1c5a499c9330305201e4a28a0513b5132e7a68a1b1ec2268c0308fc91f663f647e283db1faa0ee426588070c7f18fc2184afb93d625145194531973a14c42a8852a9467193c503ca0913b522964a28a09146519ee57e8b030cf5162657d8589140d1e2e57d858911490afe58182be8c772bf431d41c195f616243c581c08a67162457d85328cfb2bf433e446395fa118a0d3c589034d149e57e858915f61e2c29346398b122bec31c42978b122bec14b45298b122bec29445438b12150a2a2c58915f6151249bc58915f624da143c58915f60a1a138c58904e103462c480d086f32bec1bc464995f61922005cafb0016384471243b996060ee2218cb0308612d5e57e8f2496ab2bec7074b5395f638325a6cafd1e4d1d264fb8748968328542ec8798967f28542ef891a966b22d4302452d973a14b4602852496632e6438f8aa302612cae0b8853b08a90a8e5c4864d142a1d6c423428f95f62bf42c4828f0c762c341514b2986d6389a592c76f032e21fa58ec7c316372cb404e8b9281d7178c08080ea96332bec2c4854306f21f7c14345d18ba2090258bca0f01dd2c56468868e962705a44374b1189da112444f85ac9573227c55c4b0f82e221ba586c6451de12c0e5ca8b031732407c5a890209607407c2ae902095fb3c6c4fd8f1c89d338dc27446bf831e157454588128b3314e45ce84ed0d7e31e42cc42d5860630a416a42c185822e3a0b3c1670d6d2bee701824f1c09242e5c78e291c6a242a127c24f171d1a0613a868102e92be64d18fc890af236446d817c8ffb2e5c55085ac8e27214c42b87fc8387070c3894af382d62bca57bc6350471196632c89ef11ae275a579c3ff02fe026c1404153972e2a844c64135826a054c4ca4aef9c260dac70d89e882ab107429d87f8826f04dc0aa89948807100c4ca46e19ad2359c37086df175117c65ca83a718de17c2576c36f0b9d2bae2c48b891aa21b4413842af87fe0aba49fc93f0b1316245c44ae99c3a38c422f4ae78bc628544934ae3941e249a570c94517292b6e3368efc89eb2e4c4fb862109e92b4e29c841d08a630142964ad192c2114a3fccb9709aa1fe2567c09f04f12b363e387c902f92b262548472958f16f446b89ef11fd2b0e5cd841d0ae61d7a55ccb9313ce1262444c8d711112aae4e589d10b1d23960a7827491c7072437d45fd91c623942fd41318262318c2fe4aa785ee09540d94aa58cb21c5a290c2411c8e397228cc5210a320b92202caa50b3d062e0c5840484831e2c12042398f1608e2139c78b04e519763c5865c83e71e2c0f9428f8f160a3a31cc78b0c710a8e3c582a2954b31542cd49df8c9e27bc4ef4a998e1e130241fc4e5107d2a5e50780ea8a6f14dc2c244c78ae60d8a026cb9b082a13542634049809201341524a95876217740ed4a9385ee1bea3cac9d718e6276a1cbca0f072d19ee7728eff0a1e19d4793867b1e7619fc7a88a111eca1a5450d8795057d2a460b882f70fda025413c4a75973a2da44ae859e9273193442588428efb157c7a2431986360c642e2877c90df152c13c47c389da2cbc13c476f892a209c0bf442388462e6a30fc5dd0cad0d8e45f8bd306c5144e6f687c31bdd142e5c685e310ce0d6227fcf0512723c1a22fc36b1c8d0b1646d85e1123503f65cc85ff18ea181a077c9e711a20e22040cb9512c20ecc5c9807b0102020c04380010a3214842858513173629d45c689e7058a117c04f8a0511a20d6c53c838916162c04583830b01de11cc5c580fd171a2e545c989e714f203bc5cd8a0511a20e24185847317160d6c5838b0b0c3e13fc38881730e1211543f187d489ff13fc3078b8881fb0be413c817301fa13fc3078b8881fb2e544d680fd0b511bfe504860e890f04f44df43ab9fa23f4c559848683233c147838191075517ae596897088bf0ecc28c8083010e117c5cb88410766117c5c989e714ea144c2858519172a258403d80810106021c0008b8b140a23441ad8a7915ea2c042f589ad152205cc22a87e30ede1bfc4374a9193ce) (q (ReplayFast.packedGroup 6 0x31de3e4859298db14fc5b78b690a5531465c486c5176a176413a448f973610ac24749379c5224da4beca150c6226924a9c09112f91bd65cd841509ce1322374cedd032d174e5c989530de908ee45786e8845f003416180950ba507be6f68def04762e2c2bf8b8d03de08ba53acb9d169629d25a6c253015922065c58305110109be1378c5096532e544f7865b13f629e2293cb9d0ae61d5a1bcce13171e38a41b58526848324fc2808de3177a15041bc8b4d1c2614a41208b290ba1232e2e288ca93ef27dc5cb4387870e014207cc86701f125f60b8897c98d725145ca4bbb928a2eea3c3c23d0f0d31a6231867e830306040bf4227844e086a632c94518a5318642487110b6130fe4a28a09187d2cde4a28b3713562ae262fcd690dbe359a62ec7a30b692736599846a91f3227c59688f901ca16fc35189cc831b26ac0c6449f972a0b6424f818293ef2cf44fb4a6786be05fa1b3cacb0e220d9a4fbcb971596299a028c3ff00a205fa14cc291053209fa1dec9f70b8e0ef252bc85114ad31665cb8acb0e0a28dc1b3422f845e05fa0a5c14b02fd06364d382d90b8a063212dc8d704b5315e4a2877298a72824334858098a3067c5d445f5825e03920e6c46b05b217d20e3c1cd038d1e1e0c7878703b531363dc826a835706ac3ef8bbc988f3f84230418d831a137a02fc05f1fa131165cb870b15461702028c09700a1310631985a6976b2a7454f8bb4987f279c09789da93d3386c4f48b9e835715645de81ab16a530f645b85a6870f0ad41c34aa995523f420e3c1c702f50e1e0b7838691d328ec4744c3b9c8e09ca600c66d180130e65c385c30d9617e2034c069173513d663584f4981b3c4c33e4903913e2caa47cc89f11f118ee44f890288cf10743ae41979de211d431d41918322065c23348f5971613540b888f494b330347b247ed8a76095429247b185b21ec413547c197160bf40df888114b11b5e3f689b08bef1f044fc42958dae17da136c29504d90e9e2d48c5f074d27ae4f58b6d100d30de4f58b64986b4034296853b17a930ce11e82688ef728543bd4c31916a28544634c2f9c520902466c5e302011c56433874b0e2a198453f46578bc2195a418c4f710622332615c7f701ca1262299c0c30a65309e18d86ef0bb20c8a612cf61056124d65a2893498471a8477e4c2182160fea60fc1e30651306e0d68bf28bd7000c16c453793ce2da42f5430d861a14da3b9c9ad0ee51fa618d87990bb61fa2608c3cf02f91ede38a87b697832e2c5e08b9b13ce23446088bbb17293066375897b02f9298e0dd8a6297af2e4433e8bd6982b118c5aa8bd698232a9c4f2c30b13c92d963278b6493cb27944ed45cd8e02173214fcb9916962cd2142c285053d30365ff8f5098172e3c1b58dc7127a073c7098e1f1c5238d47258de304e62bbc5a9854101a235423d5c0dd03051b766b486dd1acd1ea63d487ab175130262288acf89da2b3a603cc1b0a493016068854098033bf45ffcf1316a92ff67a1863c917b06c445e4bfb8a7e027413e4a7b95ee14f2321cd69029e359a2f5c5eb14f62354458864297832e6c2b94a919dba2a425ddca0501dd2d367098e1b0ab62f0211fcded047e37ba548c53d08ea2ee24b1ce130a522bdc59489368beb30dc2fa48d3977637b23d6cded0f5a37ba38bc5d70c4d19762548b89114a2e1a096c015001a2a42093c12d12c6049a325c8d30c961c5a14dc65d053507ce0f9829a8ce7197433943b983e619ca14ac3b905290a161dc82848cfb2d3433e4b91969a3cf25aacb4d1e7508c61188b54839f073c5aa42739cc609ca5a9cdf916a529f64ae8a7c970b2e145c54b1197222e4a29ac53517392b4e5698b9c95d30dbc5884349819a0d2230fc74d0c3d251e33489469297031c4a5437386260dca038c021003a01c2321c0b90c851b0621186c08e931d245c942d585aa2e1a552c8d7154904c60988b9882ab05545cb47d78e7a1f5a427c8d3109d1b363668b8880cb0ec4032417782e605da116c173045918d65748b8e847318d411c4bf5971a2e2450a85e315ce142c080831a97e7175c13a4bef84ba024413c4bed9ad2359c19887be821f2e5c5f48b9903061b14100810f02612fa65cc8aa30e3a04c25f3c53b0a492f967b28f431ea12f8e16c84b097c32e64098860516a213ea549c1b1152524de49b823895532aa47e94bdf9c8e1742574ce2915d12f767a18f4c8c030b64362860103052f6e27c890982e609e2299cb89018a2422120c533048116460b5853f00ad135e5c484c10b22135a5ecc92f0bb6249a303c11f0c0d2f5e33f8f5114223d9450d8bd59f7e2e645cb8fad073e0afa5e9c2d913052f461bc855a9703031c5c04635852e0dac31a489d8c660fea300c8ab113a18020ecc1d916a5296e52d8b5296af3c445ab4bb784be245a22ecd691ace2edc3df4457972e11745f08456835f22dc4904167835e059a5e7c09902fd19ee76e867a926724cc11c4331800a1b720f4c2e3066203540f444fd9c7a13f471f4bcd97322a844548604920b033406280cb1209117e22f8b8e97970a747e449338ace18d227fcf051e0e13fc4994bc9915e231a5afcb5f0bf52f1e5c68ddb103614a25e2c4a903e125b64b68b5697873be45dc4bc1971e0dac7234149829212025dfce6104e51dbe7e8876f1fa52ef66fb8b528373) (ReplayFast.packedGroup 6 0x27045ca438b91a20e2a3a3c17310822e2c42885c713de31342d787450e8e27145ca4c4d908205cc2d7883304252c662e385ae86770cec626491780b600da445cb89162e25145ca480182d2245a3d5cacb0b39195e6ed8b8d170e34ec3688b188a17142c3d5451782fa222c32b42c19bde37b471e8e3f0582200428b4cad834a10e2266c3810999329e62d88fa9933040413a80e9030531f63888c7c98ab1b0c5cc4c4f989e16ca23fcb9909ba11fc23b4c45827a04bc4eb498f87ea263a5bec169002e2ec429d805a96e72b7c5b98b9a89ef2e242f184f68c232e340c1883901c218425b8cb8b0b8e211259fcb8d0bae1e8c16745a7942a22d43ec85a7063618cc4458ae695fb2e742ae852b04c62e3a537cb9b0b0e10e22b7cb9d0aaa2e742b782630a5516164108afd03dd0bfe17f8584874f0e9c5ca4a29807e000c27049df941e23444ef497d86de01a426444cb9de23bf433a8b710995168e2d18b9c925b0dbc19448ff938a18322d1c6a3165e168a207cacb081d228662d88fe8deb135437a47f188461bac4208b968fcb24bc19143d1925e1f921a9c35303520f42338ca15078107c60de81f08b3f222c3f8449380d21e1a207c8a1172d08665a58a2918aa167a0eac67111b622d45028b4b12ba02e405a80b7171229bc09e83970c1e177c5b18b5d16d62e1c4f184b5194e2e6c5c485df116a062459f8927125a23bc47388ed02ea075418d840f04322e6c45a8b4b12fa32643af841516fa0d5a10ccb8b092608645c6837f194a2e3a10cc44b04323112655c06119532ff47b14ca797362b7c5c68b8f048e0d8a652c7ef06c52de65c6818f16f2076a64ccb9715462a6c08a85c092fb108c516875f172d12d65c4897d0c62042c2c6440f923613bc0a88b8d0e3e12d420783f89927027413c8b1d0a7e166a37bc7470ded321e185882d05d9301e5ce8c0709d5320616d82d304f9115e5cb817f095a115a506c65b16ce28344ac4c7d97161be42d7485f85ee217a5f3c55d06ca2e3a464cb9b07022322481c355120522465cd842d0871200e5c685e315be0cda0b6cb9709aa05b2119c233120118b6182880284cf184c316859284cb099413385868a1f24fc287478b848e0be444845898f1616245c54b5197ce2e722aec55d17322d445ca4ac98196031c36e8b888a6f0dac5c7451f8e162b04538450988461074214851f0a122e5c5cc8b2d113e254463e84370a3e10d42b98ac9083a2e5c2148b990a6e2e5263ecb8b13ee2b2c205832702e609e417c4bf986360c8a392c17d0bba1c92118c2311bda073c49e8dc71b8a2fe46f7422b970e011c115403180622e2a0c6c18d171530d661a8b9c98e304bc63e4635816e32020e6c1cd172514de4a88536850f0a1c31a4b37850e321a38ac71517111e3e428878e84bb32645cb422f84ba08ba11dca2f04751836517860c81f3193407c46578e9a195a186c3f506192ae655c8b92886710cc132891688b32e7422c85228b472e742d18c710b2d255e59b8b9291d3255c47444e189c23d620d5cc930355328e13182f2945328a45ce4ca1803a00640f74c9f8046007c0f74bf180fe02142384beb808e03da355c6ab02f9116e2768b2f163625fa102c77b173100de22d8037040917265cd843917e2172256bcb97145a2cbc39742b185623d847b1855f1e5e18f2305cad70c1518962ab8b8e855328b451440e7971a2e244338b89171a175c42e81b717122e3c126800304ea039c31280dd059e063c0348b990aae02241544a458266060a51fc199007d143e2878a448bdf20e410643a98d8a170206cc0d9075112be0b9816506ed0b2e16585ee870f2e1c01a838689031304240447b972e152c5cb8351095d11de5cc847b17d611da4c7c4d9147d1e3e1838b588ccb24bc2f4445786a6115a13bc1710a9609dc58744e19eb60fb43c74481931e26442c64149971213040c186310b1901d65c485dd0cca138201bc03700e9050e2408149028612b2614cb8b0e0622e20efc1e103be03da119cc2911f900c635a817f0062085a111c2230466071211bc17f0d6a08dc0e24181971a072427783130052086c02c81808067086c01981da8607212c2fc83030b86186c3624a5b831e076a0d5c1ab14b532765cb8711165e04fa157c2af171d326e3518b9c8b772e545028b4b116a25743ec451b8c9a326c2dd851a99371a3c42b8969170532663888b2f0b71325e04d827a82d7091c17b816a992b0dbc2614c93977a15fc52d4c91834a130a5d9c435086e147c5e24a459bb22e345c58dc50afe2eca24dc587093526ee17c853f04aa29124d9c9b313762ea24cecb990aae267237fc0b9016a02dc37f460d912a1832647c889082205f2646cac31715216e5c389ef10b5322e127826306412b9e56f8ae69913157c79740fd97322b7c07e4c878c6a2e7a47ccb9313ce2e5c5968acb15722c4447c4a23813e02741a3468f90ae1a3a273c4e7144532161aa835108162b2c5cb48a18e2222824bbc95d12ed320e59786a3163d25c6597895d12e117fe03484e509de17fc3908b8c99031c843db44af972e05c42574c7f96d22e742bb8b690a590c664688318844f2e1c04c83f3028a03d20d8cb8d0362089a0d5c501171a376c6f181aa98fb05f409e86f68c6b24fc2808de3177a18d263dcb8b0e7e20ea63cc5c715961d9a5ebcfad17ad))) (q (q (ReplayFast.packedGroup 6 0x1b144a181070be108565c48b9b02b610d421b8a0909522e1c2148b9901b2108c06f8b9705be0b5c335875b116a176436286030c0a07160c780b083630ec40c787891099057e01782990d7600e4148827c82b72e745b48b9d171219ac4df4133972e0b542fe86cb0d920ea206ccb8901b22da433588d11481036606c8b99173a10a45cd40d9971a108c06f8b9705b60b5c3358b9b02660364412815b173a10d421b84a900aa2e1a0adcb6901b32e3406c874b1712219c40140d9973604cc5c6842301be2e5c16d82d70cd6056c211866b01b22e6c0998b8d0846063c10840d981b2144453a87d3130903665c68b9b0cd62d2c099842301be2e5c16d82d71712219c50480d9086a10dc2548b870a661d6c36288b5132903665c48a0914822d2c53a82a5036e03620adcb9d086a10dc2548b871712219c02ac533171228243ad86c500aa2e3a099c4230cd610a45ce8b6914ea1f443e98984809f013c5cd40b1876201a43c881da815316b462485c080e7275c63789d4809f013c3e58b9d0f921f1c415881d105e19ac21b843509522e245c38a0900e6215c4e989c50bbe1a02052c7110ecd01ce42b89d680ab2e6456f85f7116a2f82027c04f170e03540698b9b094e0152027c66b17122824027883312b1013e5cd8055086e10d45c48c4d095210a4325842301be2e5c17082df0cd601cc4f7804e80e7286403980a517122824412875b16ce2d845cc884b172e271c4e289cf01522e640348c51026102a62e7836f096e16f436286f30bf223ec0988b3902b6214a052cb8917322e5c05289ef0dfd02960be88b112f501ce5cb8a19189a28243478659138901562118b9d14ea2da44ae8c54809f2e6c21b84351712313450484a908522e640c7864b1096108c06f82e105be0b5c3358731009e2e6c21b84350952212c3358b890e6228242148b99031e192c21180df172e0b8416f82db05ae2e3c38383cf0e3a01544fd894512ba01cc0528b890e622e6c2148b9908460ec401684a700921574054860510b61b12052c84d116a2ddc36286050aba13ac276860880ab2e6c2148b990e3a037c5cb83cf0e0e10dc21a8b89171e12a4425866b0e6228240c7864b08460b8416f82db05ae27644128b6116ce01540348a8714ee173c373836f0762170409984d6809f08540348c4b14ee173c0ed83b1005a129c5c7804f0072012428285550aa20294412812f13ad02961b7806917122e5c49c827516c22d9c36584f90de6312459c85c110a60d540af83d507a6071405880a5036108565cd8437086a12a4425866b17121cc42148b99031e108c06f8b9705ae08541d8802d094e01242ae8223116a181210ac437086a12a4425866b17121cc450484291732037c5cb82d7042a22d45cc4215846e1b145bb8215109908de5c48a090852108c17082df05ae0b4c302855d0092129c0c489c502fa236406b4223971228245518aa10d8a130426b85f9104a16dc4e289d8842b219c29940a9971222ac2404073972e2e6c2148b99079e2e34383818f084601a453b85cf0dce086c1b780a9005a088c2dc85c1094e13b41aa803900920f541e985550aa202940588ba680ab2e345c48b99116a3144151860517c200142ae8b450b2a0e8415282ad10a60ec402a82150d6a01cc5c58ac5046d1c0e14b836b0ba11bce1b7872e8c3b1da45c444f9972e2cf430e8a9909f11b0e319876c8c972e6c3258429173a2da44ae86c28c972e645cd84b3005e108c06f82df05ae19ac53a84a701a62e245048b9911ba2e5c4f786f310b628cc4eb86c5106620945b08b670e060ec4373864b13891c0e5c48a09172e2a9413a83a1138a26244c88a190e0e1c7430484d7167207d449d88528dcf28641e78a5a8b073c4c60a40df81be160c5ce841d1735124e30184930c09186e4d98f5a8483206c12040d9866603642c7458397122e544ae8b6918a510ee21d843d04f10a66042802f02f5037e06f8b948413186c16a41af80d213220b3cb8b0df22b2c38888b881bf1c0c0d7802f11ba0b8416f82db05ae19ac1698b89138228245ce8b9b01be20cc40b873b1726114c4fd82c301ae059c5618329171e2e7422989fb08b2304c14c836f032a15745c481690dce2e3410485a682cf1dec45a8b8d171e059c0ae81730e8a15ec49083b100d2160a3a2c8ef11da16ba39dc9e7128a035a06fc9fd01be114c5c9470397122e544e08b99035e237417082df05b60b5c1698b510d732e545048b9d13f6035c4f38b9308b2155c5c7462595f627bc5c98ad114650a665bd816905310eb64b2873a828f051c04c80f4863b2e2c3a28c2884330c7410c41af85c2210416f8b9b089632544458b9305b60b5c3358747075a2e1c06a81af16d220cc4128b9d08b2114c2ae862513f60b0c5cc8b8f17122e545048b8b109201a45cd88d1116a1f645fa872b0a9e061c1d885e31682204410a41af875a2e1c5c482e110822e2c3a3884905be112c0348c951736222c5c982db0cd60e2c6338947171a153c58a884f12ea00f44b381950e8a1c0c25485af0d7223bc0d7497593fe114a4a3c94708a625d44fe43ad8e8e0b7c1708841192a2e6c4458b9305b627bc5c483ad13de2da4417883308a630a44fd8b95146604bc626c61513011d1e16f82e110822e2c64a888b17260b6c33582d30a96288c13c8b130e8e2e1c06a87531712) (ReplayFast.packedGroup 6 0x11642ae85510aaa019c62981491066056c09a813711621aaa087cb930ba630fa073c0d918a620cc073815d032a28c4537875300d22e4c5c0810e82bb2e2406c8c53102e14d45c38b9d02ba11644dd87530aba15540a484ae82bf2e245048b8d10ce30c42fb85e311b623643198715100605f20aeca09172630fc16c82fa82b7235c43c41499712219c0a48b891412040431880cf07f62714085832e82932e1c0238a09026e22242ee86ff171627c426c84d111ca027407a41379712282409a88ab1162060c0be863310b904d650480391831045600e82e10cd627bc53c80d9928a019c5c940d7973222ac09b813503e902c64e08b88815f3084232409b90960822033c95d12c21d5a032c9ef14f1018e58c8b8a80af0384492405582e605942d7404980922e3a027cb9d0ea614fc0b2827e8097078c5c540499712270406f8b97003a0b8416d8049009e01a40258bbb1725013e024801d01be2e5c17082db009e01245c48a09003a037c17082df05b60b5c335805517120b8416f82db05ae0b4c56f8b9b16e60f145cc88dd0d7101565c68b9d172e10e44be88dd17762e4c01984591732157455188b50c06063c08a8b79016216e42e0839b09da248c29288e7076d013e0258bbb1725012e0198459173215745518b348093007417082db009222d45cc803317762e4a024c2db05c20074024855d08b22eec5c9404980922e745dd853f172501265ce8049170e2e24504801d01be2e5c17082df05b60b5c169852b0a4a00e42ab89fb1732012c5188a2f0dd62e345cd868f10ae177c41980d70e562e0c21c8083095223bc0ae80630736248a024c04909da015c00e82e105b62ca4292404b973222d4551871f15be012c1fc8afc8093015400e80df05c20b7c027804880ab015402bca050889015616d82e1003a00cc5c988d113d5013e5cb8b991546031c0618b4b145a231414f811512fa2302025cb990e3e03f2024c049003a2e6c594852680932e4c46889ea8073257c6204033973a155c22c40318e3a1732016cb311719007606f8b9705b60b5c335842317362e240ad8429086a10dc5cc84a9170e2e3c0168c63168a2d3c0198aa3003a00c41708b9b005a15740ad842917322d2c21a843709522e1c5c78b2907d100c65c988a515f620945b08aab0c3a2f8456a8852803b2e6c0ad84291732037c5cb8033154610d421b84a917122e1c33582d708462e3c0168b4b05b6157463182e100ae0ec45cd815b08522e6406f8b9700662a8c0278e130c9235440688501039e387c3298435086e12a469d8b89170e1b440d381ab12160b5c16f842301b22e3c0168e2915de09cc14d8b4b201a0b6c2ae83c706d63db41cf8fbf1f5a0b8416980690f2202c454382170cae15f42e886a100ca14fc1f4815f1e86173c1b780391e5e01247f081730e16016c018801d09c219ea024c0490baa0aec13f8c810556078c04d804b00aa05da032cb9312222bea02bcbe917c2177c4e28057114a2bec4178a5d10ad015e5c98b2907d101560bc80ae809308a43dd8b8a80730f0c5ed4033971200cc2ec82df0cd6037c5cb842301b22e6c0ad8429086a10dc2548b87173200b402782db05ae15741e38039171228243ad803300920ec41708e131fc23db469d8b8f0c9235440688501039e387c32986d1034e06ac4858e2915de09cc14d836b0cae15f42e886a100aa0194034821701622d2c1698183000a015c4888afa80af2e4c29f805702be08942e78b8b06de0804511890880cb2e5c3ad80491bb60ec45cc855d078e28a47148b4b201a318c1b58b890da235445f0813110ba063c0d88183055a08747788005056e1ad427f8efd03de371433c8f130a8a3b9c77c8bb91e862f5a02acb9b02b610d421b84a9170e037c5cb8429173200e455082a280932e6429987910f121b1409840399736056c21a8437171210a45c78b99005a2d2c2ae82e1104a19745c983e913f6314a019cb9b02b610a45cc802d05b60b5c2ae8b4f168a19ac06f8b97084610d421b84a9170e2e3c5c48a0900662e6c0ad8435086e12a45c48b870cd628244128958806727e430e82a309f6264c4828ad510a62d844f989d8805b013c33582d705be037c5cb842302b62e6c2148435086e12a45c38b8f06d6354406885011a762e2436881a70356282417082db05a608547148aef04ea00b4019806900aa20944ac4033973222d45c48a09170e1b3448e8bcd0c0a32640a4880910da1cb4399402d88522e6445a8e130c9235440688501039e387c3298d3b17122e1c368890b04e60a6c7148f6d172e0e7c7df843708463eb40cc8aa308fa2654302818f0e3a045c6ed865700d2076c10d80331bde15f4016806509c2174425380670d42064c01c804902f2215c28885051e862bec80682791e5e132c0bb854503ca371a13acb9b02b610d421b84a917122e1c33582df01be2e5c21180d90852282410a8b9909de22d41488aa308fa26545bc802d094e064c13a883312b10a4606c8b9b09de2e240ad8435086e28242548b87042a19ac16b82df01be2e5c211842905b60154412895880ab2e644fc8055054606dc0028a13031e00cc15742758e3a2a9411bc17d025e23fa111cf5907c63d6a10ac2df01be2e5c21180d902b62e6c2148435086e12a45c48215101221b443186b10d4a0ec45cc88b50bb2124c45a8b870e5a)) (q (ReplayFast.packedGroup 6 0xb5635082d48d971a8477f466d8cda0b52363c66d1dfd09ce72482728d7339245cf42318462387a35bc2311c41002e118800a839f073c70f46b1839e38822c4c1cf0015156e2c4855a8afb16242be46578b1238722acc93f0ab1140649f850081a303442ac45a78b4e2e5231bcacb0cad0d5e0638636850f0a1c38141bd88460d5a0c5c1bd0315086610c8b9c884310845cd434b86962e72249c4930c110ab605f82ac86a70d4c5c9459f817e167a24dc49b17351aae33087248d4b0a1c6174635817e18d2108ca3d0421119e2338b9a85530aa45ce42678cc6099a071cb2d01c5026e04d8b868493092440045ab967616aa340cb4b15f9103e2078b968cf70c244c74677849e321a202c405173900c6518803080732e5450480388ceb003c5be466b8bae187232ecc4d046d19664e28c528caf1c44362889f167a29c2052c73f10720292306c8d512b61832325c8d1114518de41c87090ecd0efe1df8b948a372e2c4248c7c840b08145ca43a98ca60ea21e1c2fd078507ce5df81f287530ea40f9445f971e38a41b5865481f303e439f8a0f08be1f4c28d461f81a2140230dc1c905f215cc09a86fa830f2e3c714836b030d180e0e7800b1c42194a24cc49917150b5e5cc841505ad0b2e5ca88b5059517f64a48b948bf32e343a58b8d10ce200a2efc9ef0cb601ca245c48b171503ee5c386a901f50d5e20a85df06ad08be009822e8bbf046414f42118e4208422e8c38317522b5449245cd8e7e1d3c3ae8b8a8b7b03cc0be410380ae040a2dbcb8d15be2a1410581828b6319a45c44259813a14fc12c897e8b5f00540068bb112a5165604e897e88ab0c6c3e2403788aa00da2c2c6411499160e474817c88ab023c22a457b849a1ffa04bc02100320be41ff8097048e158a2a7cb9d05861d5a2a2c6311071150648982e28a6b27b45ae89d683632da40d8452994120e221e9cb8b10721cfc424883b030617141a084df02e60dbc22a428387a62e720b7c16f07fe0a0a291c36b15ed14467978641195104ae416812a8a1f2e5c5978a2d15ae060c62d894a80af015c48d450591a21fa227ccb870b8e223a08acfd11fa62afc24a8ded1bde328408a8b2517161ecc40d8b8c847723444b4823a89af027443744cb96d22dac5ac8b9a898314fc2b984290a5d12be5dc8b57161a18da24ccc4f0b69124e5cb8705131a22540be448186360c8c56f85db0ddd11be507846e884310843ae4469913a2e220c5c7ef031605ea22fc7d110ce295a15cc09d057111162ae8b4b08b1104e142857904d90fe615d8b8e86033f845cd8b9d049a40341808bd5083a30d21eacb9d16de0934019842917350f4e214803286f713541bd42998bc60a621e3c8d70c3d0f0e0df82e6876f2e346ec857f04650ea64858bbe869725144b08b930a7e13ac60e834a874313742718ba686f71074481435f941e07fa133c96b04cd0c0e287857c843b087414042fb947e1382162c8b515be0b12170c61b1eb10b7e5ca88b5132d0b6e041807912f10b5e5cc835f090611da16ac6750cee2c3477e42d3929a2e22157c8b515cd0ab650788af10ae246a155cb9b09de29ba152c93f0a810a6650a86c68523196c502895881532e5c44d8aa1015109d622f8b9e848b2714032424186f60c0a119cde3177902a60548b96843f108c2148994843b027c4d0421b882e20f210bcb870982104a10ac30f062e2e9a104ca65172d07962f18a1d15ca0da20edc2450f4e2e2a0e2c24705f20ba20d8c99b041d06ae5c989450931066645e8dd90a51061e71a8e4a82f32ad455d8ba882ef1ddc2d4415d90ca21c45d4413b97322e745cd8573085204ec0a48b8e829f3bc423a8bc282932e74131803282772e4c5ca8137861625145474135803a2e5208ac5130b09039e76e866d01cd043e6ed8b8d1716371c12040ef8982026a073cfad1de211d477e86790b05038e2768b1b07a5037e211806908d21812058cb97145a226c10087fd02e61f0a037cb890d8a2ed45f94067836e01d202cc4590a462e4c4aa80ee809717643f2404996d2290200ec2d305ae0b6c16f82e1003a2e3c0338b89016228245cd804901be2e5c46889c10e762e4c22c855d01ce012c607854e80970b8400e8b8911a204545cd82df003a0b84264836f0cd60b5c06f8b970092019c16982db171e2e2405888d11382282439d8b9308b215740738b9901a629bc0ca81870d6e05cc02c882510ce314c426821b138a0ec4025405980b20ec454a81db043e27143ba877f03c6314c40b85b080b32e2450481010b1e18cc5c786b702e6061c0ca836f173a11642aa85510aba2e245048b970b1e18740db8a1700de01645cb8c990dfa04ec435859d13f6043a02cc0e302e60dbc5cb80051136080447e890104661bac02385bf13e22e2c26c84d103c6053c10f80f500b22f3a071c18301c623f444a872502fa012c10d4115970e27bc06c8a3280971bdc025410f89da1492073cb991712282445a803901ce03643ec40e7973222d45048c270636039c0e2857a81cf2e6445a831b0af617642ef81830dd6284a058ca090e6e23744e0873b00662e4a033c115170e2e2406980d501622e6c5c78049003a037c17082df05b60b5c33582d300ce0c0446886b880cf2e245048b9d171a2e6c5c78b9717321dec194892d01ce2e241e7810f079e2e244338b9d171e) (ReplayFast.packedGroup 6 0x164e04f859283cf2da45ce416f83ce2e5a00dc01b02dd029642480a48c6b269c3a54357819a0d5a0dac1b50de916162c28b968b3f1e345c9451b816a146a1a5c95d069502f605e859e8ad302ec31a42ff8ad60bfa186c569061918ae3158b88804b0e04012455b8eba2e6220dc6570ab508461088b9884cf1f3c13342498836092232bc5590cad193645b874e8c7310c459b41a3916e068a0d3c1a71779059e3628167030518be231868a8c270f443cc414f9dca053c79b422193ce0882303ca0511a22fe22a3cb89141229fa269cb8b0b8a1c9a17fc4d30a8e0fd417f41f5915224a40fa445f8016117a289c9f107150afe02f87fd04060afa26ccedd1de211d4600431993ce0c6224bcfd11fa6207c24b8bec87272d841c9430d89b20c32218c8210a2610c206fcb870c9a031c06f46058d421eec36645e180be1ff45d445ab88ba09c2291cef11846148a21ec43d10510996718865704ca2eb22b3cee71df225b22a6c4750c7114a649b86e887f338fc1fc8e3c8a4711d45ff42978f7e354414b44b388722bb42258423015110c654081ee88333b74548853d0d990e4e4f685aa81c318bc3098c7681b7038406d88f6857f3f447e9805f11662af436942a39436403415f4147828e2e1a148cd510471099664f8bec84530a942b38522844b279c0d54221928a14a2072c9cb138603920f3c87f0dd907664a28bd2805300a45dd8b9482cf226c538412597a2144208bc1a5036a1e42077c4af1e6d039e6f1876881bf032c07740cf822e181a02bc06909de2492014cb95173600a42b98b9d13822e22014cb9513de196c014895f14f100a65c78b99172a0e4c5cb87cb173a2e6c32d8f2f17260724148806511a22ca44ad81670bc2015c0678029096614fc63f40299bb6002c5c78b99172a2e5c3e5900d1fc227bc7b683b1045200a421882250442371c0ec84e104c9015e5ca8393171e2e645cb865b00ca256c2f08ddb0016059c1488b610f962e745c98b29140a234445a8a0d17360724714900d1fc23db4797874303ce01a402b892506d619543ba8423024a039c7ad803f130e2a8c06f4265927a1ac432980e6819f2e5c32d806517321f2c5ce8b2911a222d45cd89ef10f2246448680cf04ca2714375870717d20a8c3c48605149e294448042a38c122a841514125925623445cb87cb173a1c4420c816713de196c21881250a9a262a20cc41907062ce430440e79dba376c40d8f431b8e076449e87310ce6039c15286f28a9b098c00e854c8eeb14fc63f41e7971e2e645ca87cb173a0ec401485cf03ce223a3a1cb970cb601944688879173607245cc891909de033c57689c50dd602a45f482a28863212c3a186f9086108a61d88775045200a2447c26311190e4e5ca8b93171e2e6c32d839300ca27ec569482d9c5220b45c745e18bc23042446c3131117007417747cb8f962da44b846f3975a1bca067c90d019d220e7978bfe91032ee4366481197262524408439396d20e4a43ccb95140a196c4ac8824819f27bc0678ca7158d136e1b884da8dcf308c37348719eb20fac7ad486f904214521a2cee5068920b65d6882c90db2eb45e847c787ce07ba164c1b705910d1636587c68237046c1a2479197161c443c844318e2231e2217c4311fc210ba287c0c3018e0334287486b9caa04d2431c9f113b91e9e46787a6872725741c941c3971605ec0e188808c5737645c68d51170e34ec36885430c55214e5c78e2906d624ca426c9fb14f22e52373c88d0dcd20ee1b589e8905b38c4288c36b0a410186288806087ef28141fb481d97162b2c52488391196060a16bcb9909ca0b5a3c6c09d0f1910865cd8013001e06ec2104811939a2e4a363cee50d8d202605d80b70dd618d224ccb8b1072060c2e284988f571eac5cb48038c9e26fa325cb8b109231ea077c0ef170d0d1627c8344872727bc32542ad9dce14f205fc2ad171e200c18985730392098c1718b8707260c2c05f80b9007a01945ca4803817a02fc2d88b69130a2e52156c0bd171a2b7c5c485e30559040e0818b948b0b135459545118b0a1442400c8dd13ad1ffe2be85671402234a174c2ed17ee0ba23d3c895147118ae5d68def1bda2e246a8862b0f4d1ff67e88abd1fa51fbe272890e8fd330343dd867c8fcb15641db8dc68fa715fc60285668f930adc64b46ef9bb21bba3e3cbff0dce1eee5868ef8809319a402447b380d2243a3d8c30710920b92012c1d300491e5632789ef0f291ea64f78a328f4f2eb444286568f232e2c56580628ab315645de8b5314d20a923c4c4ed165e13aa081ca05020518162ae85570c09054e5cb889b02a51dfe5e885210d721dde1b587028edb187c6a84769977a1f7c068475d88560d84441474f9732139423b474b93561ea43d8451b97162b2c28d4749826a0bba3a3c2c309811d166308b8a8e7700e437547318d62242a397cb9d0ae605220cfc19f137226d40c144c18aae0934260472d90b22dc2395c2a50acd146e2df851a8e4b28144af89a48a0b2814282471587f21752381ce270acd1bfe3198b888def2b7c45a89268de72e3c714836b1c6230ea068c0d1177a2d4c5348c048ddf187c6f18b53076e371c60244f59726227c59e84f50e910ea632483a883e716243588653121607ca0d3c61f034d1b9e78a8b548d9b3c545c8467d9e2a19f2350cf131721))))) (q (q (q (ReplayFast.packedGroup 6 0x200432c834b12be1fc4380828d005a1edc13d8aed101e027c0998b8680cb2e4c4a288a5106620bc30b8c3f0dd600c42b48761098a05cc567405b804e2e545c389ef16d20d6a013c0f1004e2e4c5cd8aa7026e2e52013c0f117360bdc04a8b95004e0fe472a8d3b1c2603c417b8d51170e2e24368811b1b8e2bac02d8af700ca14b45618fad05f63db428088bd1dba0ee40e7890b177e19b40878ee50d961fa47f08f43035102561f58b59171d016e0638bc70ffe1f840cc8e26804f2e540788ac31f5a0c0421182fb1eda14b40328b99073e3efc69d85011c2622f476e8e550772073c08d8dc712162efc3368b9b1aa22e1c5c486d115d6043c77286cb0fd22a9c3288269047a3f8417b8235004e06040b9803f030608041a38f430249009e5c380f1173609a411e8aa70ca208d418082fb13de3db4032853f1a76140470988bd1dba39541dc81cf0236371c4858bbf0cda2e243688d510cae2bac0df8fe105ee14b413c805b013e02543b184a70306009c002820703de1ad43bf8dd91dca258c36587e91e8606a2092cf2f0f31043e6e386571c260494087434795f6237c30041818a660602180c2fb170e27bc0788b9b154e1944426852685f72e1c1cb8b88846b2e24504875a823703c408d806597362e1c5538651172a2e6c21480d900c9046e2968301170e27bc5cc80f117362a9c32882f70a5a14fc08d8751046a2e1c1cb8b88846b08d455182f1109a1494275842305f508d65c3852d01e22e6c553865104d208f417b8b9517322b2c5c48a09046a1d6c0c1889b0a0d0c065c383bd17250bee2ae847c85e31c7c0c0c181171908d65c48b3f03032d645c7411b8a7e2e1c4f785c701e22e6c5c48aa70ca209a42fd809f04f6046c1cb8b8682372134275828d171d00b603484ef005903c65cd8573170e060443c852d02362e4c078853f1652301a078cb9517322e2c0c0852d15961834078411b970e0ef45c540f197160d1c5c3865b13de21444688065023603c437c41818a5a2e2c5c38181077a2e4a0c0cb87171614b40c08edd1a76140470981cf1b8a242c72a8bbf1de22b6c45e86730cda11d460683eb0a7e3f845cd88791596171c7b689ef11a21b545c48d5115d61b443278431109a3b9460384530fca3eb46ed8b95046a2e3c49b878f1042085a11acf4303532e641cf8fbf1dba14f44b684190caa0a8c508855f0f9611820c0cb8713de2e24327884d0a5a21e45cd8b8f05062e641cf8f43172a3efc5c38b890da23db429f8edd1a76140470988bd039e371448586731caa2efc3368fe1171614942758453084615442aa8fad1aa2232c77286cb0fd206043c78b8d1bb215fc4b1853d12da106432a82a31422157c3e5830083033b7469d85011c2622f40e78dc5121619cc72a8bbf0cda2e1c3688d5111963b9436587e91f5a15742968b9b05062e641cf8f43172a3efc32789ef1fc230e42018b8d117e15f430282a31eb23d6c1f6822305f606a4178823503011f2e79787ca88072e1c4f78b8b0c9e13e461c8b990d8a2b2c2e384031716085c385837690df0ef47974709868a1c222becb8f06d638a47098d3b1aa215f453d8475177110c669d88cb1402384c6e285591c362e2c3bf886f019610c2437ce131a7637142ac8e1b17162e1c465886f0efd19962ec866487230e442d348cf9402106a08dcb871716171c08d452d97362e1c4f788d117120e341cb8b9d0aee2e5c29d8b6513f610742968b8e8e272e1c32787131751232e7098dc5083614dc290404d809a2e6a462cb8f1c520dac31a8bde917b073c2c4404d89ca0132225c9130b0e112a45cc03902f9055631883fa811f2e5c20e8b8b0b0a055404784d502e214ec12a81bf05ee245a3bbc21107dd0f361e68b9c8c6b376445c8b8c87d70fac5c38b951712234457d446197323efc23041ab8c6a06aa139cc3b0eee09ca45ccb8b1b8a15fc3954583915a02f22b3c5671e6d0cde5c68adf066e160a30bc617130122be5c68adf0ac9228e0e8824890ff08f41c74879970e0e5c5c4481587660ed448943bd913e2b2c1de42998c621b2414c43eb97362e341f587e59712178c5cc849117290fae5c98815173a15cc12a8283171d0f8e7ac8f5b07c60fac1d04125971e1f94092888508351536778854c81d72e340758b8890531c9c34c839f1f8120565c3839717111ff61e48a0a83670bdc0d947e58a222e3a3efc5010fc901c603887be8c27285430947dd8c7e104a3e5cf3714363d3432947bb827a29020f5c435086e07aa3ccc345054507ae25481ea8f23080c0c1474b8e9615623c6ca7312e11e2630d8b9b171e098c26347758cce1f723b4c64f00c9118657c839f08c10f96350841287bf0f7c1f28ba688c31a54230475d851a11e230dcb950c3625745b48b151711137e02384de8c372e6c5ce8b8f0c351d2e3ef82328e131e742318a1b0d162be42e5872708c1069e06887df034d0a8e33f879d14220a8a230c6f51fb2118414243ef942a20541f7433b97160634384833b0915118623086a08e8718fc14247079f661c1a34bcef108ea19e20a7cedd029d01067b08040853b0a7434b472793461a5a383c9a31f951a367a98f668cab3d4434646539ea23d9a324c6490ca916262c486528017002c329469ba0161a6a1edd00b07b518fe805863e8deb403434d46eda01a0f6a350d00d0c7d) (q (ReplayFast.packedGroup 6 0x13be1a3838d0e8513a62118a2d0ead134e1898269026a2a4a262c79d07c912de57c838c80b7016c7d7400b877a002a259c47d001512be118800a89371adc00543bd877a1ada23ec0e70d6d118e3aa8759027d118643685110e061ae21f4cf4303f50ac63ce80310abe0fa20fdc1fb00623d34158444b8fb22912162ca05058910de23a824488333bc45d58418886318343c64417882e00ca076c0ed17190fb61518c69068a3d647ad83ed0f8e20b21c8cb4b04220e4217dcb890d920552077c2ad01dd0906120877d05f50b365f182cc885f3bc42b3437d8ff62ab42ea42c18d5e0b02197c407185a082a160c6ad065d0a9e53187468227013c5e5838d0226104c2178fd506fa2ff415341178a02045c358890b1c5209c401686f3058230ea20cc4751101100e23a81fa87d33cbc5d243e594360af434a835d07d2104a1cdc38d07360f921f7c6a110160eba1f5cf4305f509ce4368272843f140408b86b10b12087c3398bbf0cda31a41518f591eb60fb41a289bd0c710fa657c83db871a1a820e0c6a5126e3b9c0e043bd8a021d2c3ef40e78dde187c07343af9fb6311a1cecfd907b50e6e7ec86ec871b3f64623437d9f6a3f121bdcee70d950d767f086f4868f3f8434d41139fc2044a180cc0d0ca90bee33e86548547118c32a4245981a19fa120c67d0d15087e32b84e8842f2eb42744213895e1b32103c4af1e7107ee5dc8f3883eb2fac5c341098ebe042207ec0fd173107ae2258b9a81531ffc054410b82162e620eccc1d03d5008e1f78b948037008c00d41cd96962f9a0dcc8d70ee906d612f81b8835302e428d41a787521a5a0cfcb2116862c7a0cccded1bde08fc2794163973a2c845a1859a824b07ec0fb8af2823729cc3eb4117834e1f7a085c1d506b9042650288d106362e6c26a81bf099201a42828925171a22d40da8b9881532e346ed80a881bf2e74516865e8153206c3954025804a091c5c74025972a23440128b9d12ba2e1c4f78a331711026e1ef837c812b11d45ff402d8cae38c2014ca031912013a012c19f0aee02540128b6917362e545c38bbb17262ca42294025805a2e1c0128095033e15dc5cb8b9509ea2da45cd8029171e0a0c07e8b988053067c04a8c4316d22e1c4f78b97004a2e5427a85770052213429f852480532e340128b87172e02540cf8b9b188627bc5ca802d0e1e108c2148b9900522a8c304884d09e2157423e871d048a2a94419402d812a067c2bb8025170e2da46218b9b005a2e5404d8b2908a5026e5c389ef10962e4c3108739128a2d7c5c5837b039900b65cb8b95035200b45c38025033e02546218b99079e026c05a824481372e641e7860d0a2d00b60128095170e27bc5cb819f18862d9c5b081a91732058c5ca8b8d0052026c0128b87172e0254425819f17362e3408b8577172a06a45cc8c4313de13bc0548d3b0a022e346ed874b0d621624012819f0aee02547b68b9503522e3c5cb8b99073e3efc5c38fad1fc2310c5b489ef10963b7406080cb01be13e401f81d90a2a354c5c58dc71e5e150c40d865709d21bcc01686730cda3d0c59b8708815302a44688095033e2e6c21b8b8d170e00940d48029172e212c08b8577172a2e3c4f78c43173213d45b4811b030606641c082c3021215741f44109972e108c5cc8b8d173613bc5098a79073607d43c3898913f102a6496843911ba046c0c1889b0152143451881251711026e30388d1140a22d404d810b02121b9437189350ba106a65c380951652009404a819f16d215dc5cb8b87172a13d429f8c0683332e5c08b84ef0965058e1208b86812b067c04a8b09170e2db45c389ef14f22e52098c433093502560cf8577170e2e6c4f780950262114c5b6884c82632e1c0cc8b8b004a2e4c39c8b6c812b00945c389ef03322e2c42c8b8f1736067c2bb8b6d0e72262c27c8b9305062e545cc8b970c1a2e1c4f78b8b0b8e216404a8577171228240988423146203643074131970e1b3c5cb8b8b10b21c4456584d317321b142e385b313de1ca40548b391676085c1d787b90262058c3894199970e2e6c0cf8577171206644688625172906660128b89170e193c42d86d11aa22e6c72a819f0aee3b7469d8501172e3eb45ca84f51e862e3c1418b9904262e346ec87df0c561ac42748e2903e62efc718866d1fc23db413a8ee5040e1b2c3f481a91e5e25144fb8b81130626a46e3819884272e6c0cf8577171e0bdc45f420797320e7c7df8edd1dca1b2c3f48345054600fc07ecadf116a2cc438f8423088a03f20cfcb8713de23441c68b8883331eb411c4181873e2e5a08dc11b170d04ce0188a1a824b18344e28237159a1b0a08dc5c3096e1ccc45040f18e5a2e2a04acb870c2a0e72032c5d5033d00960128b9b0ae5016e3fe8fac809f1904655403197ba1a32016c86b1525009e09a88e2804b009c0128b9317762e52012c025004e2e1c4f7865b005a14fc5948c06805b2da4109895d172900965ca80f1173606fc17b8b99170e009c32d89ef0a5a007442f823d171e223c5c48235171a0f1c299806501e22e6c0df82f7004e2e3c44783eb08ce2e642968b87003a217c11e865b046a2e3429986c517120f1c504860d00b627bc29f802d037e217c17b80051156164401286bb0aba0a3410f804e805b060c38f802d0cb62e64419882f00620912016c5df18a6) (ReplayFast.packedGroup 6 0x2e3451581490f3e2e3c5838b0b04c61f5c28d8893017a1f1448382f905ce0ba40d283728293001c5ca8b8f03d605245cd41eb97162e6c0d7cbbb026e0f0a0a4c007172a2eec1898007172a25145c789e702922d745b188d1100e0b345c4800713ce2e544a28b8f02922ccc46881eb12e622645cb8313171a201c0d78b9907923f0476e8e550fbe140430183b90afe376435b89e5078637141528217177e19b450284750abe3ebc7b686dd040a3bc456d8f43048a20b4508882311021e7450d839d160220341d38a8910721a7c11142cd902217141d18b89171a176c3d185c5125e17a436c86db0d3e0dc413583a6844717143324205872e34f45cc83c91f823b7472a8313128a23443ef85010c060ee45c6857f1bb21adc4f389e5078637141528217177e19b423a855f1eda057c7a18e29105a1b1c122859b14361e7444082ad047235420f5c77308a904ce099859a835f281446888b515be23a42088b4b03aa2f640be82d901e61c920afcb9909ca105413185390aae14bc04083b5122607ac2198329088226720a4c313171a25144f38b97173a107413188d1140a052450288d1173a098c20e894515a6116420b83b5076612c45cc8913135a06bc16c41498292176c49786f7079a2e620a4c2cd08d503260a280c88253279c46a88931855042e6ec8dc5127a2e345c5857f04661e4c152409b8cda1312003cb9b17262e5c1898579171e042c0038c4316d22e7420e8149172a2e640af400797120c4c5cb8b93171e042c2bc8b8d040a0c4c5c7810b0af22d745b181291732088c5ca8b8d11a2178c2f68b97173210547e087df141e2e4c17f8dd91e86026c7a18b8d11a2178c2f68b97079211d47788edd1caa376400583b90cf20ef43ef8f2f1f5e3db42bf8007037e37141528217177e20b429e409b97160bf40df81b509aa158417380070992247c1b484a9047e13742718929126222dc1a88ba30906026a102cb9d083a05241024223972e2e4c29c826304360ecc1da89130491001e5cb83c9082a11d47788edd1caa002c1dc8679077a2e4c17f8f2f1f5e3db44858bbf09b214f4151882d0b360a9450d8dc50f3a1354111887105c2132400383a082530c4c5c685e309222e52085cb95171e2e4c5cb82ff0af23cbc76e83131bb22e340948b8906262e345cb8579171e2da42108b8b07fa22240854129973a2b4c29c841d158627ec1d983b502922e2c6e2891317323efc2bf893d06520edc26782fb18862d84412882f16ce2e245cb8b9d15860c4c5c6864b083a173413185310ade0ca426786431b8a24f45c583b70c061ac41b7857f1e863b747b68dd914122cfc01f8e29121619cc1e98a09171627bc2e3831d189a04a430743d39a7a0a94379866d18d22e2c2bf8dc5172e2e7420e8faf1dba354414383450f3a0f947e88fd315520f4c55786310da60fea17dcb97173a1074131853117260bfc29c856f0c8624f430186b102923efc5cc8ad307660ed44898f431e5e3ebc7b68e5505c60ee411e839117123544714890b141230145df882d0cda0d1436384a518d21e7411c83e51a7a193c17d853308d90e4611188710429042e5cc8b4b15be22d41c880390e3e042a1fecb690af22e3c1fe8b8906262e345cb8579171e2da42108b8b08222d2c63985a7034a18122d3cb970af22e3c5b4842117160c4c5c68411169631cc130823d171a18042d343fd97122e5c16b8fc117263d0c1e48edd1caa10846e2893d06262e2c1db860307721ac44858bbf0cda2e342bf8f2f1f5e3db46ec83fd03a607442fd86070a7a20b415243fd972e0ff4130837f18060922303cedd1caa24f430183b90d62242c5df866d1c523cbc5c98f6d0626376458682a5072e20b41f68d3d068a1b1c2cd850d14360ab43ce8f591eb626dc148c45d052118165c68adf065e169a124c249136118062f188ae88430bf40df875f08420b9c20f84a88bf714e4161821a84c30ff413082e2887f205417243d3972e3f447e98ab1087e0f4a252cfaf1e863cbc1518a11172a2e5c077841300623d347e88fd3143612945598af914521a6450183ee8bbf1bbc6ec8b8d171637142bf8c050f2517463ce85c39436166e5cd8a11073915f67a684f99736194c27c44cb9726254462c812f11f106be50287e3116a06bc18d832912490cd61858a0717110c4e5ca8b890f122e7430d8b8f1736072418982f9066a132c18589be8aef0ab4109435f86be05f43c18b5a8ad325445d7426184be09842c3456786362b8a132cd5101a209945c4452d89b214b21dfcb9d165e037a10ccb9d12ba28140ea83bf0b0203cc10c45558b8a17a229ecb9b15b61b9c41184750a1914961a285250a4114b64118adb0a1914962ac87808a3704f4237451793ce0d6a28ac2f7037e1d2413444f9984a13e2286c3eb14222e94099839c87373bc42178bab00620fac1cd44ef973a1f3c4b285a4898b31a41a284c4882703bc156803107d60f921cdca1109dd0a7614e839a87df0d741f784128a0f244c17344f985260e7657c8727073910de7788c23086d13c650d8ba509f113be34a84ee83031c1c0c044ef868e286c2788412873b0e341ce87dc830313d42778fbf07920602279cbcb0d320d1c279826c89f33d3450182bd09e900265a3800889df0a7427744f597961a641a3828509e718fc1c683af00b6202a278c4b70c7d))) (q (q (ReplayFast.packedGroup 6 0x280c7a18f4c81cb0c4c5c6860d1712099c647401b814a2da472a8b6316ba2e3c5cd8313171a15fc0038a2b1dba3db46ec84ff00363eb45ca810d17323f0407280c508be0ee40a482fd037e0f0c069830b01aa2e246a884bf1412222436e86ef08fa242c5df866d02520c4c5c68a2b17360f0c5c485d71732034c06a84bf037e2cbc5658711160e098c2ab840f05c6225411e861d10ba18cc4398783032a0cf406e84a9031e01a45f885c8825304a4797815f07e218cc2348d3d10ba0afc2a1823d105a0bac363834504be143441181391de1057e1898b8d1712175c44487a30b8a2cbc565871110e61a8c0ca87cd0e7a0cf425483210ece063c2ae8b4310aa156c0f685050bd22b6410141499dba02945b48e5506263764515800717362e3c00d8b9516ba2d8c08680e508be0ee47148b8d0f4617140628fc11f5a13fc5978acb0e2215fc7b68dc501e221142da893d1a7a0c1c0d287410e7a0edc1de82a505ce21cc48586f3105a0c2c3e7866d0d8e2e246a88a090dba18cc41b83fb10ba08e479782bf047a0ab410982eb04c6143209cc4e514dd04a6565871106ce31643238619160a0eb2072c007014a006c5ca8b2f18e62b2c38881831136327409c859d15fe28dc12b85bf10e603943198b88821b2cbc565871106262e345168b4b0c1a230412e8c8b0b8a1e8c0a4830b171228246478bb5113903ce2e984ca8037001c0528b2f16c62d746398b8f17362b2c5158313171a2e540798b99082a042409480a516d239541898b8d0afe28ac5ca8b9b000e2e3c0798b99082a04246e2893d076e37640788d3d077a0a9410b8bbf1f8213fc5b18b5d15961c4476e8f6d05fe3d0c0868f2f02be006c06285c50f4621142da8855034a2e246a886dd166e087c714834504720ab407782b11e9a286c15e84f5140600a417086e9033a0e44130401b86262e345158007171e02945ca80f302be04347978f431dba2da472a8dd917362e6420a810901e234f400583b90afe371449e83b7077a0a9410b8bbf0cda3f047b68183007e00146348e29105a0d143ce8a1b057a13d45018f4d01de0dac57b82f9048e006c14b41299726174c4ab81291572279c44f8783134e0b6406d81ad06760c941e585c5128217a20afcb9b1732105429c815f0436141404083b511a2281418d806912260f0426488b7088611da086cacb063103ce5978b6917362b2c3888a2b06262e345168b4b0c1a059c64585c50f4605240f5830b08422e242da8a09191e069431982e3047a2172052cb8f1736001c5158313171a2e7413180a50182088c0528b8f173a098c5cd8313171a001c515841d172a02f45c982830a722e6434080f31496294c45a899481e72e240038a2b173a098c5cd841d172a02f45c98453076a0ecc48989fb05062e6417f8f2f1e861ff4564871106262e342bf8edd1eda3764318877b08ca1d7c194810d020e371407884cf127a34f41db80f3102e20bc3f942239f5a2e5405e803f17260a0c5cc822318860f3c07088891711088e1898dd908be3db400380bd17263cbc5158b9b173a098c1418b991e860e7c7df8ac9171a15fc76e8e55077208140df83c305c63544185823d0dde11f411a890b1a7a2efc2a1820081c3271407042059dba376422f83b917362e342bf8dc5127a0edc1de82a512161bcc100c82d013503860708236814b001c565831d040a28ac0038b8f172a0c4c5ce826317362b2c3888b8d05062e6405288ab0402108c22282fb171102961028b8f14562e6c5ce826305062e644fb8f2f000e2e54306839f1f7e3eb41898dd908be38a45658edd1eda2e340c188390b8a02940a48e5506160ee45c48d5114121b7423e890b177e19b411181bf05c608f442e82cd167d0c7618c8b9285f7222439d42cd8c661e0a111cb9b171a15fc76e8dd91b8a03c42ef8d3d0a2208e43638345082508165158007172a2e745cd8acb0e220c4c5c6841d021208145c48b9d171e098c5158b9b08a60ed41d9891305062e640038b95083a14e4340856f13f60bfc18981091b8a24f41db8b8d01e234f429887fd1e862b2c388857f1dba3db46ec88890ef60ca4267864304462e54504860d15961c441898b8d13ce227c24f85c50f461d940d685b513a211a43c142239e5e03cc1e78499044608da102cb93167a279c4a2820508d61cf4148c5c518b9039619f80e50be1088e455803881e72e6c5ce826305063efc22f83bd121619cc15286f30cda38a472a82e3105a0fb41c883451aa21e7411c8a1b01de0af407942059726174c55c89e7113e17d20f5c8d1063612044e188fa82932b2c3888473108a16d40d287b081e71a547a6835d14060a145e583da817b2cf44f3889f18ad001e5158007171e2e541028b8914562e5c7d78007171e05245ca8b9b035e07ac0798fc11dba0c4c5c6864b1caa37646e2893d076e126c1dc86b70abe251406180c708da1f840668f6d04462e545cd8a2b000e2e3c0a481af03d60c4c5c6864b0179088e23a8769054a34f410b8bbf0cda38a44168f430d8e09142cd8a1b0f3a220441182ad1de20b5c1484205971606bc5cd40f386262e344f3841111a2281440381d511d205f4079832c83d728ac5cb8b8f171207ac5ce8007172a2514515814913ce0c4c5c688d113ca178c56f88af080e069420441eb879a2e6205ecc73000e279c46889e50626) (ReplayFast.packedGroup 6 0x1d61df81d514e5019e31880ae80a72e545cd8b8f00362e2c0038a2b06262e345ce80f304c62e645c4877b141202f46218825026a0f3c0298067094e026403a80e081330c4c5c68007172a28ac5c78b9b01e62e6400d8b8b173a2e2405e882f019234f417e8263037e1dec09a82ef061e0c5c4128c431e86119c7d68dd91aa21bbc24d847d073e3efc1868dc71dba3db422c8445125a0ca42a882a1051a042c268849d1c52242c797864307220264339811711a6043203ac63100e9019e5c48a090326072c033823680a728240c48381046e014c31983b10b1d0436143809a81930f3c1e3865c817b28ac003801b17162e3c5cd8b951e862e740df8313171a03cc5cc8b890ef6119c7d68dd91aa21bbc24d8dc7180a11f41cf8fbf061a098c76e8f6d1caa0f0c65182e307720c2c06a823d062e076422c8445125a0ca42a882a1051a134424e8e2912160e445df8099019202f411a8f2f1a7a026c132827481933d0c1cf8b9b1dba3db408588d31e5e080204cc09907c20322085cb891412279c44f8945183622ea079cb9d04c60a0a060c1391735028e5c48a0f119901965ce853f04aa301a019cb9b17323efc1cf83e48037001c565801b172a00cc6398b5d00ca03045c48007006628dc58380a308ea3bc476e8b691caa0c4c6ec8c73172a1f7c24d83b90cf21adc3d3801b00ca143c7e08fad171e207c1fc8b9b14563db45c688890a3604f435189e70c663cbc714890b177e136456d850d104614840858247186617da060c25d17122ad455d87a7140a0c4c5c688890bc629cc08687d70c66198c28d89e302ba163a051cb89003600cc032850f1f822e640038fad165e2d8c5ae8b69172a2e3c40f80c701862e6c5658313171a15fc5158edd1eda3764444811306262e34444801b006601942878fc11732001c0798fad16d239545ca8b8f103e2e6c2bf8a2b1dba3db46ec8423160e2c1457f86a3032620dc79787df077a002c1dc8f43007222dc3a7890b177e19b40608dc5054a0fb4416859b0a7a0d1450d86070f3a028c7ac411382de09741b38875021a2aec55a8f2f03260fc43708d3d0fbe044c2878b99160210a432680388227044c6e283c30182035425f41139caa002c1dc83bd12162efc3368e29054a20b4363834501ca08e46a840e5855a03bc1f5813281832e6c27281bf065229bc0fc8bb680cb2e245ca80070066044c3d38a0511a2006c5c780c101ca2cbc5ae8c7306262e3444485e314e617b408d8033172a001c08987a706262e344448a7316d231cc4688a0500362e3c0608b9916c62d745158aff146e291c351813d0a36174c3198837013a21844f18313171a23442f185ed140a2e6c20a8b2f0f3e030c565871107f617dc090815d0ff609bc03289b30ef21e141ba891f11de2e141e18841036a020c254411b821a0c843eb86330cc62d0c28d89e302ba163a089cb89062600cc5b48b9b14562e3c2108007171a006c5ca80c1173210545978acb1112044c5cc8b9b09ca10545158aff0d46064c01c88b70e9e110c194890f06fe244a089c11314e604340c989811736139420a88a30fd6161c6568a4882272b2c2ba8895116e147c3a7410d823605f2072cb9916d22e6c5158313171a2c1c58582630aae1f5c5c488890f4e178c09e817d0326174c319840d13f2020411e854081832cbc6398313171a1e7c06380c315961c44516871f1696183436285d501ca0c4c5c6879f0e22031c06186c50e3e17543fa8b2f159628b4538837d0c1a10445b18b5d18e62da45cd8a2b16162e24504877b191e04f42108633130211a423287e702b221140608ba881cb16942778a730fb61e0c2df8356818323ac3054033972a2e3c003801b103e2e6c5158f6d173a098c0198fad01822e3c5ce803313ee2e4c5158263172a001c1898b8d00362e6c14180fc81832e641418b9317762e6c5ce826317320a0c5c9855f1e5a3f041898e5502760f0c7a1820480672e3c5ca8007003628ac01983cd173100ce06380c3159603045cd8b9d083a098c1898b8d006603f2060cb930ba6279c44f863704b61baa052c86f1a79006e5cd8b8f014a006c5ca8b6914560c4c5c68b890c6203041e1830b048e09a411e85f681833b740528b691caa0c4c6a886ef0c3e2e34003810d003607cc6ec847d12162efc3368e29172a3eb45c780e51f8202f479780c1007e032c2518ac90afe28ac7b68dc501e2177c69e852104720d14077862f0062284450d8129000e04347d68f6d003603045ca803f017a3cbc76e80a516d239541898d510dde187c5c68711165e2e240f98dd908fa242c5df866d0196128c71485df0a420d143178a1118e63714564857f171e03c469e823901de00c450d8b9b01ca3f0457c88291596222413388730e7a1a8c3e6863114122e645b18b5d14562c042148557022630f416841138dd2178c08982bf0b16163411e830b038904a627a8a031e863d32086cb9b000e2e3c052801b172a03945cc8415017a3cbc060803f18e62cbc39a8ac916d239541898b8d0afe28ac7b68b891aa22824318810d17362e6420a8a2b160214e42d4883d09ee02041da82f9047a244c0f4410d9c5204341e181b51082234418584a9010601e443086b2821b3b746ec84b3077211f43778fc1171a37140788c051a7a085c59b8bbf05aa0d14317823901de00c450d82bd09ea)) (q (ReplayFast.packedGroup 6 0x2e343d1871680cf118403a841a809b0e341d7839f1f82202a022c7210c21002e56583430636171431d4007972a002c5c98007017900de6028460805b2e5c26a8171006e1fe2005cb9500ce002c4ae80070b6228142c0400b801600b40038219172900b65cd8067172a001c2b98b8f012a2e54033800b169625740038313171a2e2c20880c9171e098c005802d06262e3400580671716104402287cf025e001c5ca8573171e01345cb853904c6257410d8b8901020ed44df88890c52244c185897711e223cc3d88071026100b60168b8881930b1405f88d1041e16f416f40958786024e18589bf171101c60b98376809b0c4c5c68095086101160058b8f04c601140058067172a001c4b88b97083a25742cc8313171a2e2c2088b8f04c615cc10d8b8901020ed44df8a091112121c48981310616198c4bb88d506521ec40b989dd06de23cc1bb4045971200b61898b8d00ce2e2c2088573172a2d2c4ae8007137e282444484870616198c19989770002235451d88b110ee06dc318869f0d5a18a44ca8839039623c447988e7122617a43d8811d0895002e5cd8fc1173239545ca806712ba001c76e8f6d062637645c68b8f01c20bf40df8b89137e200c18586671a7a0f0c28087df001615cc2b8856b077203c41e4841509aa06d446886290ad227b47978475009a3bc433c802d14e638a439887a7115a2efc7d7816d0ce207946a884d915b624a427e850d1046148403880c8805b0c4c5c68007172a019c5c48b9901c206fc72a8b8f137e0c2c1e180f1082a234417e85730ae215ac0da895d0c5221ec0268edd1bb2200c69e800b077211d477886790bc617b42b48f2f13da278c1e487df0a02198c3338fc11eda168c7d7816d005a35a45008c5f008a136c22b402d9aa2150c7148731005a2efc13a852c809b2e6420a89bf0616200c0268587072a024c3a7814301f503c60338007172a15cc4df86630cce2e5c2d187a714e503867e08b991caa2e5403380071dba3db41898dd9171a2e2c6e2857f127a08cc35b849b07722e2444482a5042e2efc33680e101e22e5c7d783c908ea145c79780fd172a001c03385171e5e0c4c5c68edd1caa2e3c6ec8dc5127a2e2c2bf823317120a9435b8217177e126c1dc866d01c22e6444480f1172e0f247d78fc11eda0b5c7a1882d0c0e14f207ecef109b22b6c286882d104503c64df86630b4629cc093857481c3019c0038b9517120c4c5c68b8f173215cc131855701c214e410d8081076a244c12440e1937e198c5c58889141206844ae8b97165e1c4456586a3092621cc09f840b0f9a1cf43eb8c83033e02bc5a4818301c223441ad85e313c623cc2f68325108903863188b490f9a1cf41ee8711173210a416886bf116e2adc2f983bb10aa1e844328622815f0a445c5406797362e745c78263172a02bc003857300ce114c4fd8c531711019e5c7806701fa2e54057801d000e0c4c5c68b970c1a0f3c4cd80e105fa2e246298a090cb217744af8c4511ae1d34353817481c318341e7899b07262e2c0d4873f10922b2c4e28acd01c21d1407885810e462074541876b05b903f65c78b9900ce2e6a078cb8b03521d144248acd0ee2210a057cb9d172a001c0578539171e098c5cd841d144a27ec5c48a090b020c2c04c40c98fbe37645c68543005902be5ce8007173615cc5ca8b8f015e0f0c0df830b01aa07645c48a0901b21602057cb95172e02bc5cd8b8f073e3eb47b68b8b13ee3cbc6e283131bb22e34152893d171615fc1198e55105a0c4c6ec8edd1b8a2e345c5857f01e234f45c48e5500160ee449e8233077a0a9410b8bbf0cda019c7df86c7068a104c6a88f4301363d647ad89b707ce11747148238817b281446889e7128a2772057c13b17322e745cd842901332e742b982f90a4e095421f409591122e2203acac911a5019e5ce84290e5d014e35386aa805b00b44428792803737646028303159202a2003cb8f00362e2c5158b9b172a01d41898dd90036371c49e8b8d00a61f84119849b0d6e001c40f8b9517162e6c5c78a2b1dba3db40338b6918e639541e183b901a60c2c06a8b891aa228246028217177e19b404a831300362e34029806716d22e3c5cd8a2b17160f0c5ca8b8901aa02642878ac30ef502661538b98812b02545cd8b8906262e3428784210ef502565cc8fc1097e02545cd8a2b16d20f0c06a80d3173212fc0df8a6301810256778847511a204dc56d88611e5e20b404a88230a1a3eb40c5884106a2020c359407597262eec09b83c280cf0c4c5c68053000e2e545cd8b8f14562e74079826301f9014e5ca8b9b171e006c5c58a2b00a606bc5c94053972a2e6c5c7801b1b8e2e2c0038a2b1dba3db41898dd9171a014c5b48c7316ba2d8c72a83c301a60c2c06a8b891aa22824377847d180a126c1dc806717323f0425f807501322e3c5cd8a2b00362e2c0298b69078603540698067173212fc0df8a63018102667788475026e1da433c8f2f1c52242c69e8265177e09d456d84d91046091c134823d01460b4c08482bf1f5a143203acb8f173628ac00d8b8b00a62da41e180d500ce0a9c5cc406780a62e54003860d00ea28ac00d8b8b173606fc0298b69000e2cbc5c78a2d172a2d2c64582e3047a0f0c06a831306162d8c5ae8c73054e2e245048b8d00ce2e245168b4b14122e3403788b51329) (ReplayFast.packedGroup 6 0x16406d813a80b32e242f18a0f1061002e02c802505f239540a38d511bb211f401280071c26242c5df81a71f823eb45c48b8d0bc63cb45c98a0f1eda06fc6e28037172a3d0c291855f086e1e745088a1b0266002a0a3c13b05c905165c58b17027611ca07ccb8d171223446188b9481e72e645c48b8d0ef62e52076cb9b01da2e3c5c68b890ae603cc5cc877b172903b65c780ed04aa2e6c2b98363004903b65cd8573026a2e3c47182f9004903ae0e4888d117d019e6ec8dc7180a1bbc5c68e13171e0dac03340e5971a2e6456f85fd0bc62a242b28c8c81bb2e342f18b95039a22bc24f40db847a219c19c40b385762e3a058c6c51072060c38f8714815708f44128338814f2e343d180db059d01de436816e80eb01dc05580b3174d01c65ce845b055101ae444823680372e2400d8195027a2e543d38b9c80372e24507801b14562e74035896b0b0101ae00d8a2b173a06544c28b9480ab0c2c33482e880a715dc07240398ede0514246401b971e079417c81d1173a094400b800f002606545c4801b00a60b941718ca5061608f45c685f700aa06545ce8b8f03a22e2400d825103ca014c00b800f194a2e34171823d0bc6004c56f806b097e072c3a08385007a2a2c5468039171a2b7c5c485e3070a2a340ca8c1880d72e740e88b89141e0be41288017001e01ac5c48b9d032a236446d802280d72e5402482e505c63294185823d009e2e3202acb99097e072c3a08b950c661e9c0be405383a209440ca82f9026a2da441582ef0df62e3439f874d1716072c01e86c10359013e56f8b890bc628b415786fd053d006e0038e13171e354430f81cf030e2e245078f6d03d63cbc1b58e290c92079404e82f902e23eb45ce8251032a006c0038b8f03a22e2450782f903ca02740b08171173a0944027845b02ca298c2698a430f162e645c68a2d15be01542f1813506160b8c11e828d06e6163c080846301d9013e5c781d1171207945ce8251032a0be4035804f11ba014c035804f11ba001c7098b8f03a2354430f81cf030e0dac71486491b8a03443c08c3b05362e245078f6d03d63cbc0f2809d05f205c47d68b9d04a2005c0078135061639541718ca50a4208f45c6807505aa059c16985e301462bdc1bd807115ca2b7c7e08edd0a6a0afc0724071971a23745c48fad173a01c431380eb116620e41948edd06de02c47e080e480a70b9434986fb03e619a40ba81851719006e5c58dc714c6134c0688edd17323efc5c68dd90f020e5c468823b0ce60e7c6058d3d0cda006c5ef83450d8e039457b8e55026a0b1c02981a880d7001c5c781d117120be40f2809d02c205c45ce8251002e003c211842d00d62e643e1878b00aa04d418582e3194a08f45c685e301462b7c0a9856c80ab2e24507809d05f20b9434986fb14be19a42898b8d05a6028c07c8adf0a1600d42a9404f800e2e3c0e88b89141e0be40f2809d02c22e7412881ed173a07945c7804f000e07445c48a0f05f202740b089af04a2005c007804703e604d418582e3194a08f418b830f171a0b4c2f183c50d0610e426180a710fa03d40a3814d02fe0d64198404f83a232540038e131aa2187c0e7818706d638a43248dc501a21e0461d829b1712283c7b681eb1e5e0be404e816102e23eb41288017001e04d41858e5505c63294290823d171a376403a82d505a6178c051857f078a2e1457b80dd11660e145f684ff06f6063c5ff85e500aa1a1469e81c1174a0fac286803114223efc7e08a1b03d2013c0c041ed85ca1a4c37d8a5f0cd2144c5c682d301460f1407c81ed0a15013e2a6804e83e72e2404e82f905ca1a4c37d8669171a144c07c81f483db00d434e855283d72e240e88b9d04a2068a0f4c4e5112107960e88b93173a094417c81a10d26145c5ca41cb83a2001c12882f9171605945818289043902865658b3f0141032642b80c8836f12fc060403781a22e346ec857f006d06d65658a21125906c60128b99085a12f44d841af93c2218c07b41ad800e09442ca41a996d219a41c541a385f223442b48693034323444a889e713c906762b5867a8317091c348418592d20d7a0baca0f16d20b1c347417184a22c4a0b7c537187505b6709861f039e1bbc4858dd9171a2e2c6e2857f180a09ca08ecedd0cf204720b3cedd0689019e6e380671715057e5cb8b8b08f6070a0aec53b0b5d056604e83090a9209f209ccbff174a04e2099cb971f5a207c099411b8bc60c6c08d8a8882730fac018813882a31e9c0d841498dce2c345ff414391a2281418d86f680eb376403a8b8c8273284450d81338d2a2be41ae8132805300a45ca4133871a1a84098c285145609b2097cedd01dd04a65c685e3152d049e16c86d904d504863f68b9c812b00fc04a411d904611d463484d90f3a13c202dcb9b1796016a08dc7a30aa9016e08d869900b60fba08dc29d173503b65c6883916ea03b411e84fa82331b4c3c841179732204c3a7818514cd044e56d8823021504365c482bf02aa22ca085cf43172a220415883eb0b85042645389988193283c5c685e31792231c45480c881fb068c0a840c9827a032207dc9e708dd03c67968b930c821a3450d85cb14aa13d2070cb8d1072060c08c820c81930c8c4578c98812b22cc2e8400b93ce23440054075971637143e9403398d2296401940678a42233c033852080e3)))) (q (q (ReplayFast.packedGroup 6 0x3eb404e8f2f1bda078476e87c31e8638a408f8a69004a001c70984af022a328464f84e104623f045c6857f1b8e23447b687df121619cc3c08c3b0cda31a42cd8a1b0f3a149472a87d102a1047e2cb8a35146e23443dd8b88823b03dc4018b8882232e5c587817104a6057c5cd407d804a001c5cc857f171637b412a825913760ed431682c303c6075c5cb800b00fa2e6a046c065004a001c5c98b9901da2e342bf8b8b1bda2e7412a825913760ed431682c303c6075c5cb800b173601f62b98429099901965cc8b9300ca2e4c012800701da2e342bf8b8b05ee37b407d8b8f0572023401087c90f1615245c481e103ae01f45cd408d804a03ec00380ed171a15fc5c582f717262e3c15c823f1bde37b40ed8b9b037e023443e8571021d02360768b8d1bde37b40ed857f17162e4c01280f901f62e3c17b8b9b1732298c0ce81bf03de027411f810f0ae20f7c1ec834f17120094254809d000e0bdc629880305da221c0ef817b14860a2c1254065973a01942b98b9a80bb2e4c29f809d0b3e0f5c046805d03dd01f604e80ed171a15fc5c582f7193e0444401807c822315fc5c582f71bde37b40ed8199042a15c44458268821f2e2402c89be81f7091c5c740f9972627ec5cc8b9b12ba2e742b9806481db2e6c07640f392ba2e72076cb95140a00940718b9d05f22e24076830b0cd2062c5c740ed972a25742c040e3972a0be42b9825501d62e3a06fc571174e26bc5c740d181a6002a065c1a50e7e0b92061c011002a013c5ce84a7002e28ac0df854f05ee09545c98025000e02542e48c950986279c5cb800b036e0aac28a8b99018620cc5ca823d17262e5c0348b9d128a2f045c98945113e07e4053820b05b2302411240c3802200545ce84a7002e153c5c98aa7026e2e52027c02514562da40278b93037e2e3c17e81a105cd01f61f98227029603d2027cb891456030c2e48b69037e130c268819d012a2e5c027807d141e0e5c0fe80cb1456030c2e4806916d22e2404a8b97009e283c46883d105fa28b45ca85bb169622d430986c505e22a6a065cb99091e138c5c685e3171e001c04e82fd145626bc12382f310fa015407488e501e9013e5158017002a06fc00881b705562e345ca82fd037e28ac5c7824700aa03a402740c3945602540088015097e2e3c5158b69037e2e5c17e8b59048e2e245c68055172a03a4027cb8914122e64468804e80fb28ac00b801511a202545cb80250016283c03e8a2b004a0bf40df82e7171d025620f884080fb00fc18580ba80cf001c04e82f902e2006c5cb404b801a005436b403f8952034c0af8a2b171203546338b9d0d520be45ca803f097e01f40438b9901c630c406f8b8f171a093c075403f972a11d404e8b8b14562e7425480671f5a034c0af8b691caa2d8c4e181bf1eda2e244f78d3d13ce3cbc63389e313da012c5ca8475173a2da472a8b631386271c5158f6d171227bc69e89e71e5e319c4f189ed013a13b457882db087201a43cd803f1f7e3f0439b8c311719012e02588ed12fa24843cb88b51f8200fa025cf43172a11d40038e130a02073c48581351caa069c77884a90002034c0af8b9d16c628ac5df8f6d17123eb40258fc11dba136456d8301007e033406280cb0129019e20f89e71726152c16d8840807f001c7098501039e35446e380d112162efc7788edd15b6069c7a184d906022e2c5c480671fa23f4c4138ef1000e384c6a8861f039e371c4858bbf07522e245ca8f43007e030c36e8a2901d900fe7a18b951de23b740038e131aa2187c0e78dc712162efc1d480f3018e2b2401f80ec81e7354430f81cf01a2242c5df83a90cda2e240c188b302f2047c0898c5f1bde09c423040678b36044c50d80670f3a206c7ac8f5b08c20f9c2d5404b972a2e7402585bb03aa037c4608111004503b6138810f023902ee51580d301aa276c6398b9d094e03645ca4059861619a41724055861620d4172403d817e015443f813c80672e4c796855f0065002e5cd8b890016009412a805901da2e345c7803d031222245c581bf054e03e201ec0f3171e2e240768b8d0bc62e6c02c802504aa002c5078573017600f42608b950766244c074858f0c661e9c0be403d9712002c05d803d01e603ec5c940f983462e4a05dcb8f17122e6c02c802504aa002c2b9819501f2002c0ca8b89004a095402c8b8f173615cc0a281950176155c12a857303a6244c3a38081084a132a0a2c14504aa068a0a2cb930e8e2e5400889c1136103e65c581bf11a2068c5c98747172a004402489b081e700945c780590aae2e245cd82f904aa002c2b9830b0cd2198c23982e5171607440e989130e8e020421284ca81db009412a8b9b0ae6009c5c740599736002c0128059172903a611e886705c502fe18586690159009e17c802706c501665cc80bf05f209542b9805901d22e340758b8e81d32e242ec8b99116a283c56f88c70422247409e885701d211a202ccb99169622d44ae8a2d1712283c02c82f904aa15cc0758b8e80b32e342f1899504221b1409e84b4801703b45c9805900162e6c0768b93004a09542b980ad026e2e5202ccbbb1729002e0768b9317122e6c2b9802504aa2b8407c814501f22e6c2b98255171e03cc2ab8429079a03b45c48a0f001603e45cd8573004a09545c780f30aae10a429584ed01da2e4c5708b8d1712) (q (ReplayFast.packedGroup 6 0x14fc1da822f054214ba043cb9301ca01ca037c04f03a2074c17c80a104aa15cc21a85090a3a129c2548b9301162fec5ca828b00ab27040e2404f972a0be412a857300b202840248b9912ba282407589c1021e2e3417182e516ba2d8c57a8b07161603a43bd80d501a6129c194836f009e0be40508255032a01544dd85e517260a2461f80870501013e0bd858714de0004040804f171622240378173065605f42348633130221742c98105118215ec146856280df02043bd8a091696257417c80a104aa26ec5c989e700de027c193898106aa30fc1a685fe80df09e429d8b97162201bc57440878c66164a02aca0902e605a409f85b9172e2a8c54e8a9f00de046404340498ae610a42ab80490142093402a8b93098214fc1da8b950102009448982f913762e240758173141201645c680e9138226c41248195035a2e5c5c58acb137e222457a8b07161616e443989810dfe11a4082885d133d02860038024811b198453f817c8093009404680491729023602a808d05f22e4c3a384c103a6035428c404991a201245c4408d8026228c0058b9680ab234402a4087971228240aa40559712023404382f904aa17f42b989e70ad20e244fa89db16ba2d8c5858b010616015405f8473015606945c58b8d0bc61c345ca880d0b0604f43eb811b0d3e049c2d4408f800e025c256408d94122e52043cb8715f62e5203acb89071e0322039cb9712a2279c58880a080cf0ba417181d10951018e5c5885100c501462f78b8c807f0be4283401f8c9e2e2200ccb8b171a15fc6e2893d076e376423082a4802f2e547a1855f0af9004600c801f00420142007c073171a15fc5c58025000e004400b8825106a2da45cd8b9d037e023c033800d001e03540058587171221a41d8803f020228245ca403f80e62e342bf8b8b0022005c5cd802516d22e74003808f04aa2d9c5b08def1bda1ebc17c8ca10f5a234c002889b171e16445368b9309da279c01f8b9480e313b429f86f1020e2ae2033c011002e2da45ce8073171a15fc0128007171601c403a8b951bda01cc5c6857f1716004400b8b69173a009417c8067000e01c45f781e104aa024413d80d316ce2d8441a88251bde1ebc3da83bb01662e2411a8a090c6203fc200829480eb234c5368b8e80e30094008801716d22e740398b8d0afe001c5cd808f16ce2d846f78ded0f5e13b429f8b9313ce227c01f8b9480cf004400b8b69173a09540398b8d0afe00940038b9b011e2e2c0df8b6716c237bc6f687af05f228ac00584a7065214540f189bb1726279c44f806709da00fc5ca406784fe14ac1468b8e807f06ac5c9401780e62e342bf8025000e005c5ce803f011e2e6a01fc017173a01c403a806704aa01cc5c6857f17161f84402802505f2001c0088a2b173600fc0df8aa70a7e14ec02a813b172631d451889e7113e167411687190a0602340128087002102362268ab918560db446b8689045501c60398b8d0afe2e2c012801114562e6c0df8aa700e2002c06a81d9036901d600b8b9d007e14fc5c9889f13ce14ec03a825500e62e342bf8b8b100a009417c8011145616b45cd81bf154e015409d86c50fee021e4e489cf017501d6276803e80cf13b401fc017173a09540398b8d0afe2e2c3f08805004a001c0088a2b1bda2e6c0df8aa700e22e2400580d50276129c51383290a5627ec0f18b950aba26ec50488191725005e0438b93011a009406f80670022021c5c9808d173631cc00b803f00e9037e06f84a900e900fe4688073171a15fc0128011007e279206fc073171a15fc5cd8025003601f2033c073171a00440438b93011a15fc5c58b9b037e01c4012807500ce12a42c380c2811b01cc5c6857f1736009403e8b8b037e01c40038011145637b45d9800b183e26ea043c1a100eb00445cd8073171a15fc5c5802514560f0c5c74073973601cc5ce80e3004901ce0088b69002228ac01282f916b22e3a038c025002228ac009804a80cb1a4c5ce4011802202f45ca405d857221f2008c02501f600445c9800700ca03b45c6857f171608fc6f78ded0f5e076c3da862d172e2e545cd8b9d12ba024c043400995ba0022008c0711726001c03280ed171a15fc5c582f71bde37b43d781db0f6a09544dd805d03ae0fd41f989f117362e542b9800704aa18b45cb82f717f614fc0398573000e095417b8bfb04b2004406a8bc510be01d4041407380e6034c0498a2680e718342b984e90a7e0954553885f12de01d4039834b09d6235c09589d914fa067c59382f481072e241a58c5280e3001c5c980ed171a15fc5c58ded173606fc03e807104b226ec1d983b50ae6002c16184a903c2078c2c3803b074a173a038cb9300ca2e546f680ed171a37bc3da81db0f5e15fc5c5823f05ee02745cd807d13f603ec04180710952021e5ce80fb05ee0aa458e8b27145a058c0ce809d000e0bd42c0896f0366037c1f98b891006077a041cb9d145a2e6c0ce81bf13f6001c0438083172a0aa45a58163164e2c7453582f503c6160426187b30cee037c11e819b0b422ea203ec09d000e2e2c17b8b9708f6152c0b8812d038501965ca808d00ca27c41ad406581da2e345c98025013a001c2bf8b8b05ee04440768b8d172602342bf8b8b004a0bdc04e8093023a009404680ed171a03e45c9806500fa03ec5c7857f1716001c17b836b0c5a) (ReplayFast.packedGroup 6 0x2e24009830b01aa282425380d90b0201340bd82591726279c46883348067036c7d6825500223db4276808b08523d0c019402f8022028413e8563005d00ee05082f904aa2fec5cd80bb051a0b8c03381d1086a034a00ecb9500de2e3c012811d02e6028412a82f917f6018c12c8b95003a2e6c0df80611456217c5c48a09104a20bc008828b051a038c11780bb1732002c2c38189008600ec306880907620232037cbbb1725018e5c78b95002201845c5802500c60be45158b9b01d6038c5cc860d02bd018e0088061102e20cc5c58acb14922e545c48a09104a009417c801d04aa2d9c5b08c4301422e4c4ab894513ce06341108ab908a213b404f840104f2253c40e8173000a122c03183770796011c47080ff0f7a179a030cb9500c201bc5c9853f004a02740968b8f003a2e6c0df857310be0954146808280df2eec5ca4061971e0184050801117162b2c39f802517362e541268b8910ce19a46328c531112196417c8b9313f60d2c3828bfb098215740578b990dd6035c05180b080d311d40984061972a257c3378a050b0100a6103802880af3db402a805a809b0dfc061404980220344553402f89da230c104402d80c200ae3838829009a026a008c0a100222e2c5cb8b9b083a1614012815d02e200b40e18079018604fc05e8b9480232e3c0348255172e2e6c20e80a10a7615cc045855d00562e4c5ca855f005e3d0c72a80571dba3cb40b880251f5e384c7b68011098e31ac07d8b891aa23764504816d17323efc11883a9101a0eac024406980562e4c5dd8b9480af2e240158b93171e01a402b8b9480d337140348c6b162d01a62ac80a1049a00947098e55001e11841528dd9098e2e6a02bcb9700562e4c5cd841d0ae62eec017c02b172625144f38025172e028403d88d1066900ae015802f17762e52017cb9b172e009404e81470a7610740958099076612a2015c025013a2e5c5cd841d005602642b98255028e0354069402b805619a45c4402b972e14ec5cd841d025627fc40b8b971736107401280a1013a05c429d817504f218b4589894f02e63b740378077172e0094050809d02e205d4589853b04f205cc3168b9b083a27ec1d983b505862e540e3802f06de234459489ff109a28141fb8a2b18da23242ae802b172a122421c806909ce015c08188ef019e16ca03bcb97173614ec20e812a80df2e3439f834109161e7c3d287a1018227ec1da82c3172a074c514806f145627fa037c08b0aba27fc5b08b6700ee23444268a0513c604245d48183137201ba060cb970a762e6c20e812a80ef3d0c6e2893d0142384c0e78589076e242c3398b8d0afe37645cb8b9b083a3cbc7d78f6d065203042208fbf1fa20a9403b866d18d2284434a809b071a2be450d879d022a0d12017c2c3172e10745ca89fb004a02740b88b2913fe0fdc51586bd005700bc01580f682eb09345c74171804a0be20b7c475110105860b08b9482d70e641ca8470819b033438580b082d33b741568af70c6900de01b8b8a82cb091c51588bf173503160628b8b015e207418388c28023093400841618abe2f920a9cb951e86054a0afcb8910ce178c2fc8a15109e0232090c2a30efa18ba03dc2f904aa0b94090815d03e2077403d8b2a827f2e4c09f8b9a804f15cc01341559436172c08740299e9a00a2046c08d1711054e12283010abe220a0a8cfaf0832054c180815082a73bc420c8bab026105465088a1b021f3ebc5cb8b991f820f24087414d9e5e3d0c151414b971e38a441d414785f204ca08acb8b1b8a24f41db8b8d0afe3764152886d1189043e34a84b70135041e5cd8419073502165ff810f0a19012e04284bb0361004e009804a81370454083834680932e6c024809a828b10146498b9c811f023c012403980720092084c109172902660248098812b02545cd409381262e72075c24701d5009e1238026827f057c012413b8ad22e7209cc32f171904d620e81bd173901f603e80248267001c0b8412180920482098c2b1172904b60038426825709540248a24824f125c0124097800e025a08fc00702d5047600389ba8237001c70981cf0ed901de7098076811f2e64047847682331c2c56087aa806f371401b4115822a04c2003c0070049045631f80490d4100ce024803282230124099410f809204e202dc04900b500260048b9c820f01241ae4105866e2e7207dc0490799008e0118b9c81f31e9c5ce40ed8f2a2e72072c2cb1739038e02483d481bf07545ce40dd98b22e7206dc04906c9034e0248752819329045ce40bf937e2e7205dc0490d7502ce0ff8b9c815712845ce408b809214aa043cb23173902065b18b9c80e72d745ce406f972a15740bb405580aa2e52024c049173501567a1855f174101260248b8e805b2e5c29d841d0cea2e2c0dd802517160c14016404997120124012404f972a2e640ea8776809301540398055009e021c4898081000201bc0df8b8b03922e3444480a100922e644dd8b9502e62d2c3bd809306fe2bd45838b0b190a0cac1a688b880e706845c94055809e021c489808100de0be405082550ae601cc29f8bfb172a14bc146805480e701245cc804f034a06fc5c581c90ae62e3406d8b3f172601cc2fe8b8101b9021e037804f039206fc5c58b8d00922e640d282f904aa15cc00a80d301b62e5459f8b4b13821dec033808704aa))) (q (q (ReplayFast.packedGroup 6 0x2847978148804700945c78b95004e00145c48a0f05f205945c6802f15be04e4039806d00de0abc0118141008900865c78025004e3db472a80071c260be400281651bb208c44858bbf06f60ea416a8edd01423cbc0294011971e0094002803100662e5c013800717120be40b28b8d1456091c5cd81bf01d2283c02c82d3057e028c2398f6d00163eb472a8e131bb208c46a880e712162efc1d4802f0296006c16a84a9009a030c7788129143e308c56f8edd1e5e3f0423a808480172e3c0128005005e009c51582f9048e069417289e5172a2e3c012802705f200140b28b8d1456091c0038b89173606940748a0f00b20b4c3438d3d006200cc5cb82bf01463db41728fad0bc639547098dd904623544073890b177e0ea42a38e290296006c16a84a900021e0c5c58dc7009a029c09b849106f63cbc7e08088800b2e240028b9311a20202002c025171e234401382f9000a2e345cd818b17120c2c0328b94800b2e3c01288d1172a010c0028a0510c63bc4013800706d6384c7148649013a091c17c8e55012611d408d8187177e0a6c34b8b9b05d2062c5c48d51061e0c5c377877b0bc6277c0a58b991f8200d418f8009172e3eb40088b8f172a2e5c7d684751de22e243bd8fc1056e1dbc005401182b200e4005cf6d1dba0262004c025171e2e6412382f9000e025c2b184ad082a0a2414680fd08f100160128b8f1eda009c72a8007172a024c08d8187177e0dac7098e290c923b741dc80431e86027446882f9001e2e6c0c58b8908ea37643ef887b141201843d480810c52052c02d81af006a3cbc4f689e3003a0d14002802b004a2e3c5ca8043004e024c5cd88d1171221ec002866700ae01ec76e8e55000e091c08d8187177e3cbc1a2836b1c2638a432483b905f20ba423a801d0d8e02740fa80351412062c6ec823d0cda003c0148fad00222e3c0128acb172a010c03d824705f2002c004860d00d601c41e587830e0a07dc2da401197323f040088b8f1e862e541238007023e0494270802100a900466e28229055a0042015cb8b1b8e09dc08f82291f5a13840778a110f3a00aa02ac79d016100a60128b8f000a009c003809d05f200d412382e9047a2e240c58b950086025c2a584d70ac610ec223838706a60a3408b8055058200243c18b7e800b00945c78027048e0be4174823d1712001c0c58b95008602745cb807d0a960e1c1a9800505ae015416084650f0615141674011971e004c50880271aa22e24003836b1c26003c72a8b951e86006404d8a1b024e021c014828f1a7a007c008402d9e5e2e941f4802c81633f040aa8a1b0ede0232057cb931e5a04845d2801680772e6c272803b0856243a056c02505f2001c227844904f102ae01282f904a2074417240a9882a1fba015ca1b1e9a00aa053c2a51c2602a41fc8af6808f009405c80b5016e1774638815b008e23d2013c96f004e2e540218a050b0100ae501802a810b208c04240139102004a005c00b0629013e005804f1739024e00580928037002c00d40178016005a050c00b03422e7204fc00b01e1014e00580528137002c08540998016044a004c00b00110236005859a8117002c27c40898016041a043c00b09e5020e00584f48103002c09d407b8016058a03cc00b0209008e005802280ef002c07c4075801603b2039c00b01c901c6005814480df002c06f406d801616ec5ce406980160372032c00b0191018e005806480c3002c05f405b801602ca02bc00b1935015600580aa8093002c0434043801603ca01dc00b00da2e72019c00b010100c60058072805f002c6398b9c804f079c005c00b171e2e6c5c68025004d007633686c702a500667a18068802709040a640119fa23f4c55f881f0532211a006cb89021a0afc335400b9736007472a8edd0142384c0098dc5127a073c2c483b900222e2c01282f904aa3db42b9800b003a15cc0098b8b004a0be412a8b950022010c17482e503a600ec5c98945113e00bc5cc842909ca00cc5c780fb0aae0a240458479011213b408c83ff0bd62ae2005cef10016034423a800d169a0ba433c823d121600ec5df8b931e5a1364090801910462e940188a1b057a0044068800b169a064c7b6807500aa3f0402d4033972a00742b9802505f2004c5c5825500860b940e9803b1726157c7968e551dba02847098dc5127a073c2c483b9015a0edc4858bbf0cda00bc7a18c691f823db471e8033172a00742b9802505f2004c5c582550086032c17281d300762e4c2af8f2d1caa3b740508e131b8a24f40e78589077202b44858bbf0cda00bc5cc84291e8631a47e08011113e279c4a28acb1eda03ec2ab8d511f5a022c01b8a1109da01c41a28ab9112e03140b082d914360442019ce270f0214841a2816902c2286c15e8475174a015a017c011003a15cc01282f900262e2c12a804301960ba411e82e503a600ec5c9889f13ce2e544a280ad159600bc76e801d1caa028470980131b8a24f40e78b8b004a15cc12a8043015a242c5df8b8f1aa200dc36382f905d208f4065801115960b940e9803b1726279c44f80a7172a25142c483b90cda012415a828d05b206440198ab8805f00bc04f834908a226b42db4049818e033201dc01d004a00ec5c74043803a15cc01280d5008604dc5ca4043972600ec5c74013803a00945ca80a1173615cc02481bf154e) (ReplayFast.packedGroup 6 0x283c5cd8a2b048e0004033800d1726028401f8091001608f403181a503261f0444480790012000c5cc841513ce00440188033005e2454487824306b220fc3ea8383009220c2000c00d172602845c78025000a009c5158011001602545c58b9b00020be40b28b8d1712178c12382e9019608f40098adf115e00f40518b75115200945c7802705f200140b28b8d1712178c4688566802700945c780051736009c17c80071aa205946ec8a2b0022002c04a8dc5180a384c72a8037083e00540068f2d172608c44858bbf0752003c5cc8fc10792004c322803b06c23b7400e88530e9e0d1407784431f5e005a009c025171e3db40068b93004e39540038e1305f200140b28dd9046235444858bbf075228ac008800b012a00dc16a8f2d0a4604847e08013004a2e3c002802705f228ac0b28011001602540038d511bb237146028e13001e39544294013885e1ba404f4011971e00940068f2d1726002c0138007000a2e245078e551c260be40b28dd9046235444858bbf07522e6c0178a2b048e003c46e8edd014219b403180ab078612f425c8b8b1b8a00dc0b38121002600945c7800d1726009c72a80071c260be400281651bb208c46a8890b177e0ea476e866d1e5a2e6c51580a1078600dc0b381211b8a30145c48b8d0016091c03181a5008e0ba411e84bd0bc6003c0c9809100f2158c7e08289051a214c0b5819701de0042009c9130b0e287c000807f1eda30dc0a7803d08ee34f45cc8fc1090a120c04f87bf0a5100467b6809e801b00945c78027048e001c0028b9b001a00440258e551c260be40b28dd9046235444858bbf075202740058b0f006e0b546e28c0508ea158c26b8a2b001e3b743638013097200640128b8f000a2e6c00680130972009c12380070022012c46e800b05f202742b182b30a962e24507802f00fe0b6c03a847f011e279401a82e9062e017200cc06705120a347a1885302d610f47b6815080272e3c012800d11ba002c01382f9013a04cc2a58005005e28ac123801280232e3c012800d11ba002c01382f9013a04cc2a58005005e28ac1238013171e009401382f9000a05945c68adf000e2e2404e824700162c3c5c581a502720042009c2e513620b6c4f2400d971e009401382f9000e0274123800b161e2e2c0028165171a2e242f18a2b00262b7c0068010802700945c78027000e384c72a80051aa20be40b28dd9013a091c0058b0f1b8a3014007885309ae004c2208fd1015a3ebc5cd8c17006e158c7e0802100c60ba425582890eb9004e5c78025004e002c003824708ea00146a882f902ca384c72a809d161e00dc6ec823112162efc76e86c7003e3bc4411888107520b540098b89141e2e342f18a2b122a0da445b8dc5180a158c1598b8b17360bfc15c800f172a3d0c00d801910a62e647e08197082a100c0fd890f08fe3d3415e808309c60f8c3218041021e18f40528378803f2e3c01282f9000e0274123800b161e2e2c5cd801b01522e6200dc025171e2e54005802705f200140b28b8d145624545cd8b89002204d46488138802300945c7802705f200140b28b8d1712178c5ca806d028500364578139034a03a2005c8d1004a2e3c013801b000a2e6c0038a2b005200fc0c98b95048e0be4174823d1caa384c0b28dd9046235444858bbf002200dc6e28c05001e214c1bd8e2907520b545c5800b1f5a2e5c5c68b890bc6283c76e847500ee06e45658c71055a054c0278023001a015c530870502de00647e083111252170414980e1003e0402014c025171e2e540028b9b004e091c17c801b05d208f472a80071c2605946ec82311aa2242c5df8011006e3714602800f10a60dec71483a905aa2e2c0058fad172e2e345c485e3141e000402780231f8200a476e847515960ab40a98a6102de00644948293003e028c2a38c9900a21c6c638401f971204f4034801e80530004006c025171e002c0088b8b00463f040138007000a2e2417c8165171a013c7a18b950bc62e6c123801b05d208f43868e551c2637641188d5112162efc01b8dc5180a003c429837b1c523eb45cb8a0f075200c40198edd08ea227c44d82ad003a3cbc4408019025e0a4c7a6801f05a6028c006881d0116048c170401f971e00940138e55000e384c17c800502ca37641188d5112162efc1bd82ad11023cbc1d482d51f5a2e5c5c4836b001e007c7b68d3d00a600b4093828e803700ac5c78025004e00145cb802f13ca27c418580111716002c17c8165171a2e24507809d003621943d082d30d0e1b7c0918acb09be03d200dcb8f004a002c0088b8b004e00145cd8b97003612a400080231f82001c17c81651caa384c6ec8d51006e3714602800f10a63eb4014805f004100a65c78025001600445c58027000a2e6c5cb801b095200040118fc1172a0c2c0038e131caa354417c81651bb23714602800f10a600dc7d68b89141e2e34018803305c211d4014402b81422e4a014c02b005208f4006402b804a2e3c00580111716009c0028b9b172e006c254800100463f045ca802f13ca0c2c0038e131caa354417c81651bb23714602800f10a600dc7d68b89141e2e340188033048e0b840148fd11fa6178415f810d092a055c1fd800307fe0b22014cb8f004a009c72a80071c260be400281651bb208c44858bbf06f60ea416a81531e863db40468a1b0f3a)) (q (ReplayFast.packedGroup 2 0x9c72a80071c260be400281651bb208c46a8890b177e0ea45cd8b89171a28ac123800f0bc6002c0068b931e5a0004033823d1dba11d4050866d00c60f0c3e0803f034a371401b888903260244602834500f22e647e083c910a60ab400180ad1f5e02ba001c025171e009c46882f9000a05945c68b890bc6) (ReplayFast.packedGroup 0 0x25171e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000004000000000000000000000044010000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000004000000000000000000000044010000820000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000004000000000000000000000044010000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 76, 86, 90, 182, 205, 207, 219, 234] 0x4000800a000004000000000000000000000044010000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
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

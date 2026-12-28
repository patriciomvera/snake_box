import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x110619268)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x72064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12e8ac)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11e88c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13c8c8)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xb155b2b4)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11be3026e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13866927e)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xe45c124e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114e22442)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xba1340e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xffdf825e)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120890)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb956b236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13a844)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e264)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd85a9248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13de74282)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121ef)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe0dba372)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13583a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xfcdf23e2)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11f88e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee5d53a8)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb5563234)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d452825) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1328b4)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13ae6e4da)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x117e2826c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13f8ce)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12d82a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11d80a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13b846)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x140e7a284)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdfdb836e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc3d802fe)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x12d653278)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11de34270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x106e06262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x139e6c280)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe65c5250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1368bc)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e899) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1346614c0)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf45e1258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbc5712e0)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x125643484)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12581a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13f677282)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x113e2043e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfedf625e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc758730c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13165b27a)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf05d9256)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13be704de)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1298a2)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da3ac728e3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1422741081d)) (.fork (leaf 0x1662ac51883) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x103e00260)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x13766727e)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc05792f0)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x12964b276)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10e615428)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xdf5b736c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfb5ef25c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12c651278)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb255d2b8)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x138840)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x105e04406)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xd1d9c336)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x140850)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1288a0)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x115623444)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1005f93f0)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba56d236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x124e42274)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x20238440861)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd95ab248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13e675282)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1161ef)) (.fork (leaf 0x19e2bc4780f) (leaf 0x146685508))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11361f26a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12f8ae)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc6d8623e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12b826)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13b66f4dc)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1035ff260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xce595242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x136e6627e)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x5a034)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf75e725a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbf57723a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x128649276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x10de14426)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14167b4f4)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xfc5f13e0)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb4561234)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11ee36270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10760740c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762726c)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x87)) (.fork (leaf 0x1762744d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf55e3258)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbd5732e4)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x126645274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x142854)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11518f) (leaf 0x148689510))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe3dc024e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114621440)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc8589310)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf15db256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x122e3e272)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10a60d264)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x124898)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1418d2)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe9dcc252)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac738e3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11ae2e26e)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x122894)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x137e6827e)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x6a054)) (.fork (leaf 0x1422744d81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc157b2f4)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x12a64d276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b45582b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1348b8)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2744888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x79072)) (.fork (leaf 0x13a26c4681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfadee25c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12be50278)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb1d5c2b6)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11c63126e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105e04262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1386694d0)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x128820)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c678c7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11562326a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xda1341680d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xffdf83ee)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc9d8c240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb9d6c236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13a8c4)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2bc53827) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e41a)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd8daa248)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13de744e6)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12789e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac578ab)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1358ba)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12f82e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc658523e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xeedd63aa)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb5d64234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13b66f280)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcdd94242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13666527e)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x5702e)) (.fork (leaf 0x1762744d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d8aa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x11d88a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13b8c6)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14266)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2744680d) (leaf 0x145683286))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xe05b924c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11161b434)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215429845) (leaf 0xfbdf03de)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc4581300)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12de54278)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x11a804)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11e635270)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x1de3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe65c5388)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c678cb)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x116e2626c)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xba1540e815)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x101dfc260)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x134e6227c)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf4de2258)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125e44274)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12589a)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x19623445883) (leaf 0x13f6774ec)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11318f) (leaf 0x148689288))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11462126a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfedf63ea)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc7d8830e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e8cc)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x110a1f)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf0dda256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb7d68236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12263d272)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x109e0c416)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x124818)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x141852)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe95cb252)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x11a62d26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x15a29416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x122814)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x1376674cc)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6704e)) (.fork (leaf 0x1422744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x129e4c276)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x134838)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14267d284)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b45582b) (leaf 0x2b7))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x110e1a432)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfb5ef3dc)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc357f2fc)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x12ce52278)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12a8a4)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1388c0)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1408d0)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x101147) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c668cb)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13683c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0x130830)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13466127c)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x5)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf3de0258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbbd702de)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x125643274)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xee1cc33863)) (.fork (leaf 0x1111a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd9dac248)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13ee76282)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023c4778b1)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x144858))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc758723e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12b8a6)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153876))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10960b414)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13be70280)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x129822)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728e3)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13783e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff3fc)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xced96242)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x136e664ca)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbfd782ee)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128e4a276)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10e615266)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdcdb224a)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2844e81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11f80e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb4d62234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b452825) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x132834)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13ae6e280)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11762744c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13f84e)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf5de4258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbdd742e6)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x126e46274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdbdb024a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1428d4)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc037e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba354668c5)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e2226a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xff5f73ec)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x120810)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf1ddc256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb8d6a236)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12363f272)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10a60d418)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd7da8248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13d673282)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb0d5a2b2)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11b62f26e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd0d9a244)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x137e684ce)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x6d05a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12e82c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13c848)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b4558a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x10fe18268)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab220bccdf03ba3382207c5a30b4205ba1f7c6db07dd102e28287dc880b21e40c481cc87e313ec3f043ef8db205ba093c127025e05ca1f6c555121a155a1f5c8710a46243429043e99082211c44743e78cc21a9a0d5cafb03562bf20e8c1d110f10ee61dc887c839b073443c43e58dc2167c235843887c721fc36987570e7109a643d826d11b609a2136c26d10f50ef60ee83bc80eb01d422a887683af075c43c43e1873a220a1efc23b046e05b211ec23f04790576381815d0e110f76441859107b720c440f43d982f2130428084ba87af075c46981d087ab1c2c492870887a7185c30e888e87a31df43bf816e879f0b8c1e6c3b507310f263a98759111d0eae38983aa87771d0c39e888e8773058437583ab8e2e05ca11ec23d02d90e4643b83b500e606621c6c0c5018e05c21c3c83f10620e821c0c6bd0d8205ba1bfc877034623040cf437981fa171403983b703310dd6355887a82c321f437381610dd50dce144828702d9094643f86bb04a10dbe16b887f06d71aec39a436784e209dc0b843639a023442114c22916bd0d861148b5c868f08a45ad433d84522d62193c22916ad07b60f68a6e863b07b4536431983da29aa18bc1ed14d10c560f68a6683ef07dc530430b83ee297a184c1f714b90c060fb8a5a85ff07dc52c41fd83fa290a16fc1fd14810b760fe8a3e85b707f451e42d983fa28ea16ac00b14650afe10989e48577084c4f142b584262782159c21313bd0ac610189c2841308244d942af841226c2105c20b1349086e10589a283ff265410d81ff130d0ab610d8982855321b433542a590d2195a14bc74710fd099632a888084af21fc398892b0e69095643f86d304a31d5c397423390e6157c47b855c8463135c2ae422f8ac2131c294422d82ee110c3648438845702ec437422996a600045aa422780d6019a106c7810f0605ba103c8710a5223cc2934205937626f4100c44d10e907f651b8179147107de52a8a5701fb21cc27180fd10ed07ce52288bb148d048e5388a73024621c427e887283db298c0d28a64812f11cc04b887881e7289451188b913fd002e0058a131441002e11380f30426279c10789d9041a272410489b903ee07cc0fe8201040a07b40058d0f1a1a2522005c00b12ad07b60f68964840b08144b74201840225f20fec1fd131907ce0f9899c83ef081c4d540f38426083c1018209041627ec4fe89e913d627944ea89d7139627144d989a5045207fc0fb8985130e26044ba80f312e508a64ca898f016221ba113c213041e080c5078a1113fe08944fb89e513ae270c4dd88ad137908964ff89e9116a27aa10dc21b12e205d44b9421b83ee25d2109c9db03362772107c203041a271a101c20f0426080c0ff81f7132e26644c88985130e26044ba80ef12e5084e10589a6841f08244da420d841a082c10389a8841b08244db420b933e000c4d04209935a05dc4d7420783e6080c4cd41f383fa07cc4c541fd840207f44bd4201840a08044b64205840a081c6868d0b128d081e0058954840b07b44b1420383e607fc4c441f383fa07cc4bc41fd840207f44b542018402080c6858d091289080e0058952840307b44b041ff83e607dc4bb41f383fa07cc4b441fd83fa07fc6848d07128507fe005895083fb07b44af41f783e6259c0fb81fd1a0a340c49f41fd801625320fbc1ed12b507ce0f981f71a0e34144a041f78016253a0f9c95d03db21ac4ac400b90ce252a004c00911e2002a0f1c00911de002a0eec00911da002a0e1c00911d6002a0dbc00911ca002a003c00911ae002a002c005113e001a0d2c005113a001a0cdc0051136001a001c0051132001a000c001112e000a0bcc001112a000a0bbc0011126000a0bac0011122000a0b9c86d10d2222a0b8c86b10ce22220b7c86910da221a0b6c86710d622120b5c85f001505a640b800a82cf19f400341658cf6001a0b1c679000d058633b800682bf19d4003415d8ce6001a0adc671000d051e337800682831904001413f89e6001a099c4f1000d04c62778006825f13b4003412d89d6001a095c4e9000d04a62338006824f118c003411988c2001a08bc45f000d045622d800682271164003411188ae001a087c435000504362198002821710c40034109885e001a083c42d000d04162158006820710a40034101884e001a07fc425000d03ee210800681f3107c00340f587d6000a079c3e9000503be1f3800281db001c1f2800481cf001c1f1800481cb001c1f0800481bf001c1ef8004815f001c1ee8004814b001c1ed80048147000c1ec8000813f000c1eb8000813b000c1ea80008137000c1e980008133000c1e88000810b000c1e7800081070eec00440818772002203fc375001101f616f800880f70b74004407985b6002203bc22f00090196116800480c7083c00040618416000202ec2090001016e103800080b3081400440578406002202ac10f0009014e086800480a30424002404f820e0012026c105000901260808004808f037c000404581060012020c07b000900fe032800080770174002402780b60012012c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x23f42d6439d91060e8c469839c817702ec05f4419883221ea043c19b010d15662ac887287430e8444143998732220a339c3a31105173e2e788768b97172c43b45ab8b5621d22d4c5a910e919c62d788748b9b173443b45c98b9221da31fc0070c7d156e2ad88728abb1574439464580021912337c791110119ae0ee885887971a9c43d41e383c60f2a300c60110f117f62fe88788cc71ba443e42118002084232dc6eb10f9195e357887a8cab1aa443d464f8e7221fa326c73110fd190e399887e81c305e407042e1836e0b8227ac1a509e919060bb80668c7b05d401443778e6e21fa11ac0050469070e0e1837682af055c438405f8006017a0a9c15310e105660ac887089cb03f443684e4897705e425d419d833a21da0cfc19f10ed06860d088768c771cbc43f426784ce21ea31cc795110114a629488708a47148c43846378f2e2202319c1e310b909be137887a8c5f208c441400980122192313c81d1105180e30188788c3f169c43a46118f1a2202304c8251105181641088828bff207c44140b9817221ba05bc0b710dd0e6e1cd888283a7074c43c41d583aa21e21ebc3d710f117ee0bb84388b27181443c432f8bfe21e2194c5fb10f10b76194832f11190ad60bc8593031212ec26d887684170b7415a8a2d01e628bc4378a13142e280c10589e9012e27aa15aca13056917de0fa81d888b3305c22c8c188beb21e42fe89110c0105560aa88708be321fc3a2847104ad17be120824302d9179e307844b093d178643f872f124e12522efcaa70ad22aa205ec0bd10dd08c643985610461176e3938729111d174e40087dd12521f522afc55f13250ad615a8a1a8a97152c66a45d18a96334a102c205137d14f629e89ce807700cc01d82488b8f21d422485c590ea17642d545c3995e0dc465845c186da0d7c44645b9978a09e45e345b795f6177457e45b5982e1c6460c445d90fe1d2422e87310d0e05ba0a0c87f0e6205042534077848e01dc12445b38ae206040b985a5800a05c22cfcb3903f62cda2cecb0916162bec57e8aef11aa2b9a2becbc50d662f1a2bcc5c710ed15d612788a10495146e31688728a031c54388888e88f71afc36183cd879a220a231c5010a1205ba0fdc1fb0c6621ca0fdc87903f621ba1f9c87903be10da0e7c87903be073c16ac193032205b215dc87309c2118a158c2bd0e3221f2135c26b10f509f628c851b02dd08960ba83f284271454286816e841f21d42d789090b55080e26285a683fb1b24362816e83ef1fa43b884e883e72f1413e8bc683db21fc39989310e5d002e0f9857503da07dc1048a5303fa0aec158800b0406083c1098a33146a089416a89eb144a11ec4de42d59386275c16a89e91446272c054886e85ab27944e989e313f2282c5098a1c85630ac44f982d501e6281a15dc2d501e60aec5058a1f001628d22bac12314f907ce5488a8f0aea29fc0f98a808aeb0824527830b063a0b7e0918a7a84130b7c2ba82b5143e082415d8a0c8aeb28c415a8a1314350ad61048a09140e0894105c1ff13dd08260ff82b113e907fe15a85750af20824105855f03fd15e610289c08aeb14f44e8455f90de263c02589908aaf2d140038b468aab2dfc0028b808aa721fc5c68699171d154643f8c470eb631122a7c54f110232943fa8ca68a9f21c4652835d194d152e4408cd1097a333a28eccf103c633ca15fccf9001233ea15dc2b113f20afc29e820f13a90ac615d851d040a0ac228ec53d13a5048e538812310f2147453945498a922dcc1118b708a9321ec5b8866916e515160cc88768a8721d4417853f899a169a29ec9cb00ea273229cca23144a12c425581728a672efc5e98bd5178a2f1c5dc88e1175d14ae1fd849a8a4f05cc0cd81708973220c36384b882bf100429541479102057c0a3878c8a4b1f7449687d68a4316b443a45138fd61f6a196cc89065a322a283c8730ab213bc085817289fb22043c989210f2913ce372887c89e3169443a44ef90e6118c095855889db0a1413f817089d72bec57e85eb10e9068e0d1887689d31f5c48987de873f0e7c44144e390f60d9c0b8803d04d1134e44188490eee2072267c76d0ede05ba25fc52510e112f641e8874897320b43b28824896f199c38644b5871a05c401880a685e703dc0cc40918d161a440b7404b809621ca047c08f012205b2178c2f305e205b2259c87b04d609bc453886e895f00140418081046912b643e86eb12421bb2254c3670491129e373887c894b1e3c44044958e6a21fa247c4ad095e223a240c7af0f561ea43d68173094e12a4447447399121ec4645446786ce09b2232c7d50ee22202231c55510e50a9643e81610dce099415244158eaa1d74447404b8096105443d41b595f606d457e4461896612d4447445f8d0205ba22ec87f0dbe1a04398445b90fe11ac370873088b31c9438f817288af1dec3bc816e88ab2ab456140bf817e21ba226c6ef10f910ee38688ff0e1510de0e78878886b130c25d44339972070c65d40c190de07d406044318cfe1cda217c0c110dd02ee43788af017501d603a886e885b2fa45ff442b98a206dc6294429900e1f82211ccdb0845109e47183a0884b174443b4417882e3392211c41719c510863d587a9111d065643b819510ea175c2e8441f8b1212ea20ec87f08e21cd220dc5630ace223a20cc6af11ee)) (q (ReplayFast.packedGroup 6 0x1ff443a4823979e20865d18bb88aef2a9c2bb8aa8903f32243e18c8a903b0c7c46d8322903731b463e481985be0c7240bcaa70ae22aa20c3cad115b1044608a81110cb504662268119094d06160c2818702d9021e038808686eb21ec32a892306e920565f78bf690272a9c2b58aa890071c3408a87028ffb133443847f9888605ba061c38d01851fde25d816e8feb303c61147f18df2196a283c0df014a03fc28347db96c208645b1416590f6197c38681650cad1e663cc83ab0e1110160fa84048fa7197c32b479991fe11443cc47d18a46040c29447a18f4221ea3e6cc710f97320464842b1856205c23c9c7310aa2105c35282df08460c72084c18910ee1e4c47f81088f631984324876d0c891eae2ec81728f5307d443747a395b22bba3d0c79d124621ec208880706e91e7643d8411100e19523cdc4430bf51e661d581730cbe1c323cbc43f0bf504c625281310c6d1e5643c81cd118a074a1fcc3f904491e4e43b84d50bae173a084c189021221da1f9c87d0ca620ec253419589f6145c1f98870821313540ca41058212041424e41178c3e045c290421984ca086443e47918e7e1d2c210478f86aa00d4123478d82de142c112450f87fa0892285c50f0a1605ba3c2c11d02d9056e1e5865502b6141a281c50309fe05ba177c78505de220a3c0c4ff08691dfe265817282c718e40b184a48efb132c2d4477b8c9219123bcc60d0a0a181a3b8c7ad0ed31ebc0b942e985d20b8c4408761905e17fa3afc5050fd61f823aec18f031a05b23adc2ed05d605b225ec4bd11011d56441882d0ed617fa3a7c7730eea05ba3a3c6610c891cee43f86970c751ce63a382cd10f91cde43c84f70c1a180a39acc6b18fd1cce6358c7a867b318461e833c8d57306c61646a18a92303234fcbf318191a4e5f98c068d232f2c5f0467d973e2ed22abcb9f1775154e2ab85528cf72c0458b467996022c7233bcad515d519d656a8af085ff0bfc561412382462a7a336ca85153d16ce0918a988b3f2a1454c45558aaa1a8460e45558a921a7c6044549864e1a4c5fa432786021a445f14301855e167c5e642af855e15545db42af8a920abc180832716d115262a48ba0855f16cc157867d165d16ce2d7867b163116be2a786791605153e18a867715d90c5618a867515ad0c5617f85af15890bfe16c8315155d0b6609182ff1535089e0bb801306e6089a091c2d902462a1a014c00f001a05d402183df0051149e14286b50d7209fc293454b8ad605ec2d9441f8a161da40bc84dd098a107a273c85709cd147642d866c83ff07fc355421b83fe285c10d854f14550b660ff82d90a3a2862219c4330a951a8e351854a8d4f10cc35347318d461a9a397cc87192d1ca66428c968e4f321c64a4721990a325238fcc6718ed1c6e6338c748e1f30d41b046ef982a30a2376cc1318511bae60a8c268dd3304c61346e797d23002372cbeb17fd1b6e5e08bd68db32f0c5eb46cb97862f62364c319175508a659182288d872c9411446b795f22c32359caf9161d1abe5658ae08d5b2b34571400b80162aea355ca1705b107fe35581ff13e11aae4f68a04857f33a415f431d99ce0afa185cce919d90b7e6738cec8413082455142ad84122a82005c20900162a92105c2ad1511082635582df063a0c2c105820914a11aae1568a8c8d530ab454542bf99d60afa20bccdd082d152e666854a8d4f332c2a545d199921742352ccc70ba110ce65184328d473284219455f993e157a2a8cc9d0abd14f664d853c86c3310c1b0434798820d1a215cc3f08561544625442b8856315a350cc050d3f2fc4349cbdf0d232f242cfcbb30aab15245ce431996de0c6218bcb6d062d0c265b583088aa72d9c1804549864e154c2aa8b650a922dd22aac5551705154e2a98b9084532cd411442db96660b6a159cb310565155e59682ae864f19f419385571656167c59d45578aae2d2233ecb150cf72bfc33ccae90cef2b4c33acac10b5f2aac18aca9705ff048c54142d99452086a091c54f02460c5417f8a49144e0b62091c12314e9153e50a851d93da2802102c98104090d8e4bf8204857f0d8c15f851d19ed0afe15f8cfe86c70d8c2a7851d19e9153e15f8cfc886710cc65b854f195910ce2198cc08abf157c65a854f1955157e2198cbe8a7b14f4659854f195114f62198cbc86c30d842a88c4e86c310ac62d4347868e154462643478856316219ec33d0aa2312219ec42b18a90c6618c833d0a922df219ec55517150c662a98b98862f0c5c18c854916f50c662aa8b88862f154c5cb430986120c5c2a48b78862f15545c343098aa62e52180c301061215245bb43098aaa2e12180c553172508a611483010b3e2d0a180c55716a10b6e1b082db0b3e2d0216dc557169d0ace1a382b30b3e2cfa159c55716990abe19e82af0b3e2cf2157c55716950ab615683190416293418442ad824629e210dc21b062e0c0416d8a4a8437048c53b4205856614f410282af04360ab42af44d189a221d2292c775098a164425d42d790de0b5c3af887a887b21e409083f2887305dc21e8438891f20bc440415f8a4a1f741b8887a811321c42b2815e80cf05dc044807300cd10d60bc843489031ea43d5848f09010f960bb83e4832b06240ca422f845e21c20ccc877061e0c4c0cc43cf879e220a2d6c4770b1608b21d1c8750b5e) (q (ReplayFast.packedGroup 6 0x259e0fa837e907320e43194965841a258e41889618b0a241248ac875122a187a4a2c945110122ce22188b28087027404c858100850dae43f874506d5257e049809502d9257626784e892b71c3c38d495997362e8a4abc28105062232479c2ff152510be1aa888711b10b0e16185b510f902f643780bd114e10ba456cc1f085722b4617842a8f771eec64540d181a221ba386c49f11e612822ccc5650e19165e2cc859702dd04fe09f81728587305c1618c18912f289451180d110dd21964408c6918da320c3978731082e219421186a5112e15424aac68d10b10a0e5e28283178d254e267864b0c890a065e38281178923865e288e1178d1aae355833c88bf1a1c22f490188f211dc22b47d390f61d5c3e9460390f20ca448086028b9b173448585ca92a324f40b786950c75253e2c184530f2d11d623a89eb142603ca4a6c86f03ea02f24a5c46b087e160c45949498236047c0b649479002084c3ea4945899a1fac252438187021e6a48ac91509e1250e43b8ae50b6e25065778b04920700cc45d47cd91561f32299c5331109216642c887e8f1f21fc23a878e90b3193c481863a864720c442c41b590b221f20d5c1b503562232043c38d010d019618d8065064524fe439856109aa15720ffc8750bae07fa49ec6d10daa05ba49bc6950da21932459c6d508a617ea44cc287042a08dc3a842dd910220bc44c40cb8192032c16e838c8b3b2c2c2ce8ae515dd07360ea88b3039924c60b6808f0c7924b620984f989f20fec112433386662232495c87f0d8e24a63a2864c924f1ce43a488ba924b2bec4528afc924321c40ef815691b3092c46c8248877b1c641de417d82fa05fc44642c7858e223201dc077007605c248fc739092924766118c91186232041a3891b915631c208ec871023a23b2488c0f7103924362238172921311e423b816e916302dc45880b8896721e423c84b2920f183430f44d191021344308459b8b362416426882691fb1104325816e836f06dc44744b381360214259887891f700f405d48f986ce092a47bc60f10e923c6307844b093523b6438835511d9140e3e1800302e112ce30685030bf9095e12b84b291df1634418882691db00d40aa44a9847212a203cc079111923ae07580e100a3014418f48df8cca1912457c82f104d1dce3b98680833b21dc0d088af03391e3e3a4864c8ef70b2c3c746818d021dea39dc87f0c761cec46f48e590f2163430685f491bf1a5420744b78eae12da1ecc88102de1d3c1ec48d191a221e246bc62d0a891d963b28849104d2346316873682b323240ac48cf81d6047407048c989a22202463cbaf10f62f3c5e8857d173619f22c3c883076e1b4c302418b8b0e062c43b417b954e2aa40bd818102e123160aa804d02ad230e3a48642917f0324065888c8cd321c426687eb0a45088e334822310f522f60fd862d034122ee12288df049922e639c82d70c9d219e0d28172889b21f422686628f2721e423885f486c722041b18c830e5e225c3c9485b86c61e4a351c3630d451c3e433870e867b216c433833c8a7b0d8c29e442b90ce10aa354c5c30d51154e3ed855286131f6c18445af8b8608142d78b1c862f1f6c18b46c98fb61b22156c5c30559082e2e1820a824708142e181228413170c1044549840a1f6c2e18549180d0abe2e187db040a0aba193c5c30fb60814193454f8b8608142a74301840a170c3ed830117c116ce10285c30b6522d610285c30b5e2c5a17fc5c3040a0bfa16cc5c3040a0b62079c5c3040a03ca18ac5c3040a0c5457846af80161aba356c00b0d591a862e187db040a1a82398c3630e6110ce1b184328d4f0d8c353455f86c6157a2a8c3630aa11c7e42d871e8e37216c38d434790ce0d1a1b0c867186e0d82456c85b18c522ae42d8c6488db11a4236816e826f03dc0704135826a04dc0b648a98b3a2b3c56c489f8fc61f9c447408990e202242008565113d22962f485e502e5083e2ec820e9143221c170888c8d9f198c48f865a8d9b1b34367816e913f241c25f489d978a149c5e348598e8a216244dc2770062093244cc7650ee218e244bcc91192611cc63c8c7c912b32243e18c8a912721e40fa808d03a522463a2846f0c99222e3b58608911321e40ef812103ad221e13982751119221643d85b917a521b62dc8bce8b93105c352842310c915e62e489150af1161e2c3887490d71fa43ef48698c961292005c5c315260ab4005485b98ba0bbc62f45c3948a22042688a4686c7170c43d8cb110b50816434820508120d8a434c87106c600e4102486798760b3461c486599de0afa431c12110c30d941a8485f8bbe2a023e1c7c30f8205ca425c84b0eee209a15ac16f098a084c43a816f099e0ad226fc88109960f6632484a4808705bc22b84df07b100ae021802a90bb1dac413422184221d44110887b100e0f2a015c02b0c79099643e826510b3112c253444d91f611323bec85911f21df242dc80710e51df643a85d70ef9216643a85d70996148242bc6670f4d20fe43887f3099a0faa097c61f025e16aa3a8c21f04210b36166875110f920f6017863c87db0fb4439423390e6158426a823284f709ec0b8470d8ac205ca08ac70302ca1c3408a8172906b177c54a859e904b21d42ec844903fd086e43a86170baa0e8a0ffc8750b5224142d540f383fe03cc10d47fd83be) (ReplayFast.packedGroup 6 0x2b2435649cd95ea16723d2c0fd101a1e9440e48f5893e23d425149cb8bba06cc43b45ab8a2e21ca093c61f024e16aa4e4c87d0d761d1432d49c7957a062c55f48a990ee2b9c57988a886eb026443d841306e9263e63e8c1f131d271613b8062938700cc13b88d8938300cc254468f92363202344c6890d1e05ba4dfc039048d18de44087ad0c6d1e1609287848de31d1437849bd8cfa102633d85528073102401c8870937721e40fa895f0f2924b6237868f125926e64d885df10e205ec44b88f2936f2bec0d78afc936b06cc5678afd15b225020ecc1f50242077c04683c703b122260fa808d111125e60d688868e0b1c1c49987048bdb11c42f6464582de24f4322437592f20dd24d9c9b10152284c51182d891fb23f44d8c9e913d6025c437458f95b62bbc32c418b8316163c43c49af92fa2ef2279c87d0e9a112c27949ad8b12162c0b748fd942603ca2f6c613065d113643e844d11fa12b2013c6230bda1ada012c025004e092a4d5c4130a1f11bc28749a990f2183c2fa49a7919224524d2c8790b1a17d2276cbc509da2f1a4d1c2b3160a2c6a4cbcbc50dbe2f1a4c7c42b18d9241648286268adb15b431f41559192055216dc74505b525fe27087a686470c8c43e42db88961bc2159c99f056508a64cf86b315ea08a458486c9163e1b6c16d842d12fa1ba45de895b17a61c845f3899710b5154e4cf855292db267c16d46c3933e1b0a4b4c99f04510abe4cf82ae8603267c180490d90fa20c4253490592321822477c18b05aa0f6c43a48d1859621f2453c68d10fd078e1d481e2914b1b4c48247cd901a1b4c41346e597462efc29986cb17ce1b945fd86e9181e256c611872112f61f3442d4533977e14ca1edc8830d8e0f6a425c76f12d9061e584859d0b6e061a3d0c335066e05c23bac873082225a2395c8a510e9056e439868f02b515ee553857b15511ae65e286b9178d19665838acf0ced14766348c6c88630cdc218413f8fa204fc29445038d1e104c1e5427b8afe23420f9cbc5178e07cc13d44f5882215942ac43e587ca21f2227c5630ace0f2221cc00502e510d62cc84cd040d10c619a8502809321dc0fa819f009215121f2c90d07710e5e43e8713131d0e2e022819e85531dd421a42a590fe1d5c218426f80e202f2135c38700c2209a009c01310dd0146078805082bb113c21c406390f609bc453826a8027018c1c9828710fa0e2c1cb8875070e004c43b887f0dae00040ae806307260a1c43e838b072e21d41c3887f0dae16343a28471083a112c326865b0d2e1be437b8797041a23ba0aec87903ea21d443e887f0e8a112c32d815d12ee11ac237879502de25fc438415d90fe24ac1b586970df21bdc0308797134901862c8859502dd004e43f86d7050e21f40308001134621d4009892b10ea21fc43e889902ba21fc1f2887c82bb11bc106410f898e175c2b084f4802721342c2885d109621f444c868d0d2e1a1410684531166043c396872b0026057415282a90a3a1962283c5070f412696106882693470a1c43e883110e91ea63d4879487c721fc34683e286730dc419c87dc84a321fc346825093430d7444087eb10e1267e5948623164d08261048a9315391fde43a882f0c3d1d3e3a787f6933b11ac11646038a22180a1fcc68707f100ae092802a8b1f163c43a499b8ed6103c4134999888217ea009c703125e1c12007c013001e1d6c1da80f7063d243e3ef890f0fa925fe43a88310c3616444bf499797f632446078c81184625ec48d4929950219b45598a930b3d0a5e43e82970cb507f643f81fd125110162028878932b10ac2da8c1e932721c42b084c90a51012e025886e932300e4112498f8ca211324c6c09112591b36366895291ab0fec25146b790f210dc45b81d48cd720cc33546b38d6e1acc57d8afd15e62b9c46a8ae49157220441784a48e3f1a5c3eb411790ea20bc08b471b8312224a387c70f0e3d0d861b0871e86130d8438d42b385660c22156c2ad156908261048ab68e3f22ac38f4319915631ca18bc3170fb60c645d6498b862e2ea24bec317174d0d1e619834690ab025c437480d90aa0edc43b437186e221ec406887292ef025c43746238c4621d24b9c09710dd25464a8887e92d7133c4bb4963802a25ca4a9c09f12a524de04d80850d2e251a1c0c09d0701021e01080868213062c08448cf813e25aa44cc6bf12c5161e1da8586912324dc43f488b81c6233a3fec88b110507960ef81e50ffa14a2015c08b0055219e448887e8f63077c0f287fd0a451df63be88748d071a0c3d841958a220652113c00d044d0906120897c8087028c021477385d6226236fc6b509da1ae443346cf8dbe1dca199cc8919160cb419941cd839a21e227fc6cf10f912ee2c484c109fe12ea336c6a90cd90f96220845307c922ce2c188b292cf259c43b44818842120430c849e8af307ec0fa857910ed26262ca8591130f1a5c34a816e817f212430440b990de02fc45b80b8856b0ad443a407f80fe2232172c2e505ce05b24c2c58d0bfd260e04986409303220c178839a92ff130430f497d85ca1d424bdcc31068d25e6048887a87bb220c3c183dc92ef05bc10984db0b0225b24bac09706d525ce3ad875092e31dac416860882b7104c0ad49658d7e25924b7c87107f619a24b6c4c5097525ae04d86bd0cca254a4b4c5650ab5)))) (q (q (ReplayFast.packedGroup 6 0x2a5e6018c0a923b1d3448e45af8b5e0aca54ac46b08de05ba4aac87f0eae255226ec4dd0a49264652e899084bb21e42d5821307ae114c2bc40b784ba098405b47cb8e421f2a548c4550ce92a3e3ab8502839f25240e742db90760b6a543c87f092a2a1c42c4a8d90f207d40c487949517267c4b54a898eae1a3442c4a8788d6261a542cacf1169120624087e70c4220e2541c9a106721d8c4404a7d8d2a233a53dc92913c929e62ab8a3e94ef2f444f449f990fe11c44f086970d2a27e443945f7929217da53ac477130d29ce2bf887f0c1e11c443989f58a2227d2515c86d160918664118a2a8adb1864315856c94e300cc12249b588aa00144da817a94df289406b8a2294db1a5c34a896a94d700d4168835b04a529a610985249473232431c409d813a28e2533c87f10ea112c3a28915090a19324efc09513bd299607088811076192c4a9879f09a1298e51180d901b529864cc816e90db16dc573427d8b5a227c13e477f95f62bf40d7886c89fb1dfc27e49d195ce2c1432c89d1124919ee2a9867b03672bec57e8925036606bc2d24a5f8d1a24e235ac319190109fe35a827f0aa628a4519867a949721fc3a287d50c9a219c235845693bb11ac23789dc8aab27fc5408a4b08aa00142aa4a5d973621ec5d885b9141123ce5e28bc70d7223ca4e8c81708a923864e8849a8c7f15bc31f48c793d223844634a5b977228fa52cc87f0e821a143264a5783de075a52acc2317ee25ec6058361115a0d8a529cb1f12d9294664487a1191518062bf860f0c0109f613e84cf0fb9293e55889e484a7094c12349398fb224e43ea4a4d899e084c3ee4a4b93fe2a0422a833d102614e2524c9a112ba2202523c1f503ad29160fa83d6948725ec60f891b08562192520c54b155128fe5e789e8947b220c41885950bfd28ee01a892084a7094c122402f847600ba28ec97d0566147234cc69910fd0b1e44382c6947321fc23581fc858f0b1c4514a3792f6283248ecbfb0e42303c48e4a3588aa2b6a519c4550ced174629e84238ba2108a4dec9bd0d2128c633b8408945f10ac5d18c1f1772302c516cbcf145727a45fb4103820627a2514caa7155205ec0cd84a0942b2c6c50a49db95b6276a48ec91d10b5180e31686029437246c6628a1a93b72b944a18aef13b5289e416882694432c6c159423582e20d9c11a4a1f88aa2b6c5774a1d806609dc1254a1b990232442a885c8943326843ee43db910601841ed40db81b6223250bc76310d528561598a11904627a2451c24f11460932507c999130d2836390891b0f971f2c42d47c399121f0c64547d38fa621ea27ac4f510e51f4e35a87d2898f26b41d1402d898e0e8a014c02d0051282e504869287f310341fc4a098cfa1a42503c08d10dd22c6458886e8a7f21d441d853e93972bec4e58afc940b18c4004492b90fe261c49549eb8e4210b44f54a0390e213ec3f589929403223c4fec62906012636042898c93f721e44fcc9ad135127de421888e93eb18b430349f390f214142fe49f18ec61d7a4f7c4cd122912fe4388565080212fa4f6c18b031217f24f5c6e912b5277643a896b10e51a9654986a510e52746080849e939f112c101c83b0405208e5d8887b173616e441144db8a1a136c42546a58b661a92223c3ab088e12b24e3c41312d526e620982248e8f192c3a343f388960fca436c9cb02e11a9622a885f0679040e5d8887b174a2ee443640e9975e2e942998bb90e9a231c5fd810281c703a407146379102194431b4609872e0f922b5c64b094d12862b5857102e5041e1db83b50c11040e60789e918462fdc35240fb95f62c1207cc0fb094203e4081855881f703ec0838558812302443ed49ab833605ca47ac8f513ba127a0f5c87903b607ac0ea47b58d0a14544d547b38f661ed444749b188de0ff424d499f88d6253a4c8cbf9181506d632581b491e71ad40b9481990fe1aec3ab83768c7b21fc1b2887b0d1a1aec3ab8858805f00bc31e825b04951f6e20989908dcb104c15a46a5981625ec60f891b085632046368c9118fa1a9c64684170abe206403fc6a5084501ee123824b00f601fa2e1c369110d15564e389b88a3b273c4e886e486c7274418c851d06c50cf64e389b111e508164e789b1138e267c19e87db040a170c2aa8c2c8453273c4e8822890cb2744432485b93a2216a348c9cf0d2116be4d889c70b5d1b9e4e786e6885b273c21641239362048a2a4c9cf1362271c4cf8548864f26c44e3899f064d153e4d889c70a9d16ce4d885b2916b26c44e388b485ff26c44e382fe85b326c416c40f3936203ca22ac9c708a90c564e389b106291abe4e386ae8017271c0058acb15c51a864e789c71362267c350441793a2105a211c9d1084527a64e78be493cf271c56449e5938e2b1a3a6c9cf17cd0fce3a683f2824f058409349e3831606242fa47ab8bae1eaa4f0c87f0e8a11c432649df805e00a24eec2cd048d0c062388606855f271c4e789b1055e1a444e983008b93274435385c88f871e840cd87c2932b2744634869f184a25ec48d899510c9001e003888c89a32324337893909a1276e5838ad10ced276644186c70ea9275e26288aa93ab1a3432146798cf20aca4c2c883105e261246ec8dd048903ae07580e381c603824e9cbaf11c22ec24e8ccd7101a33624e7cbdb10fe1b5c5ee46ad938e) (ReplayFast.packedGroup 6 0x25ec3878c6902da1dcc6018bed181e07ae5fb8a42832f252c41d8a6d10ce2a2c325819707a9030e43b8177072201cc26780f105ce15d4138825904b6030a0dcc87510f225dc1288a8104162a4c54e84750b3e140c017801310e6236c64c81b912ee22cc43987450c9a29b444041b98372023443741b9976216e45cd8b131502082c104800b15be1acc20b86db1152294c4be8bbd17a6180443b83b515ce21e40dd8977038a16d43a2836b0c9a21bc50982d70d3215542c78a2117462ee451f85f70dd606e447580f70a8a02c40388466837330ac4af81af8ee61d446018bed0726303c5fb8cc51846302c4bd8c1f0e1e10ac18c8864805f21fc43c8871035e00bc43a41af90f20c0c438886f035b21dc0fa811f07221d6a04bc95f10dd00be44082eb05da0bbc43983710116025c017888110e6022c41d886f023e1d6c0bb898704260f543258196805f11941738987005e05dc3ad419790b2112c37a86f0812f257c437401390fe21d4438830505f606bc43c81b90312004c01a81df03d62a0c187831310e60d7c46d836d10de02340fa83f307ae046c0d68a8306e208ac42981f5006a023453581af0d32025c125817708a622cc12c825b12921cb405d88b104221c2445f819704b908ae49c8880835b0e441ef824b14d60c3c189835f06da06840cc804106ce06b40d382c6837321d443b801310e200d40f58a8304a606bc1b882b3057621cc43c8a83060a0bec187835f11b60db41b88a4b037221bc046887709c2214c01a8a6b035e1a6404b824b02ee114c459858304b2096c4a4872d0b9608ac10887090bba097445f42bb857621e4439886f011a21dc2708853006a29ac18282fb035e0c3c1af88db06da1a6404b824b02ee114c459858304b2096c4a485790e5a172c11582110f2a1c242ee88bf070a0ef215dc93911010ace43c886f011a21cc270885310e2077c0ab83d703f615e415d855d00ea1144229804b0a96025c06288b9017109761be83bc83d721d40f58871056621e40ef88730a2e06bc469825d0d9221ba12ec87903be06bc43b885309c221bc046825d0cca1a541ea88808d93023452346c38136028c366409d810a027218bc6c3062d1ab64b483168d0f1b0c364441792d21b22185c41706150b7e20b82de8c031d3437345f78e9a2ff22c0c74d17f50ab615689e6841308244f3450f964225b2281cab313c9136e04685f682b7056c43d44d18c0221e225cc6bd0e8d123e04c898c83b306240ec4375810a0dd2240c50310f50fce38d887887ab026c4a94381810a0e02008c01112c5021e00f80868117160426d4029811600a219cc3f310f9009e0c58026864f134444043118d0e143a173c9a1067109ee13d887885330b9c44540978d2a1a5c555401390ea0dc41598a4b0d2e1a54437895510e206bc009887310f2025c4cf8aa2812f21dc0c48a8d012e0a62159c1af002607ae43885ab10e606bc3a2895510de07ac43a85150a1a267c0b78987119e22020f5c36d10f20c3c1898877031207d454681eb03aa06740cc80970162078402080b30c9a1a64134897906cd06be441884909722202009c87506e221e42408a4b0d2e1a54247846b02de05e4396887110de047c5418699143a2a940fa8a810416082435689e713fe23f449489e515be1acc589896917361b242dc8a8917621b6c4398a930b3e284c2aa8adb139a2c7c4b6897d177a2f4c3a686e71856234c187831106260bec2da8c9915562b9c1c8819d0332163c601816d008201d458d86e90ee6258c1ea82b317da004c389871910462fec662823513d2303c0d28023035e2fdc6118c690a7228a45678afd06120c9c4ca448f890221e45528a8911a621d414cc87110f221bc08f8a8306e2292c34c8a1d0d2e1a540fa8a810416082435689e711fa24a44f28adf0d662c4c4b48b9b0d9216e45d886db10e62a4c2cf8a130aaa2b6c4e68b1f12da25f45de8bd30e9a1b9c615830f06220c4c17d83050b6a253c5738391033a06642c78c0300822c6c37482b3104627a45fe8c0f184625ec1b0848f0ee605b44a480eb06ce0a6411a448f97da2fdc6058c1f08560c643e28cc510921ddc030848f104d1f1664c886485330a64451411f823e277a240c87910de2a940fa8a810416082435689e711fa24a44f28adf0d662c4c4b48b9b0d9216e45448bb10db621cc549859f1426155456d89cd163e25b44be8bbd17a61d343738c2b11a61d1418983050b6a21c42d5850d0a2a2a144ef8a8715ce0e440cc858f18062c6c37482b3104627a45fe8c0f184625ec1b0848108d61cb40b78875000229940b6448180ea21e43a2850d150e1d643a9886f0b56277c28a8c2b11a6193444887c50f9e261c4cc844110ea22040308cc50b6a326441d8481147205b43b98bed17ee302c60f842b0632219251cca39026d2a96439837110ee2a1452586950d2e2a942358aab10e900be08f802e955725ac4404aa586e2292c34b869510ea253e4a78aa392d62202542c7450a1a14545438a8508d61cb40b788cf11012a163a2864d130e253c43a4553950a154a28ecb1f163625b428e48fb90de031c47d45f783be17da3d9c7b31915080e10188748f37114c3cd48b5916a154a521cc231816290a550cbbd17a52a7e34687d48c0f18b42bf86069537151402081a0940b213c5024a99960a19e2515ca2b0b1d)) (q (ReplayFast.packedGroup 6 0x10b42998bb90a0d172e4b888828a3b1a1c28e41a7834e221a2e0c477116516763dd8c888b2718344d685fc8af32b644a08a208a7b19b452788350a05141e51f81ea87a30f4446f426f90de03141374303959e2b64181887489e7183c23885fc89d72c1428744b985de1f52219c8fd086512be49784f288cf2f4c3004465881216dc43a44618afa2e6a219c66d149d109651d88708847188c0ef844b1361107643c819301261e52207ca6d127107ae6348581181e1bb44ad81ea87cb006c52843cf95b2250a1dec87b176216e452d439b8c5a14441be40098eb2214431a800886171f7c3ec85150419096e572825b10ed0afe18582be821721ec439879d0822042a1c2c5010e12248c383437d8c1e0c0213fc8790c1e11c413f436d811a21ba1b1c2c30d550d760c5858d073104be0978874868b298c512431d8cf221b42d74313983e0d1a0c7c98b1779003e31e800e80cf063c033412f8896183c09741e983d2078a187c8ff08490c1651284611445042e085855a860719d451542fb831e0f3a17cc8c502e10b9e32588de85bf0b7c18e42c790f21634307879284ff21e42bf862d0b2506e65cd8a3f14ee2f145e3827f0cf903ee0dc80fa8577250c51042b391ce0e6a142c11f0ee60b5213ec8750b12183c4e7426b8eda12e2130c50710e50976079859e84072f4c2c041ad98061a4a0aac0730c8100be5de8bd30c021ba4130400f90e200bc007815504ba21d4225860f040621cc28883711272183c43f89f914e611c44c3886f10ee09f44f6817705d6136a0aac02f06e2003c4398875107621c443c81df006a21fc43783f310ee022c4a5898710ce24e45338a490b560552017c02f06e209aa017c1ad04ba00ba135c87f14b21a14235846f099e21aa12ec82d06e221fc4f0874508e21a5c34a841d1336103c3ac875310821c0443989990a22293444f860b13f900be0d6876b105a21d443c889910ee06241da844b001e21c443f89550e8a21bc43d8a8d005e21544ba864d11221a5c030826b0dee1c044e4822d0ee624ac0bc8096840721d42c48202837f28fc53b86b90cfa249420441ad9806255443d887310de21fc1b8800f10e209740df82b3060606b44fc8874837f255443d886f10fe21c443c811f050a16d44aa887b0b722ec45cd8a810416082400588fd0cda2a4c2cf850315be1acc4398a130aaa2b6c57a859d0d0e1b6c5898a5312fa2ef45e986010dd221fc43c874504ba193434b88911856331464c800f10ea2a2c43b8ae7076a06241e6858f074228844718ba317da09820d6c2eb05de144408f88ef035a06fc43a42b390ea09f6439851110fe1d1424a87530eb2193434b889106e229cc307844b135a21dc4f18301076a0f3431483a111c612b438a86f904f90a1617782eb11de00ba130cbb90b0228fc6078a5484bb255443d85b917622e6c540820b0412002c47e866d1526167c2818adf0d6621cc509855515b62bd42ce86870db621bc615887f198a16d464c800f10e211c44bb8b13151a294c43b8ae513b625f45108bbd174622145dc8601147e1ba42fb8c0f184625ec38783630856307c6058bf914ba096e43a8acf0b6e28c2007c345001d09666378c7d19261544219830b057e108c29e8c8f04a731a439940db81b62282125c03d00bd01e66088c22801f01e4007887f08e22962115c57f0c05084614287c2837f24e40458a6d0d2a24244594079801e01e40e589f910e906e6573887713a226d432c41af88e21a5c34a89fa832f039405283e480f3003c438887f0be22784238887b0d2e1a54437836b10e6065c43b88750c1e26b44fc89e3039206fc1e0811f1102112c43b86950d2e1a643a2883b00f2080c30f875b130e23244ce81370df205b43b9865a832f29cc43a400f90fe003c544887a8187291443b40b794822a9a03ec98f1919003e007837110e601f4440408395f62bf427585e3079101f643f868510d624e43b6809d0425003e007887480f725241eb4013991210c4645400f8b7221e443f88d3037200bc5cd8a8104162a4c54e887311b630ac58985b506e23264104800b10e2003c4378a1303be047c079859f0a062b7c359841700f6004c43f407b90ee2b9c45481f514a60f5c4be851702361b6403d8881107624e434b868d01862ec40b68bbd180608443b9844b17a60e4c5f68397139218042c08cc50e2e1ba41158a3f17722e8c510858f004a115203dc0b710dd0166426885c80af112c2534025954e1284554401390e6065c440400f97362c4c540820b0412002c5498a9d142603cc2cf850315be1acc20b887910e221bc08f81b918560f04017801310e60d7c46d836d0b6a16e42aa874515122b6c5d88af50b3a1b6c529897d177a2f4c300800f032e2202007c87715ce0ed40fa858f14422e8c5dc8a3f0bee1bac012800f02f2046c07b8a87026e0f5c0d082d700ae05240a5808104a601ec446826100fa02ea012c87710de02dc43b886f10e6236c1b88c99035e05dc1c8807305f203c41bf80bd008a01641b388a300fa170404184af046a138c01288b913421a5434b8a4d110102de05b807307bd06be0d7816c80f321dc437887306be236c1b68371072201cc12582f901e20dfc05e8033008a01641b38171046a228c2578078849721dc4378177072201cc52680f106fe02f41ae804511f108ae6018c0f1846) (q (ReplayFast.packedGroup 6 0x6843958520812f220c1e683b5007e1b5c21383df10fa1d144f0809710de22441b78697043e21cc288825706ce01c42cb854484af21cc4b9825704d20dc402580b111ae13ba2cbc59713e9168643f88810ed621ec2fc85a10b46261c43787d50126257c1b883df043e018a290c8750b1a1482097c87f02f221d4097876b0da620bc2c6859b076e14842f281a0825f21d443f8883079a0ed436b8427074221f425e89e111de04ba1abc87b123222040e581c706ca08e41a8835706aa21cc416c82d10e123d660b82b9183109c643f868511e90936138824c9283268441a8246926b22ac5fb892f903e1f7a415c7e70c2a1d2c415863292531fec3f187dc83e721ec5d881f31541246643a89190b1a220c17682eb12be21ba321c64312661932491c4cd0a592466440806f05da0bac4af886e922f24f44aa406f80de220a488c71d183124064db85a5124923fe248867091f3144440087d491eb21fc3a489730f1e24cc321478f90fe1a143c7467990fe1b5c4aa44a3894623d2093c83b024d0c5619e8acf0cee23f429e830310ea19e418a89cb124a00140bd48ef8b16261a45fc41b0ab9216e288887286631a5c112432b85c6216a065c0cb06560cc445f454b95522a9c57d8afd139617a42a548eb86aa08e44e148e78e5e096246fc9d3147d20fe204883d9396237a2e4cc810e4e1722126c217049908fe010802310f608e41b3821d06ca018a092c125047e20f2203c871080e20fa46fc5b7124a21dc00189b702e1236e10488fd0d51233e43984fb14f523362bb89ab02f50f6e34a869707b5230e27d8872879f062443a8acf079d0f9e1f3887a916b05bc33086449167062c2c683cc8ebf133c3af48b18f56090a037c76b00dd22be439880709e922ae22c80030561118e4388881099a1fac41184630be107460fd862d03a110ee1d5865f0d7610ea44cc47110fd03a65d78bbd0d9627ac074485b86aa216a430c80d109a109a42dc23910c101be41785cc80d301a403786409047220426687eb02c510a6346842883cb1fac0f2413f9046133409f85aa8fb33044377895b0e421f6442d488b8ffe1f52432c3cb0d62089413c88648e9b1d3444040bf909202fc48c8626835b10ac0d68c208d171a2c13542b391060acc1cf481d8d7e1dac513472d89f61cb2093c87d08e21d14307844b024e179a1dbc3b5076d128e01c84a2901f0dc41b2890e8ff32a3c43d45af852e08641234437847226fa1c1c6230c1e10da156c2ad154e08241058a8114fe2334554437b87060dea048c08501210ede1db8882863b0c7443a43158b5e0bfe17f831480ab21dc078819d00aa20722eec5dd10f1108e3a0842287a3027c1e840598da601622d5c7f9110113ce09085aa859f13cc43c41e9859e07a23cdc6c10f350bee17d8882873715fc1cd480990122812115c22b10f1065e07381968c5f0dc440745cf85da063409b44279106109c1cc45cd910618bc49a85fe8653173443b430f865221e2033c28900cd090e43b830f0b9d00ae121802a85630ac460b47238e4621ca29ec53d14f502fe05f8882910b007400c817a803f008c00f817a8a2713ec28947978dc21e5a093c8e1024d0d1e1a38c1f184216d45f78692905b184c416459390f214142c947f790ea1334030861b0fed21b60d284588b0f0dc43ee43b7876e161c49d86268c4b1894319486b8c46184c0e94321864a230419042b198320b0c1584865807209222e2c5c510e919a6438861b0cd1171622285c484830854120486386aa2362428c7ff12022a7a194c32f122e0ca241ac7eb006a21c2212c87106aa1092416c87109ee264a1bdc875097a0dec27885e9033d208e43a858d10ea1334306811680cf01ac03347f9899a20bc31c47f390fe1b544aa47df98221bbc4ad87210e620afc03f85510fb33244640891b12f6163e54b8c248a0f002c5738adf0b1e1acc454850f14421a1c4be8ba30db6141a3e7c2d70da621623e2c7e909d11c8e52785df14f5185e60c8c170c2e187438ec71d0e46223a3ddc3b512211cb63b1872c840b152435582050f6716d45f7443b8eae10ea1f3c75707cd1e76610842a8f27163445747478e8e21d23b3c17106ce0874031475186aa006400d89c08e9b1334455463582fa017a2f7c5ef0c691d1e1e3887f058e21ca191c87d0d8e0c8a0d8c82f0e8d021e04381a9036222323a3c6d30ec9140631486310a011b2636488828937188c0ef849a8b5716ac439872d90021f72047c879011e1e540c9807a830f2b644548af5030d1c6e43f8685118501ee43c81df00f51c6607e84e10a891c5e43a861b13dd127e2258745093d1c5643d87570d1a199c1e5431591fa1aa454e8a4f15b60c5451588748b9332442a885c88e27101c3f9852c8e1f162c2fd470d8fd61f5a262c4c50ff10c762a7831c8e132b9c45a47078f6632220bdc17b10e2177c439470590f207d40c287948de30d5443146e798f231bc63e8c930d4e0b7c03f855f04a7094c64746cd8f0a0d541a846c9876a0f8229fc6c910ea14fc2c4858b0d9914fe44088750c1a112c29f46cd90fe261c4f046c98d7621fa35cc42d0dd11966220870c83db0b5c0f64635805605b230fc1a511f1180e30684cd0a510b9e3b382e68227044c38245fd8e8a18222f8c13f0c71178e4c389f08bbb184c23685fc894b1fac3b584a48a0f) (ReplayFast.packedGroup 6 0x190c3a28bef085a07ac3548723153a2a4a0f5c1eb0d4a288c44b8a6f01560d9c1db41eb97362b3c63c8cc5030e0c0c5298a2112fa2e8c5088533180607aa0bfc87b0b722ec43548c2b10fe215443b83b501ee1eec0d0854500ca300c0408041015202c4271836702e2288c34c80330246190c02f87230e8a1d2c0bf8bef000e141a1dbc171043a09b20a7c88310f221fc2448a8910f61dcc23a83c71932234c0dd81c5159e21d442a88db198a2c4c31d86990d2a1a5c1db8179029e05ba1dbc87912be21ba0f9c88311b62b3c5898879091221fc544887b0ee611d41e38c9911a606ec0e28875198a12340f98699029e257c43741f3910621d443c887f091a252c43b83b515ce05dc46d800b159e2b743598b1309121e3c5cd841715122ec443d85b90db61dcc440847518560f1c64c88d30376071463c8cc51272027446784fb17de21bc56c8187150210b4046809512be2bbc52989ff0eb603ac07b897d0a8a2ef460189b317a607ac07d8a14829f21fc4a58877076a2b9c0058add0d661e3c5cd8417176221ec2dc86db1856215463c82ed01d603dc2e781a10a8a01041b38555123e228c10b817b02e20f340a78a8114f62b640c38aef14a625f40f9859f152507ce1b5845501f6288450881f30bee2fbc3008c03076d155616b8269016221ba246c88311b6002c5678add0d662c4c43c84890f1e2e6c20b887f15122ec443d85b90db61dcc440847518560f1c64c88d3038a215463c8cc5091a028c04d86950eda07f449c890f17de233c540842d10de284c0c3808d012a024c4af8a530eb603ac4be8bbd17a615cc5088a21060615542cf8a928ae7300c0f5448d90f221fc1098939130e05e44af886e8913220443c888310fe0f1c36886d50426165c4418879098e21bc04a80930eb602344ff887f0da21b5410986bb17de24cc46d800b159e2b743598b131736105c36b8c69110211d43548c2b078e326446981bb038a21d442a8c79198a21ec5d887730b72257c36d817901d610b449e84ef130e284c2448b9b159e33141fd848b150229ec512833d030e0c0c5298a2112fa2e8c5088533180607aa244c225081a2a4c54e8723030e294c4be8bbd17a6160424684450912225451287df0d4a2fdc1818a14891b2b3c56c89ff10ea31e42cd848d0b422844510830312861a942b980a9144516866628c0303d5166e4ff8cc5144a1a941818a211422300c0f54597900e297a2b9c883076a1b2407b85cf097a269c2a245078d4a141a2b7caf3161114865de8bd30c022ee451f85f7181e1bbc4ad8c79005e2fdc455858f103e28da28dc4cf0e1913be43f8643092a1b544c344c790fe21543c789330e3511ee3428642889b1a143e244419296022c4a8440b8da2084a0f5cc69110216045fb81eb125e22aa1f4c81f11550f3631d85e10d32270a05fc7e9017d043e26a810e876f2e6c63488811762284449a8506874721e4046886e837f2e8c5728875159e096c33b85570206237c0df43579106062402e42a591060f3c02e894284db21ec136826706e2049a138caa7155215bc2b9888e848715ec46641c7932e28fa0e0c80112fd06f63428a16833b1fac205413f90fe1b1c3a28494825f1cfc24a41278d3208e449c40f9910221d441788710fd6208c306813e817f20d44d0812e809f02fc441400f90fe21cc288824310ee003c48c8881039607044b9804f0ed61dbc441805d079a0ed443e86d707421d141b589e1097a21bc34b87c9130e1824226808d088203e437c85f30bf5025e4d083550fb9001e60b8c190572001c38e404f848621dc48c888103960704027886f012e24cc093805d10fa21d413e88ef13c1049e2c68874812f090c43b8919039607044b9897510fa0174369873a809f21bc4398511048621dc48c88810396071c0e081bd12e6025c0938179026e03dc47b83010c5218c4152887b0a2221dc369882b076e06742a2804f00e202c4059836704d21a6411c88590fae24a43a98271113d0a96441805d079a0ed443e86d70a8a278403a8a0e824f21ec0498095110205b4152887b012a024c0b6888106ae22044998095012605b443d808d13b21dcc093887486af21f43b9806f10e90a964ba887d0ee601bc43a427187d220a442e425790fe1d24152424390e621fc1cd887481ff03fc32b41339002178a007c00f0266146c43b4133801e21dc099857f10e904ce00788770266090c26a8872826703b405787ab10e904be46e8940801f003c48c81cb038225cc04bc87f0d1a255412a86d70799003e4408097001e183c43a409790e21fac416887280bb220c1da8426801f003c44084cb10e9003e43d809701ee04bc11b8973037a07040e58881123221ec1ab8271012e230443980f7025e003c0d2836710fe000402e887f01da02bc23d89e110de1a5c038859706fe1cac263887480bb21f421387730ed61b4c4c28874801f144407e887f001e0c04314886f00ba21ec10f806306e21d141b782690096156c09983a280bb21f42138773042a1dac369882b0b9a228c49488290792247a007c87b043e0d5c439851110fe246444081cb038217cc2d08883079a109c36b805d10fa21bc0318371001e15842ae412f92be21ba04bc87f10f6069448c8881039607040de8973025e025c4408257105e21d212bc87f0da622043b580ed015e07040de81070b36))))) (q (q (q (ReplayFast.packedGroup 6 0x8644018657112a03a400b8ba281d310b45de8bd30b02303c377895b18f21c845dc8521147e32645fb8c0b0b1e25ec48d8c8119221a9c16f807f0abe323463e8c6d0856307c16182b10dbe240a017c6d710f61d5c24a887906ae21dc43a894b142630ac34681c517de2ebc46d800b159e2b743598b1304ae2e6c20b86db085a2b9457985b71612294c4be8bbd17a616046018c0f0dde256c4038c79198a19541f3896b0426123c0488331150229ec2458ad9144a0a9419e8a2104b606fc5d1867d17ee14843488c0b0b1e3264349897b1842246c2158c810e5e1b9c3558c1718320b0c14587250dbe249a00bc39d14410056634888110f211d40a7888311b6002c5678add0d6621d442a8cc5162603a400a8001002e0bac3b9821506ae21ec5d7887715ca300c403868d0eae16dc045894b15e630ac584816f0426294c3da848f08260dd418b8b9b14f60cc4110897d15b20fd411e8bbd128632643658a21174607145f7802f182e306416184590e4a06944cb852081d30c0c43c814f11060844181814f110621e4074835705da26ec43740e990ea22044a58a6d0b6e0c0c44181eb097a21e423a814f11b6002c5678add0d6621545728af3161204140ba886f012622dc4af89490eb607541cc81db01de300c61588751102132c2eb81eb097a1df443c814f020a21bc0498949004e13c42258bef1106284c40f808d13fe145446d800b159e2b7435985b715ca2bcc5848b1314a60c5c634847510aa31e46628123065621ec40387570f6a123c20987f917362a0453d833112fa2b6424384911286289424a8a21067a1bcc12d8c1901d1048e6158879029e04144378093110605d43ad830307323264263812281df188c11283fd00720fec0778a7b15b2250c11480eb1156300c44183b10a2a0ea41d38cc51626232407080fd05fa322414a8c9906560d5443d8159100e0dd43fc855b0a4e197c0c18181094222340cd82c505c205c214acc2b18d2255c5298317173625f436c8a21174614cc30086e912b631e43e5829512362fbc4bd8745184620646078a110bed08a648a84910c850896181888302ea21e44408875129621bc049875b01d622ac0a788b703aa188c6158c0307320ec40f583a9074e076c4ab851511b6002c5678add0d6616dc5728af316122c4c529831714da12f4634847510aa31e466282250826103443d8bb106561b6c64c84c7173625f45de8bd30c021ba44ad826b0e2e245424d8a7b11921d1456c80e117de0adc114421190ee0d5c17689bb10dd00be5108ba314a60c5c4be8bbd0d9631a44408c79005e14741088bc485c3085c45d42b785fa3222135cc6911021114225889517de2472091c88103d612f43be88750996175c40f81a501da039408285150b6e220c46d8acf15ba2b945798b0906060ea41d3887908ea053c00586b3198a2c4c1d8886f012622dc4a481d5004e076c278844b17de0a544a18ad914f61fac2cc83fb1245041643a85b71106236c5678add15ca2bcc58488811296022c18181eb07520e9c25e887908ea1aa40a7800b0d663314589896b099e04140d2881f0bae132c3be886f012a024c45b8c2b12921d6c0ea80270732076c2788c030762112c5f78329024624f4195895510f5048e64c839d0529041644088750116252c536896b099e07cc2db888311b62b3c56e8ae515e62c2418181eb07520e9c25e8475162614e4135888110ea022c4a58a6d12d6133c0f98539060607ac43c84750d52053c44188db00162b3c56e86b310aa2c4c001886f1426023404a8093116e257c4ff8c2b12921d6c0ea80eb02460e6431181db11561c8c60183b115b20a941e6810517360adc5f7874505c10ade44183a9074e31a463c8cc50656221c64c851d14a20adc19943cd90f6201c20883e684d71eac0b98459088a1c5c53d8ad9128628844378b1310ea16dc44188db159e2b745728af31612294c4c588810e2e2a0400586b3062e31a40a78c79198a21e40468095012622dc4af89ff185625243ad81d50732188c0ed8c03076213c44ab88c90db2038417e8c8914260cf412d8ba50a661804374895b079a0cac64c87cb123625ec6118c0f0b0217dc5f7826b07790f36634888110f603a43458bee873b250c56c8723153a2a4a14acb9b12ae294c18b8c69110231e4510898b0db22e8c28e8521182e306416182b1175e0a5414d82b906ce00cc446835904890ca644087e909bd0b8622588e0820b1d243f486490806041434e42b7858a0b4c06782b705c10c0e0f584bd1102220c43c8191060621d40c48877129629b40c5877d10aa00043b982b5042621ec2098331100e1d5c1fa87f90cbe1eac0b984510b8a0ca424b86fb06ed0c0e4af886e83d7220443c814f11060acc0c881eb05d6257c43741f38cba191c32241eb9106062443b8191031621d442a839d101a21bc4a5895f14da00043b98213056a21ec2098331100e1d5c1e583f50cbe1eac19484510dfa05cc24a84cb092e23fa0e2c745103105fe3a58642829f122443c888310fe234c0e28a8910f61dcc43780950126257c3ad80eb110621e443f814f10de024c04a875b011a27fc2448a8910f61dcc4af8a1305ae07cc48987fb100a0dc446d800b159e2b743598b130f1e2e6c20b8bb10b721b6c440847518560f1c64c83c50782234c0dd887510aa33140bf894b14da) (ReplayFast.packedGroup 6 0x97219cc33910f910364388a7f0bbe10ca19cc653107612bc19c41eb8d5e07aa1bec3b1076e1acc062837c88070ec41db86b311520df21fecbd50b010fe65ea85f687eb2f5430043ef97a617da0acc98b02b10f864c58bbe87a325f40ac43cf92fa2efa1e6cb070a1d0f2e5838a20855b0ab456e43bd855a2b7a005c2ad001508261048adc876f082456f43b18412002a19ec33d0ce90ea619e8676863b0cf456d42ff91fa19b20f9c8fd0d5103ce079866c82ab07cc0b7400d801a05520b4c2ff063904ae2988169025618bc27284e7102104be097887e851b0a34439417f82fe21fa0e2c1c510fd00be368802e8287050c43c43a581da10ea0d7c1af10f10576360815c8147026c05142c9920a220a0f1c1e311050596164816487471fb43a586248743190c43f42e78d7a0b9a1cfc5830f35098e0578262873b0d6c1ce8b9b10fe1d243428642873b11c443f4399953a0d7c52741eb8d6607aa1beca530d5907ae0f586ac86ef14442cb437581e61aa21adc35b041608240058acf15ba1acc343818706ea14f2062c87715ca16dc2b7406d818a01b40534375942603ca1afc9cb110a15ec480435b86b62a04108835f0d510d6e1ba8adf06b61a1c567818686eb08243548a1301e50d7e50980f286b7002c56f86b28683261c3f043318aa62972181c54f06050ca643f874908e2190a08ac0ff02290c46439880b09ea08c40b9430388ca1c2217cc89714de169429c426f90de02340fa826e85e721bc04688fa8147028c1f783d085c321c410b835505f100de01b80350a45095e12b888281ff03fc1e542db954e2aa444287c30ae221ca16bc3bd118e28fa060c86f011a0e3406042c583c61d1c17183a4857328fc53b89d30cf90a960c482c710e90a5643a887f0d2e0a540c5894b041a22944178880852b21fc43b818910ea0b1c439412f8ea604ba149c82f05650a3e23888f0851b13d4485877484d7188c30681d284cf2034424842684c703b4395425f843210da0aac18502a9096e43887eb040d095e171805c84532ec443d85b90db5089648d85c8844721dc1da82f2842321cc54985df015507ae0c38a5283c70e7c47483e083c3182c30a888e83ab1a644d0834109d106fe4eb88808377199432241a590da0ac20c1c87b0cce202c24041819222305a0b2c1e107820d6c0f141598d961b644e98bbc829f23f42cf4105820a284c079410594f6033c439814f10ee18b4082887e829f29ec43980cf0316062443a8511059e21fa0a1c47109a1048e23889a8820b14440c5837d10e903ee4ea887e81d320042888a1881b703ec51040cf90f22c4c1e78a20817326a443a40ab953a293a048c2ef05c61f5a020c74508d6196200bc8490d7e209a00ac881002e21e400a887110fe220c1e380b910f621d443c801510fe220c00b83c710e2186c27d896f0fd602ac26685290ad219a401c809111a606ec3b9886f12be05e4020893d151102e634687f3012902ae4a58a6d12b9010643b83b501ee01540d08545008202a405880b306ce017c1db409190f2220c17682eb12be21ba00bc8791106005c17682eb12be21ba00bc87910aa005443f835710ee005c440403f8d1a261c43d81790ee605b2017c7570cc21c0a00bc875129621c430d84fb140602244b7808b0fd6133453684cf02de081c0bf81f302e6111448a8833089e110200ac87f110621e400a8287020a053c43c8883002a0a1c01f8949005e0cac64c85b91806238c36b8c69110211d435488db00162b3c56e86b310ea21546628b1303220bb407583a106ae0ec41d6887715ca0e8c43785b715e627fc35b8b0914a60c5c00b888311b6002c5678add0d6621e4176835715ca2bcc43a88770b6e2c245898a53062e238c0c883a1075a203443786b703c20ec40ed8887129629b40758179065632642dc8c0318561b5c63c8cc50eae095c0e2849517362fbc39c897d0db210b404a8a8114f62b641528a21174614cc2c080ab0a2a104c048833107ea02e40a5814301c22a9c54982fd0b3e322422a87d904b603a205ccb9b110e31e4124824504be0a2c60b851d065a0ccc3e180d5114102ae5cd875710ea21dc5368c03162621e4267896b116a07cc330821910061c0c451807504c6097c50980b9015632246458333019e10c2055ca2114a625f45d185330b021f6428e8bf7056206fc537833c802f2ec436d8017176221e40f081db110e27fc43a88771296220453685b9185631a442a8b13131602ac0f081db110e188c2dc8c2b0a2a048c5f7828d05260a3c3a2844b0846127c1bb849b05ae00e4122835901b5048e5de8bd30c0231a44408c790a4216045d18c0f17361bbc3a4831107fa0fe44d8895b009612741358c1718320ac415c803301ae18d2055c4cf12d602ac3a283d50c9603bc1bb40ab97de14845d18ba51736096c3a4868106ee088c50982d70d4a288c1a280ab06be099a082c95f10dd03be37a82da81d329e45fb4095900e24b42678512805f220c00a8c03185621e4143803f1292238c36b8c69110211d4354814f11b6002c5678add0d6621d442a8cc5162621ec5d788070d1a1d5c12b81c5092a2e6c5f78739082e21bc0468095116e257c4ff82d50eb607540bc80eb07420d5c0ed81e1101a0ec41d6887715ca05944ab85b712962bcc36d8b0914a625f401784130822133c4b588b50cc2)) (q (ReplayFast.packedGroup 6 0x31a421246d1915a1ad439485f9057e17b42a88c690d391b2e235895c835b1a7c0d646c9952e181a360cc030c051a06549814e89cf0d8427343cb8ece21ea079c0f315b227fc57789a30796008c34046bd85621782359c78310fe0834237892a8d6308241d8445d88ae174a04cc87f01320214237845c8a9327fc456879d0d4a1522220c4091526110443946af952621cc4388a81029e12f2356c5b908cd1aa643f86bb12a9111e22381728d4f21fc35d8745092a21bc4bb8a8c8ae722b434e8c6d0c8231f403e86230be615ca25eca3310be039a220c87114fe177c22043a9815e2fda146c873100e13ec146430394de0c0a073c9ff1466204c1d484bd01ce14e230acc6f0c291a9653784b103491a766488473066d0fc6403876b0d1a1fac1f846918fd613ec3ee46838c261ca42398c788d0314e41d4467d90fe1b4c4aa45fb8e520962257c1f3095d10be01a842e86c70ef4454407f8f3a31b463e8c930bf60afc03f855f191a188c1b18a508cef063c26344639102251432584628ceb1dac3864353907a0d4a252c2191102133441784a48c4b1dac03789890e19013e44186d30eee013a300c6010c49055e1ac81568ce7018442e466d8fd61cb219ec33d1345198664c85508cbb1a3444546598bda32442af4579815615e2321cb9b07fa190a1cccae708aa0e642b7465791021db443446418abe19021ffc3ff0f6101f63e181a500f91956634881a8c8317dc320465398d21092324cc030af61fd44bd836117ee192206eca5101ba0cca31bc2e310c1126e177849a87670d9c1d984808c3b1d0c30e8838802f20c43bb8061002d175e5fc8636805b175c016457d87de15f41fc44c788ce131c2bec57d12b1192663484248c5f13ec2cb4425980631e4605860712f61a3c394862f066f31e46488c931912322c40f8c7d066e1092321ca110c85189631282be8c8f17b415f464397ee18da317c5f90c5d19062f682de8c6f180c605895b0c0e1c844bd8a1a8c6b157c2f645e18dd21fd44ad85e08c5f0b7c2a885ec8c1731b43054461975e21ec36d846107a118962a8807e8c471ccc647431986321c9a30ac3191905184e48d87268c17246c641460798223092301cc0f0dd90ec61d886b28c03330c39845fb99861a9a03fccc300fd17e666287308bef331435345ed998a01fa0ddc1bb02dd0e062c5838080b3161402c45558aaa21d2240c48110ed153e30d854e8b3b11ac3cb458f8bda21e2006c093001907a61df81e883fb07f443c419f833e21da0c6c18d10ed0cf618e833c874b037c1d2457b8b1e0b5a18ec2ff063915de10a80be8a7b10b437541c7838e2fda19ac3350f820cdc29e4523854e1b2226fc52310f506de2ce84df036e0cca234c93d0d0605ba1c0c46907010a3e3a2828e862b12c418a44a180d205b2005c00b0d662b3c1564353894210220f4c35303d113f6440883b0c6e1dc427e4519934616cc537849d896206ca0d3c1a706cd10e62bb857b08710fe61f7849d07f112c651284b1144513b62ce84df111d134617680ea83fb162428c82ce813721fc2258745013607f216bcbaf10f6063c2f842638a22181a057cba517720b5a011cafd04c62bea010c023004213b2052c0a5015e1342076c0e701da13422f9c019003613b22f8c20308c20ff22f2c8830b1a01ba21cc43902f5178e51988970b6517864bd8cc51419176e177876b084d1736039875a8a0b220443885050fd6133441185f08b932a4424645c585722fda150c073054219022d2c0670bdd149e57385268b4716340d845a1946a0f320b5c16b13ed167e45586aa8b3728fc1fc432990fe1a14194442b8b3610aa112ccc5044914f644e853c879b2b9c57785710799016641780588b370ac460f424582e2085c122458f831e14aa160cc17058230621afc9a306be12322aacae70aaa21da1fecba307f9160e4e58a988a4f28d42934581946a2a4215ec2bd02f5155e2ab82b88ae7282c35543fd87c20ff22aacacf0f4615522b8cacf14651556246835f1345153e266871286a308f41a84315942603cc5678ad915de21d443783151532151653781b28903062402440b9831602e204dc0990136120224bca9310e6108c2d984968a7b20f44de4425884a31b2299c8a9030e09ec568452b8b72080a293caef091908964bd822482bb162c0ae438b90de21dc038838a8a471ffc38a45218d321ce4326451d818a2b440c343cf97460f3a1c5c38b0179143e0c981348a0f2e942ab4115822a21ea281cc1f0d2610ac35584e78632320447344bd875228cc44b80b6852712f414944e58ec2220a0e9c87903ae232c0e944df99121efc64544d191e616e443d44c788ce12741fa44af85fe084454044239526108a250c24314650ff610183fd093b274c5dc449b8e1a220224bca3510be0c72247c4cd11010bfe17f85031526053a246cacf10ea268c1e585b715ce28ca08ac75702290ece1d783b3110d109621588ab183d0136212804d11d9088e43f845f065106360c682228913086400844878ce621d425e84cd120d120623686130a5511d6301887088cb176c2cc4455876e22a20cfc1f1035201c40cf445391060f1c1ab44078c36101a220c14f146510ee03a845310de21dc0fa81890a8910de43a844b10761c5a219c80b0cce1ac2079c0f30a062a4c12e442386ea2a7428182111502) (q (ReplayFast.packedGroup 6 0x1fc439822b13fe07cc54082ff076e22a4529840310e221e42888a1310ee0ed4573802518f2201c33c887f185606bc0fe847101720c3c3188629110231a449c834b067e0b145678a930962037c5d2815907c2131c35483290eae245c0bf83a117de2e6c4dc87db08260b3439f83fd093a122c123807710ca13b43608bf7144a0a6c32f895b0d92305c601883d14521c844bd8c0b055e1a3c45683370d2631b42fb86ab18fa0afc31186348993245c43f43e990fe1fa436543e587d20f94321447b90fe1d2423d43e99736284432183e909b9055e43888f505820ac4003817d0066055a205c3c710fe1fcc4aa840b0b2d009643a802510e6220443e887f12961aec26444cb90fa20ec2b5425398f231bc63e8c9304a61902264c87f10fa06d4536886712d512b61e3814310fd111e04e886712b9107643984fb099224fc2b081fb0f2a096a19ec44710f90be61718626836b21f441d86c5036902de5678a8105fe2b6443880b710e9050600f82f8825b2e6c51740a580960f9a04ccc0307fa1bac63c85ff014a1782012c87500fe04b443c84cb10f621cc2dc8bb103e62b3c358887d0b6a2c4c5738bed18f200941e38c9910fe30ac50986bb0132220441d8339072e2e6c20b838b0db6300c529842d135e1ba410187f512f60d843688c0b17ee284406f84fb0fd60f74492814085cb186c3a282e48283268c25787a2813321f403f812d10f2132c43d8873004a21fc3a286bb142630ac1e38c990b722ec40f98acf0d62112c2da8b1315ce21dc5f68c79121a0e2c5298c03062e08a421686e911020ce43258b9b135e080c3fa897b06c2026406f8a1117ee12c46058a5d0a0502663b584fb0fd61c7c3fb402590fa284c43f87450d7630ac2658acf0b6a04b45f684ad110220ec19c8397032e00942858c03176221ec2dc8b1303e61ac45cd84170db610b4374838b14a621dc43c81f515ce01fc08f841d01322a4c2578c9915b22bbc19e81408a1721c430d84fb0fd60b92256c87d10fe1d1435d844b025a21dc03f8831121a196c440864b095a21fc41887450d7621e40c486f50d4e0e8437b86970ce512b6256887089971aa443e44ad820e1fda236c46d14c108b6438887d0fd620ec172414194221922096c88110fe11c443e86bb0e8a19341b5887310ea183c225883b051e2384256814101ea182437c89ad099608b42d8850b02de04b4425449d9746155c5098ae710ee27fc0a780e70c0a102424e86ec86932b9c577834910ed01fe03f887483c314440f08a008a5b087c0b645098fc61fec1a0404590de21dc03880bd008a0dfa03fc07f0bca220222fc43f0b4d106e39f84ec87bb186c2b242e590fa112c11784bf07710266172862680ff21d403f888111061afc1ee887f0eaa172c04c859510b2219c0b786ff0d850f6e2d78662871707cc22a84ae8693037c2ef833c85b32b9c43b877f02e2178c204410790e2186c284409991061dac1ed407f90ea220c43f86d311020c54417886f0c3221ec2dc8bb110e631a42c28c2b17de2c4c63c89ff03e61dac03787fd031616542c88a13108e21044c388590ea6300c0838a8105fe11542018a530db610b416c8c69185621fc44186d3110220bc3fe806f0b2a16444c3885918061bdc60c8bef0c322ec443d85b9162607cc18a887d0b0a21cc437818b108e21040838a8105fe100c36d842d0dd2256c22a8a5310e2284c5738c79047e01fc43f88830ed6026203fcb9b11d626bc3bf82030fea25ec3478729159e037c3578a1108122fdc52e8c0b00fd0b6664c84e90a321f8c3f38b9b060a09c44d782d90406149c22f410790fe1b4c42c875310f61f3c417876b020e21e40fa861b099a1fac27d84a50746106c29684e90a9e14a401c823906aa08fc12382cd0742215437a838b0692015427146198cfa220a2c2c88310ee21fc369888110ea0c56441884d0b0a0c5222fc61908bd12f62048a130979194e441887f0d8e1dac1ee8a3d0646194c49544658ac6159c23243359912322c40f83348ca7192c54a462784721bc22b2c5650802248a302c5f3060629e2300c87b175e19da284c50912dd136626c88530f5e1ffc3b18856841f1114107454b858622b2258ca130d5e2a4c540887113fe152c25886ec8bff2e8c5dc8a3f0c9222022a2c08b0a89152e5408a1313fe2a4c35783030cf501f634f807c8a8b133c0aa4489891205b228cc76b089913ae2fc85510c8d13761fe86c117ee1b9a1e6c6c90d8225ec1b08652862b220c26e862681e72b9c57784eb0a960f3206fcae713fe2a0417f8ad915de21dc43889a301b603cc16c80df0a8905a65098ae713fe053c5678a3310ee0c540b4407f8d2601fa26ec93b0c09117e60586c10d92256c4bd868f0e521a7430040a58be602943e14303942621bc4428302816f27fc05b433d93fe14642e440b7867a02dc2e4431d863a2bba164c50d09b9026644186d3105e17fc04c82c90b221654030845f0d9e1bfc42c46f590f221543d446f3915a1ecc0d646ef912e1a9400985e085430acc15086de8ddb10242a58552867b17242ef854b15020cf2234c08b12961ed423444ab991a1aac47a8332892f27fc2578497146a02de5128a23112e12ac05b43af874e0ebc0f1414390f218b40a14407880e21c2365c7490d0a1b2c1d046e78fea302c4bd83610da11b7e3ad805c8db3) (ReplayFast.packedGroup 6 0x6b43498c6d04a631f425540af900e0a34496841d099e00ba04dc2db14660cd204cc019185601dc4ad8bef17ee1092049c87510e60e6c43f402f82aa05bc0b98451005d024600a879480ef1a2c43f868d038a277202ec74b0fce18ca01ec019004a07cc43c8b1110ea00f443d8bb10b7221cc288887f185611c40d7839b059e02e418788770b16017412b86310c520b1417781f7193212e454083a102fe24a46348b9b0a6e0bfc3a2818115262aa41db840311522fbc0a785270db6294c2168098807b21d400c807f10e600f443b887f008321e42888679059e165c17188b2807b21cc43c851110ea09fc43f40398d82300c63c89ff12b610945fb80af081228cc37785b2804731e45d280af07f21b042f0895b0b6a205436c401d8f0a0caa00cc0191101006e20b868716260e6c4544019812221ec2dc8bb100fe01dc1e3887301362e6c0f98093081a0edc1d8887510fe008c07988a90d0e1b6c26687eb09f6081c2b4861b07d600e41ee8a0308b229fc2ef8c2b19320f141e08c7918d20064549814f0b4226bc00d887b0b7231e401e827700be035406980d7066601045f7842d04061b044ad87210bf20afc2f6855119221a3c4bd8c030fe9006e23387c318061ba44ad87210bf20afc2f6855119221a3c4bd87f507de05a4508401980fe01dc43a83c710fe008c43980f310ee31a4048887b0b722ec404d8b9b03e6024c20683b7076222a434386db099a1fac27d82070ad2186c1f58039020e29fc57383dd0bbe30ac64c83c5078231e405d84cf0d32261c348880502562a4c25d814f1626168429389af1422119c09b887b0b7231e44ff801900360074537803d04ee138c02f82d301a6300c1998a13066209f209bc7c30366300c13e8acf08822972049c07700fe21d41e3887f004621cc079887703ea026c27d8025012221ec3b987eb11a6047c04983b502ee1b54235843f129205b43ad80f7026e10ec0a6870f002a0f5a049c0bb007e0a24019c7eb09f602ec34b84cf02be009443d811f00fe00fc049869910ee072c0c3811f10ee07d427d802500fe1dcc3f5861b044a09dc01e8033027204ec4a4805f1386003406b86990402257423788d4844b02ec34c8697130e00fc4e184cf01260e440a880fd0976075a0c3c069079502ee30d80bb127103ce27d87eb0c36022c4a5840f130e02ee4ae846f07f613e429d8922812301dc03f887f00460f1c317887280472204011404583e60bfc1db818715b2294c589839b0d0203ca011c07f00ee0f1c048887301362e6c43d85b9176207cc54082ff076e0ec46158c9918f22b3c0c386870db602ec5898a53135e119c114809110f616e45d8807f00ee0f1c01288d310e6026c5cd81f315020bfc1db83b104562b3c0c386870db602ec5898a53135e119c00a802318d207d46158c9910ea31e4509822515ce01142588c0314a2297413e80df020508a65f78a93029e300c1148a13016d09f61f785d6844b21fc04581db929603ba05dc023012221ec2dc8bb100fe01dc1e3802511a621c4439809b173607cc54082ff076e0ec41158acf030e1a1c36d8ad918d207d408f8773185621fc64c887518f20e6c5738aef1526053c07989af08ce076c13e80ef02ee02ec1c041db97de080c360895b180608a40e582b10fea25ec347872909d6324416d8a511466160a0e5c3b50092173402a40bb82da01d40c64023812221ec2dc8bb100fe01dc1e3887301362e6c4ff81f315020bfc1db83b1159e061c34386db15b231a46158c9918f200644428c0303b6300c442801b0032000c048887b0b722ec403f8077078e21c4439809b173607cc54082ff076e0ec41158acf030e1a1c36d8ad918d230ac43f8c9910ea31e40e5839b15ce2bbc549814f01e628cc4d7846701762fbc10183e50d822a644ad8afb15fa008c2f488ab112a1fd411241db9626294c4d784671526053c2e48a1107ca0fbc5f786c10b6a256c3fa830312f6076a05dc87f08e200f43a285e706de035c05d422b80fe01dc1e38871012221cc04d8b9b10f616e45d881f315020bfc1db8c2b10fe326443a8c7910ee03141cd808b12962c4c1be8a530db626bc2338c0301de2fbc549814f04520aec509849684532e6c508822905861372114cc6907c903be43f89870d762164433816f0c9603bc1ea41db93221b4204dc87f08f611bc1f44091910201fc03b840b10e501f60ed8a5680ef220443f807f10f211c443a8873045621dc114887b035e0e8439f81fd00ee026c5f785110b1e18a431882cf0b1602e40bf83291856284c1da8b110fd613b41ee809100aa0b342ef8acf18d201f2166c7eb0a22041c23a85370ebd01f663c8bb110f616e45cd89ff03e61ac420b86db085a00941c58a53135e080c360895b0e422a4c2578ad9069228445fb86c912f61a3c64884eb0bee326415f823f11d617b416c855f14ba01f2162c51b1272153427c422980ee21d443988790a22201c43f81af059e24b42c5875f110101de440807710f616e4588887510e608ac0f98a8105fe0edc4548a53080608a45d8887710f20ca45cd89af08ce21fc23881af07421d145f782030d82144418786290c621cfc0bf8c2b10e2284c57384ed1526053c24b8aef01b628445fb86c912f631e4634895b0e421a3c64885f7057e17b4567855f0962323452e8c7d035a31b203bcb1110ea)))) (q (q (ReplayFast.packedGroup 6 0x47c549876b089a2a045d88b9b159e01144d785b9001607cc25783b700361b6c2338091007220bc413884701261a64601814f15ce2b6457780951626036c50883ef0d8207d4057869508d62a5404c803e815f04bc1b38c2b193204fc48f849517de228c3a58bf7042e09c43648c6902e2138c519897b0612270c169868f13420d640d587290812297443f86d3185604fc48f8bef11461a4c0d6821904b204c42cf40a590ee07d454d80f712be128204cc37914d102563b5887f0da611c44158511025e24a40f0409397362b3c5738c2b10fe21ec2dc8bb1193227fc27488590fce1f8c3a980830dee0c140f08271142605a46018c1916260abc50886e9040a2fe41f786c90d4225ec45684e68123007c43d85b91762003403f874710ea0e54439887f007a2a4c00581f3095e0edc3b5844d1736006c36d838f10ee2b3c5408045135e119c0a78ae715b22bbc1c480550da630ac64c8c790b1a16442ca8b13130e03bc06d84e910b22fbc2958a110fce1f8c04186c117ee284c25886c914ba25ec0d683610d6a17ec601806993fe1a4c35586a505622214102403d801a21d443f8059110100e64148841104d002640280088047003443a8873058e21fa00fc67d0019006649e87570d1218ea006c8810032009403f8c7903e600f4049887b176216e43b9887f1856007c43b8873076a07d41ab818904ae176c1768c9918d2257c43a8023004a01fc049887b0ee600f400c801f10ee0d5c176895f03120ed42ed81f510e6047c54681cb06e61b7c1508329056601a41c8800d06ce0bdc183829d054e228c11a81d514e1008e4388a7f081a101c3f588c30bbe21ac26683dd076e22a45cd87dd045e096c22c83b100360dc436d8a93029e16844d784670046133443b835703120ed42ed81f50512003403982b305260804411837b0b31008e1ef8023180617841f781691421007e00f887110fe21cc27d88750116252c08384cd127a29b412d85450ace158c2cc84450e2e20cc41b83c910b1008e43d8c890f860bd44e2401f80fe00f40128019012621ec615887f0ee616e45d889ff03e60594142811f05f2326443988750b6e0e6c58980150e0a024457281ef03f22a4c25783b706fa147436d8a53159e2b6415d818f0d5a007c144837312921d6c35b8427075a221c01c8a81086e05440a6814517de03842bd82fd061a1b040e18a13111a0d142d988f50046192201cc01900fe009401e809310f60a1408f801f05121d6c3b9894906e621cc43f8875073600546018b130e0a12bc5678ad9057616e45d881f306fa1b6c1db851d14a6063c3568a9315ca16dc17c8c991856053c01c842710fe0e6c00a838310f62b3c58985b7185616e463c85b5089620ec509891501ce232420480e102060bf41f78c8918d2178201ccbef0af6008c5fb83cc804712f4081401f80fe009400c809310f600f4142811f10e621fc43a839b002a2c4c3b98705095e2b3c56c82bb0b722ec40f9837d0db60edc28e8a53031e1ab45498ae50b6e0be464c8c2b052631a404c802500fe006401e809310f60a1463488750526047c439887f0736005458987730e0a02442578acf15b20aec2dc8bb103e60df436d83b70a3a294c0c786ad15262b942db82f9193230ac00f8a810bbe10dc38b8bef088a15ec5098038803f01fc00c803d012621ec6348c031762063c54982f9193230ac63c814f003e00f4549814f004a01fc00c809310f60a141598c69074e07e40f7887305f232640b28c2b17620a8c155829f1426260c07380b5015a1024450832d0045007e5f7857b0d82256c2128bf7020610245198885003e025204cc9490eb605b404c8a810bbe10dc38b8bef088a15ec5098038813301fc2688c6918062ec40c7887f07362b3c58985b7185631e40a78099084e21fc1cd8015070631a41498acf162616dc615844b1426245407388c90812038415b802281332fbc2bd86c112b610945fb8103081228cc442809585b61af2049c03d0032009403f8873100e02bc4398093031621d443f868d01a60094439807f007a024c43a887f0736005434681910326201c142875712960254171823d013205d409280a50569026616a8373013102560f9807f007a024c567820910ea16dc0c48ae50ade21cc012887f07362c4c5298285175e11a45cd89af12961ac418b84610d1a006464c8095150204143008ba317722a4c0a781b90afa30ac03b8bef17ee0f32069c871020e1fac27d861b045e0f74107817312961512057c877076a0d5c0c482570bb60bac176895f114e144c4388a8d0a22297c43f4099800208544e38220812721cc00c802500fe21d4049801501aa21fc0498b1303e612bc1db8875003201fc0128873002a2a340628a5306fa00f45678ad905760564572809103f207bc0b288a7011616dc549809905c60be42138baf0c02300c40683ad031e252c234895717362e8c5dc8a3f0afa1b04615807717de2fdc364897b06c202bc540814f18d2034a04cc093162607cc25783b710ea006403f802510e6005454680c514a60df45678ad9057605642348b9b17460f84263807717de17c436088a71296025464c8ae50b6e31a404c85570812284c35740d590e221fc453808b1296025431b80ae81a7302c63c868f0e520cdc32080d31412102463c809b191a31f45198c6d110a007c21540d398f2) (q (ReplayFast.packedGroup 6 0x1c3a000c1010002183c43f805d00161d8c02784710a2223e420f85d301460e6c1bb892901d224dc34c81af0d2a261c49e887110ee21bc43d89ad001e059408f81f5031205dc21f870f060201d409786310c5202f40f0816b084220cc04180750df219ac2f5837e8107020c0688219042a0c9c0b689490b9d034643b84a3049e034406c83b28203000443f84710c1e21f40da844b051e1d1435d849f1076040432d81370fc621cc000860f10fe017400587630a2224dc28089ad060104e656786b0826f21f40058881027220ec0cb4001800221ca098cc2b074211ec3a28b9b17de20842bd8a2d0fea057a082c361026d0006440887f001600044a5808b14da036a072c87b0eae060a06dc76310a624dc4a384e9037619943c381c0804f252c536808b00161d8c2708801009e214c43d84df0cce102c42b8411082619143d687710f0e1e243c587ab088a13cc48a80270b5102be309860b015d02c6390897b016102de072845881631a3c057c0b301aa17b415f4095812a02644108281050606ac4d1400190e6002c000866d1101028e40087630d210006439887f00021a14005847b08d611bc22e84570a1a13a434d81ba81071ce427740699526053c25788730a4e204c03440178b3602bc098895b17de1c842da8104800300045cd8b1303e612bc22a8a5310e621fc43b800b11021d8c0b48bb1135e21ec2dc847318d2100c1e88c2b14262a4c540814f15ce2b3c05b807f104229742cd80911806005a034ca9313fe053c257887315ce036c29381410639005e364897b015e302c4ad86f3029100065cd8b1313fe07cc257845514a621cc43f887110ee002c027886f11021d8c0b48bb1135e21e443d811f0b7224dc2398c6908060f4461581f5142606245498a81029e2004573801710921b4c0d882c90b2a01844c3830b02aa000433280a305ce1f5442c87e70fc61e1c5f7851701061e9c10180fd09ae14bc1c885391552300c3ad816d0a4e154c0b780eb104229744ad8acf115628b434f80690a921fd418980d30c160c64058416f814a1ae41fe8c1718320b0c15e852682d3002c49b865d0a1a13220afc97b18160d84456813682a3141c2e2413991021d8c27e4017802e21ca096c87d0b6a2fb419c812d026d037e22587f6802f005c005866d11010276266825a802f220443f800b0ec606d400b808b152a24dc09c4017959e2fb40a885b910fe002c4008017037a2e6c5898a8105fe07cc22a8a5310fa1d8c0da886f013a1a345d889af0406100c1e88c03014a16d43fa8c2b12f60d842398a1301be20845168c0b115a0c6405982bf0bda0354634860a813b002c04e894682a321ec354887c829b2ebc1d4401790fa052c005877710fe24dc00b414b8e8a21fa00bc87d0d7e002c2258017099622020a4c6130c1604aa058c0d50161051601080ed107d04fe28385c51815040e0e38102827b21c43f584fb086904c62cd8a2d01521b2409840b597de28b2005c00b10dd017641b805c816302c464680b5057d049640d812481c3323407040a9980602a209cc87d073e06d44b5413192b625ec09841378d6a1ca405982bf0bda195407341058fea02cc4bd8105057d04c634786130257035c06a8646824b323432c41058d1e03542f641039816181c4bd868f0d0602cc16f85ed01aa039c009854b103503be64985f681cf324c33040e19926157a06bcc910bed0356648866081a731b439a40b599321742059cc990bf102c664c86a2815f119c30140a987ea180a052c42d0c05026623386e8812b0fd4374409385722fe2048ca3f17f100be344802e80ff12c4439407d94da1512003c2c1000d006600c887e80bf13fc1ed40458dbe220a01ec07d10f100b61e382f8804b0e6443b4023805a21d200fc2e30935006e3f6861c801b294c0f58460801701fc00d8877076a007c171802310fe003443982a500aa08e4369800b004a0be433e8871047e21d4247888110e221d430d84fb0cfa1dac3f5882f020e19a411783dd0746096c01e876b0b2216544c381550f9e05cc0cd84e2807b150c01c849108fe113c24a4025801a21fc43982c710e9008e43d867d0019007e440800d10fe006c3b588730cfa007c43887eb09f61a44386871f100a1a5443a882f0c361334030845f130e21c415484c30256081a00fc00d003621dc012801f00fe002c011867d03ea21fc4398519054a1b4c3b9811f039621d40198a8d13761bd4176818d023603dc0708071016202cc05486b70296052409e836704d2017c290824480671dac238882b0a2216343c9812f125200e442381e08047003443f8873058e21d200fc00d0cfa21ea00dc87f001a21d402c88808017220443a800b10e2186c03f887f001a1d1c3b5882f020e1fac266887309f61a44274825b0d2a14c4030845f0e9d002e440802500fe00341c98389072a007c43d87730046047c01e80a50016003403f87470ed60e5400f802310e621fc2268875105e00f41c9861b006613342ca845e8017007c5d8887b0b72003403f874710ea00941ca802310e621fc01e811f1526002c0f984af076e1dac2268b9b00361b6c4178877159e07d43698c79150201144d78467012200e4413884701261a5404a87010b3a00fc04c8986812b01fc012800d0712007c01e8877071e21ec1ca805518f21d1c011887507820f14439887f0da6) (ReplayFast.packedGroup 6 0x220c171888301ce008401788710242077c0268355006a248401d886e805f008401780d510ed00be441802101ce2e6c1ad83c7162630ac54985b7008631e406a8ae5159e0ab40628a5307a2017c2dc862714fe082c10887a313460f3c4408c690fd600bc5d888210b3602a44ad8c0301fe25ec3478729173616dc5678a7f041608443d189a31762208443984fb18f2177c5498a1304ba28cc2048a5d0126302c21b861b07ba2fbc501814c805f0084021805f10e6005444183c70c4e201c146888101161dcc43f886f02962184083894b083a133c0174031806209dc125405f90fe21cc00484fb01ce2e6c1ad8b130042010c06a8a93002a2b3c15680c514a60f445728c790b6e177c44183c7185621ec5d7868d100e0a344d7805f10422204634808917de0ff4054895b0136123c16583c710fe21cc0ef803506aa048421e810903a2062c0c88193047a091c43182150fa624c40b987ab00961114338851f0ab1026e0a48409026e1b244bd868f0e52300c6058573029a043c3dc861714050226440887b051a1d5c43984fb11060f1c35d814710c210f43cc8233140607ec135405f9426033a021c02101aa16dc43985df01ce2e6c1ad8883078e2c4c6158a9315ca21bc509808d020a033c56780c514a60f441e784fb008616e44408c690fd6044c239805f086e220202fcbef07fa017c3b187eb10e613ec214887e80bf2ec44108a2d01521b244ad897b0c26189c53f825d1466102452e81ad0c16035c16f85ed01c2034c60186930d560f7422c4043808621cc400885310fe21ec07286670d1a24f444084d902290086441802100be008443e8883078e21fc43984fb110220ec3f586270045017e0168870804b21cc43f87eb10fa20ec27d83c70c4e008e43e86bb05c90086010887106aa048443e8883078e0db421e8191032618f41a84021980621f444183c7004621dc0c480c1076a0e1c634888118f221ec441887703122b9c43985df175e21f42da8bed01ce2e6c1ad83c7162630ac5498acf055a017c0fd81cd024229fc1058141011200942aa85a10042287c07682d70d7201e4605895b12f622b4347881b0e5203bc12982df0d5617b4349809b01c1017e44087eb099a21ec439880709f6062443f875710fa1aec1e388af10de02340ec81f5080a09ac1a1834f140600dc1d5805f0892110c0ad84cf08c5030643d8873100e21fc27d887703120f1c26f80c110de14d444981e51101030643d84f510ee06243ab887d0d7621cc333823107560ed438584b7070e21bc03a8843109e07d4240871907da157402585670ac603041dd800502220c42011c87b10fe21f444183c706da051c21e828d10e6201c43e801b001213ec1d287570d76053c0fd826b00461e640b9880d0b7a0e1c2e340238c5613ec011822f0b7616f43f28384829f21f41d287570d7621cc49f879902e620344228449070e0ee4412873d0b7e22fa01dc12106aa00d40ef82cb078e023435b806d0322064c11e803a828f220441d84cd0fd6195c43d828d10e6201c27d801b0d1a062c0a3856109aa07fc2ad84430dc9051e440887b0316086c41281730ca2051c30881670f7a1edc20a8418829329fc5498a3314260972073c0e710fa03544418873078e052444082e30c4e101a0a5c2d50a1e00a20a4c87710fe21cc43d84691101039e440888310e6039c016840681cf039c43d41458fde21cc27d8881105e01bc266818b0b2216540e983ff07b1001e63486b912b626bc4108006827f21dc316857f10e21de423b84790a2211d43af807d0a6222c2095c8010379039e43f87570cfe1d0435d864e800f31e4634888107fa1fd4003897b0be61a3c3e186830255001e0528c79016a005c51680d9065a302c00388ac81ab220c171845281671fd44bd868f0e5202cc16f85ed01aa039c16d881b115a28cc09f40cf88462c4c067410990e6077c090843d03a20422067c9a3019e10f409441419426097209bca2d028a0542094c423152621cc4388a7f0bbe097450f40ff94fe082c43887f5016a305c60c82c310421c9421c85788113284c21140278002002c43a8027078e013c43f40278016009c43a804f10fd009e01382e30001009e439800b11021d8c43f887501fe252c4298001004e29b4045802d10e2041c3f5861b09f625ac0dd80890cca04dc3c481c082271ebc08740ff8016052443b818904ce0004013887f11020d5c01688710fd621cc00588810ec621d4000802d10e216ac3cf848f0c3620bc1f5840105ba111427881290225009e440887f029621dc43a80270016010c43d87570cce1a343ff80ff09b21d8c4a58853005e060c439402790e221bc439887f10ea052c43b802711010176310805c81db2ebc1af88210281008636d83d1004203b412185a0829b11642b9414b831221ec00081490cfa095a0a4c14910ea002c027887e829321cc43e887502960524438861b09f621fc35d822d110105260a4802d0001052643e86a910f504fe204813e82830534516802101da0d4a09bc00b11021d8c43a84cd0e2e208c31c84450ed104be0d789e0820b108c1de4001800221d2080c581091903a660180e8816b1fd436485b5016903a604886c918160d1a06cc97b020903463ac88088003000444040a3927a11c443e81b508961d1441d836b0fe211b2000c00110e5020e238843f0daa))) (q (ReplayFast.packedGroup 6 0x1de200ac87102ca047c26d89490eb605b41e280f701d606340d08075010600fc49c837110021eec032808102e223ec02182d302f9004e001887f073621ca007c87300060014003851110fe220c06a802d10ee21c4440857f0c5a183424787eb0ef2022c3e88a75027d001e001887f10e621ec28880070b2e2202003c87f10e6000c00280d5073621da002c00f000e220c1da8873000614440c4886f03ea0014438801306e2201c43d811f110200540bc85890116212c07e83910eb605b410f831a802b21fc001887d11021aec00a89e080270014438803510fa21fc35d8013000e21bc0fa800f11060ed443980030a220624440883b06ee24e443d86990d0a1a5c34a826f023e26b400a808b0ede212c04b80fd07221d6c02a83670aea092410c873900ad005643f86950d2e26b40514005800a130400185890c1a21f4440883b0896169a002c88310e6000c288887f10fa001400a801e800b000c306887310fa21fc35d801310de003c0038883076a14440c4888110760ddc3f584cd10f6195c137890904c601541b38015127219340f6837105e60f2c0b882370476001410e806504da0c8407b804b0f4205b4308817700e61b8c28d878d12ce0fdc39584f0802b22043f5883b099a195c3068697130e26b42d6810d0b4d004e43e886f000e220c0ec887310e2000c171818910fe0f1c35d83b5070e004a007c00310e6003c20f8880801f2204003886f03ea000c43e88730a22005c00a887b04de003c4008883076a21fc0c48939024e261c2d685c100ea02f42408199018e0f2a00bc883000e06241da82e310fa0f1c1c388731002000c43f886f03b221c430688810ec6107c4f881330a0a29d40ae401590fe214412840138a2221f443f89e10f8e008a003c877000621cc1cd887e80072c4c0018a93002629fc105887310e2177c05583bd1152294c440887f004218bc43d85b908062ec436d800709f631e443b8c2b10de284c137809b031e00540f285691806101c0508b9b006220845288c69002d0056440887310fe008400988710c5e2ec45898003152629fc10585df01560ef44548a531426026c0c7825d15ce04a443b887b10de16e420186db0fd6133427d8883000e01e463c82cb18560fcc1e283c11806186c2038669013a12fc50180371736120c2b4845910420254098859b016a1a6406c824d115a02c4605809114ba15c42044013800621dc441800710e601e400a8881004221fc004886e801b0a44291400983be06240fa806703ae01ec28b877300bd001e0108873110221fc441800310ee01e4437866d10e2077c0c4808d03ea019c0eb851700be1d8c16589490aee13ca001c0791106023c43885b7162621bc5098423001a1dcc00189a3000e25240338ae5159e1e8a003c08d03be0f5c0fa8ae5159e1e8a001c0791102023c438886f1106008443f894b015a003443982850ee600ec2058003081e300c3fd808b03b62fbc5d883c50b7231e40048a931426041421182cb011a00d40ef806d00ba2a0410581651626001c4a4806b00ce029c1be80c518d2033406480c701ba294c01781a5030217542b6400780f22204047887110de220c010887f129602b40068873050a1dcc01d840b0006103c60187fb0116076c5f78bb1078a047c2dc8c7914da00245498a13020a108c165808d006a077c036805d1502082c0b28b1307ae00f40fd81f501120df4062816d0db6294c268818f18d2055c04c802f0262004c52881b701ba11f424285d90c7e00c2001c87f110600844398881011601e4047887110de00344a580ad050a1dcc01d81db17de102c5d883c50b7229b40048a931502284c12e810508460b2c046803503be01b402e820b02ca2c4c61585170a2a0f5c1f4895d03ea2e6c4d087e3017e0df406288c5042e1b6c529815702f605c456781010006300c003403b811a00d40ef82cb00750036441802100f22204047887110de21fc4a580ad18f221cc5368a931502284c12e810508460b2c046803503be01b42db8b13185621ec5d7840b0eae11a45468b9b15ca0314567807714a600343d18bef135e268c1fe88210152300c03e809318d2256c05980b7020501f6439887b100e29b428b8515032a084c0e8807d03160f9c2088541116102b6439887f14da022c06d409390e621ec40382611216042a047c881004221fc0798872807700ec047808980d6089c05680a680f300844418093110201e443e883b10ee2c4c43f8a9310e621bc509808d03ea108c04d81df07ae1aec28b859710f609bc044887f10e6165c43d887d0d76284c04d803510761fac09d874506720e5c22383dd04ca0cf434c861e81132a040a080890a4d01e603c887310e221f443f8881107613ec3f5802280f3077c43e887f0b6a2204049887717da0084589888318562a4c439886f142602340fa8375084604141eb88a90806145c529859702b221ec5d885b90af614f4634895b018214f4615895b10fe165c43d85b9176211cc0958b9b104228b403c897b015e22b46018c0a818331e460187f512f604b2047c1cd0236023a058c9b70efe0e34018409b95ce21dc549887114fe04a412e835e812721f443f88731102022c0ed40899026205c2fe405f8b2e21ea017cc2b0db615ec05287f5005d0136615853d00f200ba021c0c7006100ee046811f039d00be4ad80b08043) (q (ReplayFast.packedGroup 6 0x9cc13a808701c612a2004c87910e213dc004809f0b161772002c87f0006001443c887710e615fc28882ce800b001443f400f8bda0afa002c005000621e443986bb025d001643f800310f221cc00285111102003c40081af1271003e0018879073a003c2dc8873000a22041bb8bb10db631a40088a13084614445f78b9b15262c4463c8015000621e44398005110214443f580130b12162c4c380ba802b2a0412e860f08e2050c0d7805d065e0d8c49c86290c6214dc52987fb03022aa44d785270406208451683a108360132009c8790c1a144439b84b313e611dc28d84cf14ea1a442a387808023000c1638872800b001443f400d90f2107c00b400590de21f40078239002a21c43bd8215006a218c001887905960034009888303d21d444398067005616943c2875d000a00441e1842f03e2079c170811d00e206a402381430345004610a888310e200ac3ae800500ce0bc43c2827504e607a401a82390d9a26041b485c305360a9c00840178266021404f84770b25002643c8a2d104200245d84015800621cc006801510f2220420f858b0265005643c860d1102107c2fa84770265004e2d18880801b21fc007887d048208e4165801311060ed4171801507860efc006887d001e004c4408015000621e443984f70c1a09ec247801710dd0036438803506aa1dec431827304ea21bc033802b0bde1d7414c81e3001a12a414d8086802f220c1df83c305c60ed41208239067e0d343f58029006e1d7446c800500aa221c0cf8366802b220c17183b510fa003c120800310f221cc17d835d003a220443884cd0fd61834243849307d5004e00188790b1a1b4c009874711021dac2724013800621e42c686d305d2003c1b2887d048208e4437801310fa003c001887904721634439885b094a2394259877b08ee083407c401390e21b34440806700dd004604381e705c1003e43f800310f221cc43d868d0a221d5c007858908e2132407d84991371003e001887310f21444167400988e224b400c40078b12162c00c4005875e220a001c00310fe0014440800710e61b4c0194007800a0024003802d0bca2202004c87f10f61a34002800311320952003c00310e6001443884f711021dac07c40059102003c438800910e6000c00382c9105e1ddc002887f0da606c44b0859510ee261c008893709d2251c0dd8a7d0432004a008c1d910dd003e4398003000e0b2441788010eee21fc27d87eb06821b842ca8764801321cc001887f10f60fc443881df105e001c3bb80050da606c44b08a0710de062c43b8889003d001e440800f1342000c43f80090e720f8c4378017000e047c0ef82cb10fa1b1c0468015000a21cc3b5851900b21fac43b8189076a07d454683d7078a0e4c1c785170236015400d86990d2e1a54030881d004621dc1da887d01fa0de454d816d00220082011c525130e09bc0bb852d0041006e165887d0d8e0b4404688b9127209bc179837102e20f2c10e83df064a01cc065894c801f2204001887f001e1a5c34a8061000a005c14a869900121ce41f1886f000e047c0ef82cb10fa20c4046801510e61dac02c881d0f9a21dc0fa8a8d07ae0e4c1c78517023601542c3801b0a4a06fc1bc84888037261c137817706ce05b4031801180b60042007c00300120b2c43e801510e6003c2744007910221fc00482cb10fa21c400d887309f6000c36388310e7200543b587eb0cea24a434884cd0e3e1a5440280610072112c438887d052e05843888465000d00264408025004621bc0468017002a0014001887f10e6016405f8877043200241914025804621c43f58880804700bc43b800310fe009434b802312962592017c88110e621bc046800503ea00bc0ef83d70a2e000c546838f076a005c012829510fe1a34342869900461b1c41880150ed6002402c858700aa1d14132826f11360f2a017c88110fe009434b8695004621c406f8002804b000c00a887309d2003c011c00310fe008c43b80591101008e4408017000621fc00a8873000a21bc0fa808d10fa1dcc033807b10e213ec3b5882f099a19d438f81630d2a018430d8117027900860308871006a2204417802106ce15d410c84a70232110c262874f0cde10c43d2402181e2014418f805302a5007e2cb80590a2e030a00bc0030cfa21ea00ac0031102001400a802d10e20b8c43f805910ee21bc0128773011a0f1c033813508090056001867d10f5004e46880be800b001443e86531101003e43f86b30e8a116a003c3d30a51001643f80030da621cc165800f110201bc3b5882f0ffa0c540c585910b2a203443b8987000e077c002888910dd001627480bf042e0854437826f011a047c002894900d601cc02484b4800f21fc001888100de16442ca89870da60c5443b882f0ffa20340c5876b001e0b2c027887310e213ec25283f10fd6203c312823910de09bc04681f5028a074c44d800707960cec02a400f800619f443d400791021d3412f87b0800b06145234003800a000c441887f10e621bc04680070ee614440078881002621dc0c481f500ce09bc1da801510de0014003801310ee220c03381f51102003c43980030a2221fc3b987eb002e0724014816d031a01d4041803f0175005e3f584cd0c1a220c1da8067031221cc2888357008a136c2ed801f02ea14a40ce8695135a14dc298878114ea) (ReplayFast.packedGroup 5 0x18879000221d2001c329000a21d2000c00300010016002800190fe0004238802710f10006005804f0012003443d800100160f1c43c887301ca001a004c873001e009c004400f9106009c163400990e600244408873001a010443d4009828621da003c00700110036006802710f1003643f888110e60034013847110fa0a3c3a281b513f603d41d0400d910211c40008011002a0f1c43981af07421d145f7817f001603443078511065e18a439f87070012162c2c4822300261ce4509886f100207cc256813916222e6c20b8ae710ee30ac1e183bf0e8e16e43b1800d0f2214245408181111e05ac17f83b503ba0edc4548a5307a201a41fe853d0032005c5d88acf104201fc5168a5d0d9203a40d683610632300c34986ab0c2a003c63480d2803307ec004858b0b12062c43b8471000208e400589fb0376199410c87a7114603f445e8a9b034d005e000823900161d5c34487db082610cc13c8862802b21cc238860f004e00044d2839b10ee02e412b40138002004400983c710e2002c439800d1101004e4388013004e21cc00884710c1e0e6c43b89e30002269412b40138a7e21f2008c00b009e21fa004c12310f100160018879000a0024009887f000621cc008814310ed004e441858d0dba134a008c87f0022000c43c8873001220042888881083e1d8c49c89370d2a29d44d6860f0be9004600280150026000c43c887310de004443e86d7025d00460158289050e07a4178875d00220da400b4013800621cc00488711102003443f400990fe000c4398009058e220a004c00910ee000c439814310fd0026440800310f221cc43f80050dae04bc0018879073a00542dc887f10e600241bb8bb10db6284c21180050dae31e42888b9b15262c4443e8bef1806004c540825d0032000c43982c710fd006623881af0736216402e830f12720d8c3ac86290a6e1fec5298aa9030205bc29381308027000c43c887310fe002428887eb002616242c5898701750026004800310f221cc43f886f000a1b5c00a836505c6005c097887c802f00ac11c8289050e07a4366875d07860042004c881000621e4439887f0012001436b812e8013000c43c88730a2221c43f5860d099a1f4400a886f08ea15a402187c314062e6c1ce8b111526284c08284230a66294c1e8827b013630ac63c85b917de0ff46018459014a1fd44bd83610e42005c0048c0b115a1ad406b82bf18d20492004c87f03fa002200bc00310e60b1c43f400f81ae0384007401590f619e4002401180560d5401a823905120b2c143877b06e6218c3c282910516))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000800000000000006000000000000090044020000010400000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000800000000000006000000000000090044020000010400000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000800000000000006000000000000090044020000010400000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [46, 52, 77, 86, 90, 100, 103, 157, 158, 215, 235, 250] 0x400080000800000000000006000000000000090044020000010400000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xea1541a815)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcbd9031e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x102139) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1288a0)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b435865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12589a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12c828)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10e1d9)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720d419825) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123816)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6785f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdfdb836e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc4581300)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfadee25c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1422741081d)) (.fork (leaf 0x16a29451825) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d8aa)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x124818)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439865) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb7d68236)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xeedd63aa)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c728e3)) (.fork (leaf 0x10416f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcdd94242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd219c32863)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x103153) (leaf 0xdc5b124a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d88a)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x6704e)) (.fork (leaf 0x17a2844e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1151d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd55a3246)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5d64234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba372)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc658523e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfbdf03de)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235464859)) (.fork (leaf 0xe21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239471865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe95cb252)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdedb624c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a473869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac568ab)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d85d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc9d8c240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x108139) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb024a)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5b036)) (.fork (leaf 0x1422744d895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4d62234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b9370)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11f80e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12681c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744681d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf7de825a)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee1cc1b833)) (.fork (leaf 0x10d1a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd7da8248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12b8a6)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce394718c3)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac718ab)) (.fork (leaf 0x104a07) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfe5f525e)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220438841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xced96242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x6b056)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4346)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb6d66234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x10ea1b)) (.fork (leaf 0x1722844c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023846f8d1)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd259d338)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xea5cd252)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdf5b736c)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10a177) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12e82c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbbd702de)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf1ddc256)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c1380)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcad8e240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x107147) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104139) (leaf 0x1ba354668c5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0x109159) (leaf 0xe5dc4250)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdb5af24a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12c8a8)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d419815) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x123896)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb4561234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe05b924c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe7dc838e)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdd5b3364)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc157b2f4)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf75e725a)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x124898)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb8569236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b826)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0x10716f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf24e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de3b47586b)) (.fork (leaf 0x10317b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12f8ae)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043c841) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xce595242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d639c71863)) (.fork (leaf 0xf61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d239c728e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xea1cc32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x108153) (leaf 0xdc5b1360)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbf57723a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x6a054)) (.fork (leaf 0x1422744d81d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd5da4246)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb6565234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12789e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfc5f13e0)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21c434865) (leaf 0x131832))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b452825) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe9dcc252)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdf5b724c)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf15db256)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac578ab)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xca58d240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f725e)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x760d419823) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043e879) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10a139) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1161ef)) (.fork (leaf 0x10f18d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d80a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x5d03a)) (.fork (leaf 0x1422744d88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf45e1258)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0xf21d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5563234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe0dba24c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfbdf025c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1298a2)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12689c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf85e925a)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd85a9248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c71867)) (.fork (leaf 0xf21d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb956b236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5)) (.fork (leaf 0x13e2744d88b) (leaf 0x149862))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xf05d9256)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1021c437831) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x10817b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120890)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf625e)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcf597242)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ea3cc728e3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe75c738c)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc05792f0)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x72064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11b806)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x110a1f)) (.fork (leaf 0x1b22844c889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x202384688a1)) (.fork (leaf 0x10116f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1161e9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758730c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd2d9e33a)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xeadce252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb824c)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e8ac)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 9 7 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xde19c27847)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12581a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbc5712e0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4e01c)) (.fork (leaf 0x1b62744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf25dd256)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639471863)) (.fork (leaf 0x1e61ec3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x128820)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629c51883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xffdf825e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x271a1f5c49d13a50f8e399878287c3273c1e783d700de100412241fd8fea07f43fc43c9938a266c36a43c792f625721e2c1ff053d0efe14f8a3705310ef63fd8a890ff1075e0eb89c2875f26fc04182ab01b10e4e446888f04850e463d887ab048d0e36426885713bd0e0640183808707088c3ef8381900e091a1b8c103020a09121a7c99b13990d363d189c88447272c3ed82230fbd0d261a2834304810cf6125836506ae01c219cce631ce50b0e1618cb8864b0b0c65b4323858632d2190c2c319650c7e1618cb084e709cc5e6431784e62f2a18ac27317910c4e1398bc6862309cc5e2415782ae2efa187c15717790c360ab8bba8617055c5dc430982ae2eda0acc15917410c1e0ac8b9e860b05645ce430382b22e6a180c15917310be60058b9085ef0acc59d42e985662ce2173c2b3166d0b961598b3485c7059458c42a385462c22170c2a3160d0a9e1538afa85770a9c57c428595d60aec1428adc85bf0aec56c42dd937a1d6a16dc9bd0ab10b664dc8544828326dc0a042d790aa208a16acccb199a0b363ac89cc858732b40008cae855b1b8437186e50dce091c3dd87bf13bd074e0e989c2805303d401480fa852724c449789c300a62722145c07900e10a1e448889304850a0e5888b13010f162c04389ca82b32e541268b9682af2ecc5da815582aa18b431789c502b227420aac9c302aa055c4e2863113a109f65e78bd1030b06144e04273978209445e140bf817e271a077cb8116fe2d545088b5681c7038c5b5400b80162dec5b5826d00160a241598b7b01de2cac59d8b4d00160acc0b28b7b01de2df45b18b6516aa2d5c5a48b3905862ca2136cb3f141e2d02077cb6b16422814591400b859a03bc1598b3d05122cbc1568b1f05462c3c13e827305060a1c145826d001639c47378a9e8017002c556426d84da2aea145c28b15890a1e1438ad285070a0c571427384e62bca13ec293160103be159828902ca0a8c1538b5116a62cfc5a08b3b16562cb45908b1b16122bec077828504fa2b6c56e8ad71596059c56440ef95d603bc57242cd85660a240b28b6716d22d545ab82bf169a2cec59682c396322c444ff8b12857f2d5c5aa8b3f14162d0215dc2bb158e092456442bb84fa2b2a159cb31049e2cca144c165055a2c720b2c2b305760a24142827d15da2bbc5738adb15ba2b5c565816515910aee1538afc85670a8c58542ad855a0a9c1498afe855b0a8c58642a795ea000c57b42a39606092c582429384e60a245784273850609cc5704283850e0a0c568428785160a1c561428b85160a4c7378e6d15390a4e0058aaa851709b455c428984e60a1456f4273850609cc5674283850e0a0c5604287850e0a247368e6b15350a260058aa8850f09b455b428584e609f45664273850609cc55f428385060a147358e6915310a160058aa6850709b455a427d84e62af413e82831cce399454a428380162a8a13ec26d156109ce139827d1cd2399c54b427d80162a92139cab304db26ec557400b936e2a82004c00914ae002a133c00914aa002a12dc00914a6002a12cc00914a2002a12ac009148e002a003c0091476002a002c00513de001a128c00513da001a127c00513d6001a001c00513d2001a000c00113ce000a126c00113ca000a125c00113c6000a124c00113c2000a123c9bd1372276a122c9bb136e2762121c9b9137a275a120c9b71376275211fc94d001508b64a5800a845721b400542298ee2001a113c76f000d088e3b5800684431da400342198ece001a0fec765000d07ee395800283db1ca400141eb8e4a002a0f4c649000d079e322800683a3190c00341cb8c7a001a0e4c63b000d071e3028002838b180c00141c38c02000a0dbc5b1000d06d62d580068367169400341af8b46001a0d2c59f000d068e2ba8002831715cc00141758ade000a0b9c56b000d05c62b2800682df1584003416d8abe001a0b5c52d000505a6295800282cf14a400141658a4e000a0b1c0070a4a00120b0c0070a4600120afc0070a4200120aec0070a3e00120adc0070a3a00120a6c0070a3600120a3c0030a2e00020a1c0030a2a000209fc0030a260002095c0030a220002094c0030a1e0002091c0090a16002a08ec0090a12002a086c0090a0e002a080c503001103ce280800881e313fc00440ed89fa0022075c4f9001103a6270800881cf137c00440e588ee0022069c3170009034618a800481970c4c00240c986220012063c30f0009030e186800481530c2c00240a786120012052c3070009028e182800481430b9c000409f85ca000204ec2e10001026e16f800081330b74000409785ae002204ac2d50011024e0b98004812305c4002407382de0012037c16d000901b60b5800480d705a4002406982ca0012033c16100090196054800480c7029400240618146001202fc0a10009017604f800480b7026c002405981320012022c0970009010e0368000808301ac002403f80d2001201ec067000900d603280048063018c002402f80c20012016c05f000900ae02e80048053016c0024027805a0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x36e06d89be8067092401941d983b2270a18cc00506310f5e1eb89ce879b0f344e745e587a6273a1e8c3d1139d0f561ea89ce87e30fc44e843f987f227421fbc3f713a10fd61fa89d083ab07544e141c1838227020dec1bd138106e60dc89c0837f06fc4e045e3849a181a12bc25713890ca619489c88bc322bc4e745df9162273a2eec26713610cc619889c8864f0c9c4e445db8ff227322ebc7f5139916d600489b28aef256c4e9449b92ca274a206c96113a5101e4ae89d2877f126c4e943058536271a14ec29d138d0b9e1df89c6854f092c2bb426d880e10344ee403b80762702059c30501662e245c08b7f04da02cc5c480ef16fe2e045c585ed16d62dbc5ad82a7167e02fc5a0426d821626fa059c5b505ce2dac13685d70b6a02cc1538b5d16860b942b7828305c20aec2bc82df15aa27cc56b45d78b6a26fc5ab8b5b01660a9a136cb5516b609b415340b3967e02cc5a045d583fe0b1c150450d9ade14346b841bb837627022e6c31b063a090221ec43d139d0e961d282408b9324c447f45798af22ba2173c2e716e512362468e368b8b123471a45b585ce2dd2141c283162915be2b78b248b631a1c4e145af9c22384c2d4846513a116b611a8a1b047116ae230845113b916a670889331c25169e09c8093046d169662a86e918ad168e6b788091ae1168662a86ef18ad167e41f88248b3b1a8c0fb82470b2b0014122458d99260b44648458b98c6319462a8c57189228e4620452f9a3a1ecc68f44798daa27120edc1db13850fce4b9896d13bd0dee4e9847913be25b44b0432d900a20044ef42f9938e060c154829c85a30b444e342e9938e0abc14b42e3843e087412042bf938618ac28e42b383060a5a144c37b1012272a139c32d139105961f989d082b3092429741578cb61964121413d827a2702071c9130f150386489887f0ab1030668e83411a3d002e2c5858d04e6055c1518bb102b20ba4171800b02ca0a241598b9116fe2e4c59f82bf01c22d0459f8b8116fe2c4458980c10b8a26fa070cb19165a038c59f8b7f01c22c82071cb3b16522ce45a78b6301c62dda171c2e316920be40778b5e85d30be407782e916c62de40058b928b1b09f45ed458b97da2f7a183c27d17b10a8e183858b05ce2de415182e916c9162e5c782e716e62dac5c68b8114262dfa173c2a316c22d7c15f82a7850a2d12151c28505c62d2a142c2e70b16163415182a70af20a122c6c283162d162e2b78b268af32b9402a8ae68aeb327c0038ca08ae733640028cda8a1f36842878d9e8963381c48e8e08891b123471984b51c6112364e7848d1c6612c4718448d891a274a2b8ce5304ce395217bce5b00123972174c2e3169e0bdc2b7828916550b8e174857105060b8a2b8c56f16510a0e5888283137e0214589427d84fa271a16ac9cd0ae2333466582d505fe27422b8c9c919961d5c66641d79386078c02381d68adf2c840478b228adb2dfc5c085f70bea091a2b5cd171a5634b468e8d1f1a22290c6834569907e14cc3c1456792ca274a2b2c24f0489158e37286e3072115863f089ca8abf07e44ee455d92b6274a2acc90114f62422258c4b10aaf12d44e7449f893e274a1fdc04907f515464e98997110a256a2a5c87b10fa090a0c2c185138d12d64bc84b513a515264ba887312c91516500823684c7097c09a8238840712ec131823480af080c038405580ae01544e14543939e11141d183ce8a7f273c1cd83d10a7b100420182448a7702d405b824087730eec1dc82408a731ee43e182468a6f272c39f883512ea14b229ac9cb0fbe2a143f0453183ca19dc4e1452d8fb6272a295c8ab139d098613082448a53020c06a45279bce23546f445259032207412345239396091c2bd83810fc10e7e47f85230a4a0e7c47f452591fe222c4e8452390fe273a290c23313f608da28fc1370899147634289c28a37273c201813707a914664e382cb0a2f05dc1df4223937e000c01c824701ba035c4fe822280af015c2ab89c88a2b17e42fd89de8a2716e441745118b762092246ce311c6612344be89ca8a1f216c4e6450d902a203c123450b8fee2732284c889110e090a195c32b1391141e6058c208a0b31541328c568a071ccc3f045018e72091a27fc7e3139511063aa893d088111e64c78478852f0a5c4e344fd9386077450f81d684b3386c12c8e1c88ab20fc22a44f99bce37a447088e3048d138e12387390fc50ef64e688590779138650180f889bf34fc6aa44dd9346273226dcdab04aa36b2254ce3d0951136616580f889a7291425044cf8dbe271212dc25b1c8d12a612d8e44883f0e6420f4299938e0a64518829485eb0bd43a189ce892f16d42bb441f93a6134420f448193461202249cde7080a37a2246ce31098a38ca245c7a714be1e9212dce4104b6390a244c62b1185121622b89d089070e4c4ad44818c561b5223cc99513bd11de36186c10485117e442890888b7271c10b829483bb07744e14459938a1b7c54086d688ab16e442f882688a7082c14b444f8d860e4a166c2cd13a111361e98a3d07a9107e4e98205083d11063cf89c8887b1cfc4ba88aa88670a644e343838706272a20fc4af09410a5614a89c688371b0c2dd857688232154416440b9272240a1fdc9c9065e28fc195432f865e2722047c08f138a16744e6429f938e0b2c14f43ed853e)) (q (ReplayFast.packedGroup 6 0x1aae39f81718f0605c43c544e393960e0c1c0858709c517a61c082470e7218022f3c9d30416155e25983be898f197417489c0847f131c2ab422d845a08fc48141bd921e2422093c9c1037a285c0e04125824e04944ee458f8b1e17a42f346a98a6605620bfc17f04811a9e1ce839b04811a6601b83b4876f22544e983b71116274234bc9cb0b0226244e5873f0d0d17864e785df0bc21cec30b82468d2b1cd430a44b5896a12b4206469391a2234c123438f871e0e5c1d689cf12ee101a294c087137d0e9625984b5080d0e8e1d183a4876b26fc15a85288423274c2598211093d0ece1da83b304811a460f081e304891316041836a896b12d426289ce8d1f274c4ba8879080d0e261c4884713951a3652d89bf0076210441a80d50106272a345c8811106090a344c8810e9e1852343c9cb106a14b2342c9bf01ba27f406b46839b8e3772322cdc71bb10c866dd8d97064118ee6b98d848c2335246b246079a92357a2cecd231a6d165e67b8d0c8aeb33dc68945738aea15ca2c6cc5b18e115e662d8c768ae30c44622456f985e31122adcc2f18950a2e1458c20863f2f8c5fe40b5816a2fda185cbe317ed0b8616a863b1a490b5616a858d1a1d0b5616a82e106160c7c66142d585aa33e2170c4f505c2184464444f589e2181c63944f1896215e462e44b1862215c46234311862215bc6184311851612c46114309800227243a887a70ef21cba145c27d0622303213ec0b506122fe2125c24b00260d2414540b5860209f45f24071849602d403c821500e1125e34f81ef0b3912362be824b0d7e165c24b4475935e156a239c9af0f8d11c64d6882087df11d4239414588ea05121e7c4f508e10a062788280850b0a1432242bb850a2dbc15d83ef170d0c061428301079e2dc212cc259091918f631e848c8c83096432046818c7a190233fcde51bed19f66f18df68cf737946fa46799bc637d233bcdc11ba519be6e08dd08cdb363c192466b9ada3602334cd6b1b01199e6b68d7e8ccb35ac6bf46639a7e355a330cd411aa9197e68c8d2e8caf346c69746559a3634c2329c3151a050b0e63e82c28ca331fc161464f98a6319a326cc5118cd192e6298c688c9330a461d400b80163062323c00b182d19165b78300850b19141428b468c8b2d0c5ae42f79c960bda18bce4905ed0c3e7258e4e860f392472740b38166300216fc0b317fd002e059800b18050a8e16f8be6816719141838317061e02cc1518bae8c8b0b7c5f5464385be2fa217bce4d05ed096e71f825a891b38bc24646419c5a12322e2ce2b0b8918fe71485c484b3381412c463d9c0609621d8ce010761143e6ff83b0874f37ec1d343259b3a0c92191cd9b0645136e6cc84db0a1e369226dc4db1b6118ee685858d85aa33d218accc906290c4e6638312861b3314186457399820c2a16ac31f0b1a15cc65f82d5199d15ce2b98cdc8b1b339c67442c3991e0b0a181cc8d06050b9664582e48aeb321c170431f8c220c7c2ba8c850b1a32522bac57519451846637860798b215e66218571985a15be60f84b198120c465fa830984fa2f82180cb85057509f61f7827d06220c245d38b83060109f613e8bd287df2db41e7cb4316b10a0e56b828286732b5414142f786720bdc2b88e5885ef0bdc730433986720f3c2b88e56879f0bdc72f425984b238642588e0e84b3096471143b18762385c2588e0c8763096471043a7874e38542588e0a874f096470f4325864a143c6d4432589b636d2191c3230a1e369a191c4db1b650c86190850f1b450c8626d8dae862b0c5419082d519ad0c862b98ce4862b339c678431386260c5416a8cd4862b15cc671431399ce33ba186c30d06260b5466943138ae63382186cce719d90c2e185830d05aa3342186c57319bd0c2e6738cea85870b0c185858d19390c2e2ba8caa86070c94181858d19350c0e2ba8ca885cb0c8c172858d19310b962ba8ca685c30c84170858d192d0b862ba8ca485bf0b7c18a80b317560c3216fc27d17ad0aee15d831306160c0c5d442bb84fa2f52141c2e50ade0a0c17082bb05be15e21c7c3b113a20e9c43b89ce849b0e3c4e488671399028604e89cf049a274404c80a1079e0fbc30881550c0d18e625784c712c1015e125808d00ad18de154813b046d04c64e3818305d104b6126839d026204b22a2c24b015a0234038426384be04d42a282628a3f273c201851e8a9315244e9414f849a06240a7812c801300244d944418882272220dc24b083518d64e382ab0789128e4128a6b10590a6e4e38297144e0a6a1e9c9cf018603441e9449d93a6128c51b849c89c3138407e41fd83fa2732226c44d139d122e24589c88157093c05544a18942274a24cc49913a518ce25189d28c630fbc4e8462f8dba2712316c6d91389189e36d89c48c471b5c4e2461d800e1c9a30dc68b1385186634689c286d70dac4e5461580021cba309c8c513a1183646689d08c17231c4e8460591862742301c8cb13a113ee3cf89c884cf099c27d40d981b226fa2ecc5d9137d16ce12785b28c031f844e545ff8ffa27322fec7dd13950bae00082ea8bf71f7c4e545f98f4e27222f9c7a1139117c61e789ce872b0934096436986d2272a1b6c36d13950dbe1b789ca86e70dcc4e5425584aa0e522f7c2510c9517ae125807081bb03744df40d581aa26fa06bc0d7137d) (q (ReplayFast.packedGroup 6 0x200641f88248ffb210441a836a8ff7090c1c987530c291fe616981d28fef03e402c80f48f7f03ec270808b009214f2113c78b02e2089a3d0c73f12261e2c3568227844e091a3abc9d30dda10320fbc9990aed07be6028c0703de07dc122474b907e209a3a2c23100da08d2378c10702122772375cdd70cf21a0412d8ddf1be2143c31f84a90f41120e031805d045d0eee0c081ba8773274c4cc84828423274c37583bb04220ee2375c9d309661284319820f069108461a4821085ff1d5c17f89c88d9b1dd4180467f89660daa2d4c841049a20b219cc5a906721d2a2d4c9cf0672378433f87bf0d990a2e2d48bf1137e1d145ab8bdf05150a8e2d48bf3138627045ef81e505462fec607466d86721bc2321c3390d9918f619c863c8b5f1bac33643218b5e1bac19043a786720e9a26dc6eb09b515ce2d4864289e31b9c2b9430d8dce0c32141c5a9050613c463b43138dce0c4a329c6e70ca51fd62d482a2816716a405942d58b521b9c14182d48ae316a41418570896316a414184b085c30a0c2d486e705c234da05ac2830b5202d227ac5a9050613d23f1c2830b5213c463847e18b520a0c145427d8b520a0c13e43018b520a0c18040ef8b520a0c07743118b520a0c1888c4a8c93002c324468186721a0212cc33904b1190619c864087630ce41d8450f8672143a33bc5af0ced19be2d7866e86471bac19143258dd6364419247df8b5e36f23eec5af1b7d1d0642485dc85eb1d0417a89ca8fb726fc082803901b90e560a883948fb3271c16386348fa710b448e89028fa3273c122853d05e60f42018c1bb006206fa0c4c189031a09023e7c42d123a240a376c6ed13991f364e582430e6614b22dbc5b70cb61aa23e5c193032a090237ec50518c51bee37e86fb048d036e06d89f101b117f62fe8a830bf51f2606382448edb20e43b647c798aa09ec62b43699396020c26183688a17164c285429b938e0aac14d47c3938a2664315862e8bdb2e042f68b7e8f7f37c46f985271bae376a3ddc9c7058e02c418247af907216f441247ad90f2126a3d5c855105d021e3a08365010e14b23d3c083010a14b23d2c8351049035e4df80d713f6036a3a3c4c30e8d1e8e6848d2d0f3f34443b4ccf319f51bbe6948cf30b2d191e12d863f09521e82311c62314fa11e220ac8d5082a274216fc9131211002e2d4864705be2fc4367879f00150b7e16f800a8d9f07945ee45af9b6e0edc6dc45a9974604f45d243398b5e27242d489d11c261b3c3b4428385061d144df854106711b9e37386ef13951bae6ca8d930dd6212c4df47a19ca20bda3cfc2a3016517a62f489ca8e07271c05882cb0e051e7605881810bc11e6e0c1843f88ae10fa3ccc9bf016e0abc01b80d48f2b270401b84450f2704ec0dd435b86b60d5406a478f91d623a4123478d870a0e1c4ee4781831e064448046c9938e02c43644777933222144b341598486055c2e1854f02b11dd65c0810b16fd086610c86028ee705d40b38242817302e4412473b8b82170c121470b906a1c2a295c52b13891786027803286cf21e44b3436186c20d9c06c4033806e00ca114c9cf048e178439d82290f151dc64e9899b08191dbe4e587410edb162429646e192261b823b5c7890f16150448e81ba8ed324e44e1476791fa15da3b2c9c7031e0b2c14c4763923a1e12175c2f105d51d864e489390aaa13ea110c78504421e0a175c2fd05d51d7e069837f0489086610c86048eb7271c15781830865024604882448eb30cdc1224071811a01c23a8c0790a8917fe2eb86d70bfe06cc123474b9bc219fc36687499be237cc2498dd51bb51d1e041871a8577376c6f6428598aa1bcc62b40ef850a03bc15d4745867200ec141474399f6344239ec9c102ee1cba39bcde711d637a2398c0d9005e03520f2cc0503ca301a397c9c1048a1a4401c81268da31b444e4434d93921ec41a6472d93a2059451f83f68e57090404c85f08e5337246ed47278dea091a392c07d0a791b864e7891d0e22270215fc6e1138505b64e182bf0c5605b2391cc050d46301a390cc490c3330ac61941e79386271430f861903ce133a38fc9c3138a187c31781e70c311c6e09d82308e1f2244387471598aa1bd462b45259ade14946b8471182760f520e4c627039211e22d8c9c3138a187c26781e70b6106d627f81b50a591c3e399861488cf119c4e1470d85820b3c365470b8e8205c210ac213042a0902383c2c108651c16103820904811c0e4e382af02ee10ca37fcc050d3e301a378c9d11bae124c33c8ddf1be21b32377ccbb05ea32f2376c99709ae2742375cd9307123652373ccbb0e8232f2365c3ff0d9510f64e788791226185c21e46e18c5624c415f816d82da186236ec6e10db9038e39f80e28dbf0b2c07a46dd8dce277a36dcd510db3359c6bd46d7939227343a585ff044e17e222dc2c708b50d361a689c88dab3734369cddf1be11b463aa892f0bf10a2614482448d9f38442338e128d9b1a04287825b0c7e0c1c25483168d931b244e346cb87fa2772364c2af0a311b1e3a7873510f61852362c6e5048d1ad637285b28d6730cc624434d8d662a1c4e4854d12720d32359c9c90a9a24e42f946b18eee122a2efc5870fc914ae37285930c4d074629581d10bbd0a564e38295144a0c12357c9c50c3e1b8c31741e983d2072c31746ad9226) (ReplayFast.packedGroup 6 0x270401c802b0371256e2a986a887c3273c12282f307c1255e4df81050da91aa62de86a8929f0b9462f8c74929b136c6e4433f8e760cfa1e2c9c705520f124a5c913139e082c1cc84af10c214f43704941928215da33bc9bf01ae037442087a68c6318ac46741518c62272a096c15102590b9633b82e489e319dc27843038cee0c0a328c6770ca10b0e33b82c285ab19dc16a42e18cee0b824a4c9cf098604ec1e68a490be1251e4e784ad07320f5a4a2c99b0d7615da4a1c9cb12f614b24a0ca7f093524fe0aa83f0927708fc24d48ef907e14444778824926b271c10582ab0f591b564df80390d09048649c81208cc333ec68b856b0caa34f43308d510cca359c0bc8d7b0cf222bc36a86428ad7345c2b543c7878e274a36fc0530dbd24ce09d82a90e0a01ec11845e390fa178a497c9cf0272100c1ea492d8b46356a30ccc630b16169430c492b898608c220ac23f12ee08c2209c413082a091238fc91d11360edc2f841e7938a079c533871e9253141462f49259b863722491c55309f5248641a882c923f37541ef8dd692371cec42748e59bce37a447188e49233347468f80c10eb11a1e4a98686922b05740b085e892230014123490d8552218212bc06304ad2416045888091fb20d425148fb8cba271c3d682a9138109ce4e4833113ee09ca479c6bd0d7e090a29ccd1d0a72347a478c9c908c6014c19348ef8b7a0a1a476c91d120123ae16382948eef1aec3bb47dd8b861f72474c9d310f2193a33bcc83056e3202059c6770166239c5fd40b38166304a473cc05180e2fcc5168bf091cb379c4098de888cf119c1e189c9125e274246ec23f12ea0dba0e1c1a30386090a46dc083056a08c446cca2f045d1e1e4e0803b056a0702346c7870d1a1e2a1d2c3a5098621e44e748d7910a07da418c835108220c4063836a8aaf21c44988913121502be4e983490aad02b60c380ae809b02b4026487f848a098404080ab90ee018443f80aa91ab359c6ef8d7b115e210a468cbf10615116e22d89c685ff1ccc30a42e38002051c171821513a60bfc4e248cd9386055c28e48cb89b623266bb8d790b46356c30341f583ea2732463c9d10c5624c430248c5810608c2461c237140208e2431c08104891f7642c88228f83315413b8c568983130413347ad938e0a5c506829c8c9f25d4337464b8c9e192c62a8c57189a310451c8c3e8dcf085c3dd466f93a6101c540849a829f04cc0a744d79a3a1f0468f4325864a135a186c3250cdd0b96172830c8cef02cc60a44d78fba19da18ac7dd1b9d0c4e18986e7062a3412242c3131a0111a61898cfe864736341914467878627444988469138511964e689a909ae27121e1c4651392250c23342b7856e27020f6c1ed090904a609f812910c90f061e083c310c507de4e9820d03ed1d5e4e382ab0e0a0c12262c9cb09861312004c93700111786268875685d71eb44e940af815e1782125c39b05d50136006824a8067013401948138846204a2fec5fd13950c7e2b9831e8aff15fc20dc5990835230641c85b9105103ee04580fa917f0b4416386238c46271245ec997093503de07e8a0d01ed22ee39f89130f0522e62888286916f25d44e948b18e7e26243f248af9b160c8a456c2870aed0ff64e7844907fa0f5a454c8a913a522ae43c8975093522a64bd88a58d761dc2307c6a705d609022f1c60f0bc516de44289d28a9f153c2db45dd930e177244fc287113325ec44bc6bb104122561d483ab0481223e05d80bd0481223607d89f501f916be2a5855882f316bc3374033815e05e401945278a4e2742445c86b01e62772441c27d0fc2141c0f28bf090df21bc4e685a31395220607d89f701fd21fe022805b04691f7e6bb84db8fbe361c26d44d980a61362030c06100ca08d243bc05d00c608d2437cd6f06fe35c2436cb81021e2dfa19fc85f104503ce68e833f1a3d03c607980f101f521ae68f8d1d06761ece29789c88c7734745218d1e867f1ecc19f89c8864318ec19045f39392217c2aa85f28217042c2fa89be8e5b27142c986f50afb189c539862c82972744201814b0e590a9e2dd857d0d720a9a433c17d0302090206dc0db137d2196498812182ae23fa08dc6cb0236048429e48638a7a2186118805f046d1d7e6b7875f1ae121764e28c3f0b4a216e6248c5e8d9b26fc5ab86cc9003143c36ac7dd0da91db66f8850e8ad715ac3d1471d8fee1a422dfc5bf10010b5e16b8a6908211bde4168a69104518c64bd876c80131c74004426184be09821d7c9bf01620eba1fbc63101520fda240c48113890f264e285990d860f22153c599054d168662a8c570b421bdc4ef4853820e042413683708b1731942c58c3f1891213e42c8822909707fc1014849849a208a423c2850e2a091a37dc83910490bfe35d83b8859b315437d8c5683eb0bfc16641f183e207d44ee40ad815a02bc1204813880a10844e8824511c2204a421c7dd1b9914de04185368827104c46a89d09077272c1798372906f020c042868681eb03d450380f69063210441a836e9043266c4b3437393960dcc4fe836c90370bcc122452980921382042c0850a51206602480fc8a07272c41a8502902f04cc11848138006091a408c7530c2912163448753090a2722220c85508811a564408694901f012407c480d938607644fa81da901704bc401c2b50461)))) (q (q (ReplayFast.packedGroup 6 0x10841eb426998aa315c166826b04d21652530c3151bbd297e3de858c949720e447f88250f5e16ec284466d8bca292c1e6446f96aa2f7c2378507000a19b23aec8e3102511c6238875c94bb271c05887d894b70b1c1e24a59908e240c48e839494af273c09d844b097e17c21ffc9cf09720ffc1e84a5593ae141462f4a53906a209208fc11f0235294616283c494930a1c523c15711fd291616083ec93f7240c42389fa94870b7c4fd8908947b0edc1cc82df139d0ce66bd8d4d115e358c19287df067128ee63c83028827379c2098de89473303c4f1484792062a3447f464f8e46211a279c3db124911be5aa89bf17be270428388830dfe15b2236c17d02590f6e1db83db0cde08fc1e6445f93a621e432743cf938e209405f82c705cd0e564e7839905c104be09783948503125c603427f9a4e279a0fbc9c713a6221447f81f702f60ba4086c0bf0f4903964e9899908ee157204bc0ed138e27444e9888513820ad423387a5017e1b4c22f88ff03ee273c48e817b027600c40df83ed053e1f640728097138611b44e2846f079e19bc4fa89990c560a04279823f0c0613bc31b83cd10c2169c210810d135609fa51ac835094528ce01d8782945f16ec37d4a2d9a9a358a515c9c701621f62330cd430cc128564fb8de8846708cc50a8234944f141c61a4a2591fe1c7e38f8902943f0b7c484891d0be11ef6283856e89af347468f84d70f7a277a50ec9d718be141c3e381ee94370e9c2e284a894331f1c48c4a1399fa34424b2cc7512ca279a508c56f1339283e69389e71a990cde68e83371a3d1bbe37789e6941725f400288469413209405f8518940f301460381ef049e1a7a4ebcc3513ad191e4218e270c8d275e61f885d1892275a502cd630fbd280e63a82e49403141c61a8c488c8f377c6f8850f0c8d27fe4e988f3078d045e08b89dc93fb12fc4ee46d390e20b7a27ac4f509e1190e33c88430da6190a4fdc91d05c127de210842304891c9606b89bf00721c9406d49f1886a115c4e489f113991e3e6f3878f1bd127c641a89f08c2f1cfc489861693eb25ec3bb49f38de222024f8c8551059175605882ab0ba927be41a882e93d333cc16a42e185c2273a459ca6509c5185e30b88b2935b165c2ce48218e66204221ac2f9104226fc21a84311269164635b86b904850ef60a689cd070216441de499f900e17f246bc925139d20864e989d105f226fc21a8431138e235c4e381ff138e0be44df84350862267c4e382f9137e2824410499f85560a5a46bc9c50556235c3d6482185f226fc21887ba8d1f31544d68c5685f30be44e0450b841607de0ff81f71389116e4cf89ce885f2734403850a85f310d4218842f139e0be44ba845b0df602fc2de86251042273222dc42f139e10d421889c50f4a02fc22d89e90d1d0be617c843112ba274a17cc9d30862271c50682f88c4b083414b82a9138d178e32c86250bc527b61d8864693d705e433c49db97be220a377cd0919fa344437742f9938e082c17c469f8d3e1a8c12346ed8dda134424d497d98aa26ac62b442f885e109421a843112fa276c492883913d602fc37d49eb93d222e420349e9938e08341548296924b04ec49247cd908a1f324edc9c7041610d421889c705521eb235ec6bd0d7e1f324d8c7530e1d20862bf82871041256e32d895a934f27444ed8242932b353c6b1497d93a626544be48e191c2091a4cac20b138d1c1e4e382a50e0d25f64e382a9086210d43d6463f8c7e12a2255c4a709562772415c5b910b220aa460c8591181249611f89750be119b64d389948cc334cc4d88660867326c418a83390cda2492441c9a712fa220a375c9b10dd50a2e4be89a70515190e4d886428b3b34cc2ce428392fa269c14146639a66198a26fcd3309bd15c64be89a70ae112c64be89a7096102d64be80b489eb25f44d384f48fc725f44d387e28fc325f44d387e084fb25f413e40ef92fa03ba283c9a70a0d0c464d3897d062119264d386488017269c0058c291879096e4d8825a895326c425449e79a6634ea4f2c9a7184d278e4d38c2493c334cc69e49db8a1218a4302463393a618cc51a83be8d8b1b8c36242e1827612bc2f840e98be203a42f242d5934e34cc4be82d50b3a18ec17046479362190432349d98a0a30fa3c7c413049e1e3a4ebcc61185615ba4eac415137b25d404189ca937722142e445798af20b924dcc91d120104ce099892a936f244c43c8900936b1cfc4b049b3827624aa31dcd070c7634224d8c9cd1362274471c89a51c7526c671c84651c7526be627858a935b1ba413589c4935709ec13b824482f719740bd89c29353272c41c85fa934f306c1068c1c8dfb27146208c4d0df9083610689c68f7334743dc8d1e933f0f5c50d85e4929b376c6bb894c8e2335ec38841879086377a0bfc18702fd08e61318238933b1634278423984c209140408238932b25f44e081ef10da220a4c7cc5504d2315a4c5c2c703060abc05884ed0541261e1d084af0bd926164be8b6b0eea09f2366c61504850c064be83010d9925f659f80bf168125e661a8c491251259669382e50e85258e41a84a2900311a468a4711915e20022f6c9cf088a1c42180c30101de17b45b54961939620d427f495f939e130c222813b12660e8c1ea495d938e0aa44e3820b056522e63d788b88777270401b83ba8057) (q (ReplayFast.packedGroup 6 0xce6688898704fe359c19c40f7886203da4accdc30c89254e6798474919718444654921886203da44fc85512411e9e3d382308dd330ac619855b14a912ae25589ce8cc310c407b45b1938226fc3ba8bdf16ae220c61587f517f60c0418586bd186a156c52a8a0319e633ea2c0c74f0e1d14ae6b48d7a83e730140f98c0688eb15d413f89e70a5e34242cb43d79bb629b21d3cded074d0f3e61584b1133a27643f142db906a2584140ca650c0103de4e680f71392215441a882c84472f7c4e0899d0fc61c540e1c281180903de4e38467012e270423189c314a602fc51e83cf012e118c4e38467147a294c05f89c3138203dc16389e081ef33cc6368bdf0fea02cc04b846317e22fec4e3883509462dac077830b0d7a30e416d89bf0eea0a2c61a8c4f0b1628ec234800b0c960c3c4e6882d10aa342468a865501da119c2728451147a03dc0e189c31382275c5018cfb0f4634443318222879f271416389e08447271c4df82af139e20d42338a3d14a602fc6c184e5146e168c6fc80ed13f604ec257865b0cba0ffc1e882e70de2247c16882c1111609fc330897b1336227c35d852b0d5e16042cc82230c4e14f4374807d04750b6e07689cd012e119c4e384e508c6114451e80f7038616945ef87f517e22fec41a84a316d603bc18586bd105a215452980bf1386168c4e082a7149616f444f8dd705b60b1c4f042db97be1fd4059800b1872192c6368cf3061e342461f8c4d18c628ec2348d150caa273c67989c7147a02fc41a8d8309ca31b46fc89c113f60aa4521813b095e19740ab88f507a20b9c399870d0f0621ac2e88d2b08de198c330897912c9070e52980bf1386271c4e082df108e278c16882c7038503de5ef87f50166002c04b846317e22fec4e3883509462dac077830b0d7a30e43258c6d19e60c3c4e6882d10aa34241268467147a294c05f89c308a2360c2728a370b4637e407689c1185627ec1548a4318661974627858b05ce0f3c51d82d10582271461f84691892345432a81c3139e0b8409d84af07fe08c41e889dd11160214200891f078234ac50e8003009204443318a0301ee33ec0478d1104fe19844cd88ef12b2254c0e489570705070e4e288f51386196c4e082a9106a20b442a84a314a602fc35683d70e7e21ec2a58783038628bc2cc8175137e28cc16c854708ea0b6c2d883810a6a12cc342835b0de2132424e49e3938e0b7c423887b0cba055c1738a2f055e26fa4f0c9fb0cba0f12330c9cf092637144c586610cce27aa097c17d025d24ce43382e686cf266c1b3469f980a1a7c60346618926389c340825b05ee18fc2878df11bbe210c4578d7b1ab2359a328c3490cc116ce12383810b65013600a800d1265004e00980150099053e1ce8207029d0c4e328831285870b0c18946538ca2194a187c2c30ca5096e12d830e860f096c183466393c2198a4c5c9e11aa5261e4f08d50816702cc4f2430398f60c0a35ecc1113c516362c689d285c729fc35e4201827e0b8a097c201025d248e10b898a922b058c48a46e79246272235bc6e7138d178e35b85e28283261c4e7413d827a050216dc05505b50b760fa82dc85070a0c4eb497992f2275a0e1c16b038516362598349093913c62c684f08e23359c3884a158a1229f2319c8950c6519b633689ce8a53041429449f38092044c07c407b9af635646b3405780f6015a3f1c7e309e126c650a8de68cc3356433042e598be15e2141ca6b12f107de6ac8d6281cb0a0c1724097936203940fb89c1012e1c0a4d8c9c101ca1b240fb40e5938e07dc07282c5138205dc52980bf078918ce25683490c6503964df89d1139a27144f989d31362274c44287a50b7a0392316c23f022d18a64e286290d6e18b250cc9e90b3a1f0450c4a09912a0efa4f9c9c103ee26fc42289c705522822368c8550da121fe13184b310fd27be2dd85bd04851f6642a86f6853b271c154820b053913e642c89ee83ef27444e084670fb207dc3ec84f913a222144e189cd14ba27020fbc09703ed1f664e189d1139a119c52589be89f3270427c89d11502221c1db89d31386273423389c7041602c415789fb14a605ec32d815703861f641f6818b150515363d8854d0f5122d60ab82e70b3222fa459c8b31229094e12989f289f326fc4e889c3139a119c525442f9bd213e445a842e95032a044e689c113a6270c52e89d08e3712bc38d4a5d9042271c05882af14a61724094886502f6070c0c58a5d05ce2a0e1688480950326fc4e189d1139a119c5254a7d9042090a2eec845122e177253cc89505c129de403860094eb141c2ad4a738ade281c28343bd82be0ef2384c9c7058e085c14a458d8ae214142c645dd8e121772538c8351059144e42c851294df216439d88289497294c3d78a4b0b76055c284882094db37b428783a6918f27444d18753110e231a311c9c51346166c38b862b0c451b6e4f086db115d0a8e15189e293cf34a44f344ab8d9612aa535ca5f18bd1d0648b87090e811d864e4885f0ec117161c885f2895712ac08b44a99702044c5bf43d790f20b7a1d3c259074e096c2e2830f09520bda08bc9cf07ae285c1e8411596fe045408b4a69848605a44664a6384a2246252fc5a5188115964898871120d154e2a985088847297c27844219bce37a427c842308421592494c867052d165649489c484d7) (ReplayFast.packedGroup 6 0x3944ec85788f2f0ec415d89591bdd1e4e36e87b7055902a605483288eb30d0417d83288e5f13441f547258a7a0bec1fc425f8272100c1e840ab84be02aa38fc13b10050fc64e9839307e10d061a087588e3320d4251441d811e220220bc417083a1bc2195c13904ee08ba052c32b014a0c9a0fac1f50f2e0c9a383c4df0cc90f5e4218d771bbe136c6f88dc907ad0cde0568240818309fc5068337018225f44ce40ab84c202ac12243f1932e157217bc9d312ea0bda051c0c901460fc2375c8ab13a51986037822e819b03343a242bb93a2375c24982ba8503138c1c0828084eb09e413a824484ab042412a46518292077a327c07d01b902ae03e80aa8c4f30cc42d8a028bb70e4c40845b582062412061c0a301860ca212fc25f027214822d9c40d1526101a2d8c10301f5167662f83028b171bcc48889aa8b0b29e44e740e9876e23fa04bc9f101d2161423180968b0b272444f89cc8ad711a44f545538b36189a2a2c9bf16ae261227bc01b0032007439744f39a56198a277c99d0b4a0f3a23cc3cf0ae216944ce446b8e7e0b821e1c9c1088a270415483c2886b1c7c47f400789ae001c44543ff8e7e1e0a1efc89b0f050f762a98120835f270c4e289d10c5605b423c81af0c5d0f6e4e3821f01760a520f4c6e5038506be0d781e8878704ec0df439f8e2a0ce63e381c285f32464127853885bf0c2c077830116d6153c5ab428b895e082c1df42238b36176a0cdc5850b65049642b89a10e3216d2076c405128d03a60748435012d03a607489d305be19844e089c713a6273c1cc84af0416045c1ee84a081d303a41e189c31382271c07689f105be24844e784af04160aa409d87ad0cba2892076c9bf078627144e080ed05f226fa076c8e9139e04ec09280ed123a23bc4844125907222e433740ed89e6273a074c3c3139a270c4e2819b01ee274c19c839f0d860ffc6c1819b01ee27144e089cd138e0ce44748dc50b4622a44e782af073e08343a38d43138603b4074885514e103a66368bf117be275c18587f517f61af461f8c2b186631243278a03016630dc626858b147612146848d150f46261c005864b06261954331866702f2272422889d30d8604ec2498df91c4a0f6c22d80e914ae24941ef81250cde1bac14388430fba1ebc4578b6b16ae35ec1458d69044628346a643ff923a0fbe48489030cb60a1a1cfcc6d187e2f7c3fa80b3033603dc4e289cd13820ce44548c2b186e31345f88bfb13ae0c2c35e8c330b1628ec4e18c490c9e280c242800b0c960c4c47489cf0276124c6e28df913a6266c71280ed0786360c2d185770aa218e41db811707fa295c1ff840109de049467984f7106a23f44778cfb07de10445b58b57051615ac68b846b1a12088c32a8a0d0b2e198c4c5866702f21bac42188af1af635a46a78a190b3a1ee4503433988ae272441a841085d325d446b419b939a2f7c3fa8bf117f6066c1e189c305d227c42a2891d1206197449a42e99382271c1578c6d0786360c4e685a317be1fd45f88bfb138630fc4e280b3001638943288df913ae23a4454830b139e371461586bd092604ec61b8c33189a192c624858b0c9e28ec5018313090a0ce410686c30e8e350c174885514e10ba64e48d0908c2345432a87a30cc6261c333817905d2197447f87d3073e221414380e914ae1bac3ee87af10862dac45780b10b6235ec14a8d111ad20b043c942e993820434174433998da30fc5ef87f5016627144e689c11386271c32888a9185630dc6268bf117f6275c18586bd1866162c51d8c490c9e280c242800b0c960c4c47489cf027637e4712899b0786360c2d185770aa218e41db811714ae0ffc200840319e620d405888ef144a33ec208865d1a2e2724684870706e2195423085ab11161c941c28d430671066e4e989f105be15146fc89d706161af40cd47939a9a222c13f4651933629340c180b10c4a10344ba89cf088a24920cdc9c1139e33cc63689c5187e2f7c3fa80b31872313430c8a3b08d2002c325830f138e285c4e983990926360c2d18793030205f40cd8c050a0e25e450186508f27271c05889d31382082c17446519c4e274c6e289cf095e082c1df83d1123e194210cc2b50f2507a6301821903d2091a52fc9c705521c143d6411396d6044a1ecc4450276130c1ec42f78d1619ba12dc25b05ed151616f89cf13e2025c1cc82e11381086e10d80850a89045608a8b80933f15e452f80e48b0f161c4cf4a63836a089c27f4a5d9aee0c8a142c2850ad929562428d148db734ac36d4a4f94c614e2525c21b0a891abe4e2861f0dc61aba2efc8070bbd290e53384ce947b161453b4113987e27146158bf117be2d54180830b137e044c4e14515970214545bf446f8b0a201c3f2411388de15bc0894a0d99fa33cc23a4317938e060c4ae8a0d05390b7e4f882de860f0c1c18b485d8c42184a357c4cf14ce1aba34ec85d14051a6e34d869d13bd287652783be8673356419c42238ade26743e382228227267414287c704462e045bf856d022600144be49fb81de0c2a4f5cd1513cb34ac4c349e39ab2181a4f0c08d0bd5193e52a8a1d18be141c002864e93af03bc180896596d623045ab43399a2a34ac331866506710b7e23380f713820b7c423817b126925862598083046904965c0812516fd0b7e23389bf14a616ec2de854b05bd))) (q (ReplayFast.packedGroup 6 0x1d920b7c16f09f51a8e6028c07130a1e3c4e086a303ca270a495c20d03fe1dc44e244e183a2298a01fc083125500b6016803f09c11fe64e984af0732081439744a58966241c1d684a48b2f09fc4f3863b0b2d08564e1805308c61fe2096c215025a0902101c083040528764cd84770aed015e05d80568de71bcc13289c493c308544f04a198caa33cc234456185ea1e0a2a9c99b0aa50ba64e585610bf60bd41744a1782ee0a7a42fc8850a15163e38b855510be163a508c6191475260e48987350f0524a615489288a0320fc288423785ea1402036c9c1026a01b411b48d991b215ba215c91d08561562366c7530d9924f64c1811e8dcf27243aa893d0dcd28364e882fb08020fd206dc24d0b521bdc06d4657895e0e6425046558caa195c31d8d1486170c0418547f99386054c3fc41b7836e089a2cac5951405234610589c68e3b03bc46841cd839a1c724b0cbfb147124ee041823512c224ea4fcc021004600744e784ad134114de04285368593265c4b342bd857a0b244ee445596d611545ab41f983f227024efc939108d275e6268c62937312a4505490b8b7e271c05889be89332364508414993a6085c24c411b82360522478cc05180e1a8435289de87cf08fc4de836a83a70f9c0e94631926218c20efc913121506fe2df80b1137d012e02581e303bd01b60368073037d234e4eb89d28bf3272417e88f082df05bc2fc41fd8b3621640fe460b93a2234c438860a8933274c268849886ef35bc1bb8d70884f0edc21389b893e308fc43049ed9392342448c865e811302244e94031827600c24c7c96d131a10321f1c84507c516ce11f84af0b6519ae712866a917b0e4c4eb45338a6622ea429c9d3110a22f2207c861012110264298409081e1bc221fc31d087d11364e784ad13ee09ac2268137048909ae4e782f304d50b36166899c8d1f210425142cd8d1e0b32413c73b104d111e1c384469213147c4f588e38042227a18bc9c709da0c5a365c9cf07321b2c1ea488784921c12166c5a5059a2714001898f04892176471885c8fff20d4537474d910e2082349c593100e1ffa240c9d113461d5430941db9386076c4fc81dc8563221c48442678562099a044c879011110ce42a8a7083cf0b44219416d938a270c2408593134618ac0f3816d048e1a4c3a688ce835f27144d181ae8bd7020c488408992ee101a03ac075011217aa4f5c51f07b1278e14389d293b720d41ff49d993a612b41cc872e892b2744268839902950fa6106849483a70fa40e949d7932e22f453f857693ab271c155870507d919ae6a6866a89b7136c4f18d78892b12542bb49b5810608c44ea84b30935269605f83ec8a0f271c2838a291455127e4e98a1d093d26864e7839907b1150641186f7105a02fc420889e87b3273c122853d07b114062a0878888d70bd423541a5939613fc0d28500933f0b4c02981de913f26fc1b8889f04891d1e15a87469107220c4e0446588ca27444d289cc91af141438a89c48c6f12bc1058636833705840a6815f033518e6257863913a5110622089c8900702cc3fa8bde85b326fc01d82d88fc3200c07242818502272a141c7e1050521d63f088d6818303044e445db828e176a30bc9890c2d204643a881090b7060c42d425f84be273a492ca3d1395161e2c389ca89a726d44e5449993a6134c24c457d8afa271237ac345124918be4e28a430c5d07d612681f48b171bd42c540ad863a02b23a0c9730e81047e08f8d6e917b22f44e94985803a00640f749278046007c0f741bd924e06f2464c23f12ee26f440542db85b6272a048c3d5012206fa198c879123d0c9e198802d064d21ce43988bc86472324191498384a214324bfc97f1306277a46cc9db138116ce2d989d28a87273c26189cf05e2150a307c885050e21e44e882490c1e273a260cded1c4a27b21fac9d107f228841fa4447888e13021ecc2f3022d0a2609d84c311b226ca0ebc397048a14f417983d8823f35c44378288812300c4048411b93860b2c0eb41198236047c08c853c92f30bc41e8495993820ad409d8219144606e23c9c793120524fe51181d492671a2c4e9492580f2292a335cd690cd605e433c868104b618fc2878df11bbe210c45781f71af9098e0ff82a904c5248612686f6923f244c2ac45c58b8a272207fc0ff01f22734047824d1336175a462c2ab0966082c4624911841612cc3a248118e6a2042142c479050a2672483c4ed138d24162d18d448e4b2744392824491af0a0c50148b98f8e07ba358c85508221d3c3588614915702143a2414993861a4412281491019227e03f80da866f173419b4543939e04ec2a1472f8e5e274a44dc73f0f6b244c3c1479395222402156c7930f6a0ab242dc17702f6270c49889068a2f271c15785168c3330cc37e8c4f0c3111be4e382af1265017e032805f06d90c460bb89c085070c042b98bfb147230d4188828301c909b6136893e877f274c2578399077d06ce422846e834b06940d985fc900712c44cf47e398821f8a3ddc0770e3d1ede5b5877501691e8e4e783970a7a17b23cac9c9065229041974223939a216411141ef83de2702289c83f0a251ba64e382090535086610c89c08bcf270415a87948af3274c27685e68a0f271c15581ff0f750f3e5ab89bf16d61dd41e740e5860215cc5fd8a390616141c3748c2b0962) (q (ReplayFast.packedGroup 6 0x1ca23eecd710db11a4e3ee82868cdb170453342c992f6221447982c887a71d5442a869286f31b244e0437586ea0de44ee42599b8a0962054c0c307a602a43364adf93ca199436c8add82f222bc565cdc5139e27446eb849315950a0668f814d0ef20a02471c01f11c52b6e00f80210a811946348865104890f5e3338d4d02f214ac3088679115e0f5a56ccd5911052b46333852b061a2b4233dc6810cf51db654b88e50ed92b5e54b825a8c8f19a46b18179159219e4457864684b3372412c46438cca1b640bc86428e932b0c6f88749060d2b2e42186468e93143c54b47118e2218fa12ccdc5139e2b2c3a4850f152e0c1c12c8ad58cfa210c2498dd495a7372456548838cd2358c0bc888315a319e44578681030e19ee12d8df10cf52b3e33c81870d0237c4183867b8a1e18fa322c6451bdd0c5618a867a959b0c546f04843908619ea565c8431bc12b266b48d7c8cd3359c33448839ace35f2326c8830c99002e005864c8c931924326464b9106192a563c00b0c952b16324864a8d03389434046419c4a190231fce250c7d2b0e71386809583389c3204a979c4e18fa366c6cd04850d9e35d836685c30b844e748bd888a2a5a33fc67f1395122624489d08de302ec45e426789ce099a2adc55b063f0c0418f45b1897a12dc3788360845309342d841d183a208a255fc4df0ccd1ea642a874f0f511b1e3638242957b053449e4a57938a30fc2d28a56957721b425489a0888715bc1724267888612f41c3826695730bd41e84a41801629022b5ccf31392341c297856a8f6f2d5c3db4a798eea2dac3db8a789557273c34b89cb0e7e262441a89130a961382211cc3f0845238667d86558caa23844c545f7970217dc5bf47b9987e2714377827f0f7211e40af8aaa956f244c5354047808e13f2557cd07139229545574ab598ae1bcc62a4ab3804600843d9414d829a056c29c416382c2058c29c4ab18032006c3d94aaf8a5e2792556c985127915d667989530aea262a555c86d149d190e4578e270c852aa63d989ac8da31b444e44aa7816a0a82552c97b0fc92a362cb8d4c8d9f2fec36742a198822a344e241bf837e0a823b7c9cb108a1dba4fec27f13151ee613f86ef0f7227f2551c7f915090d9e4bb836695432954548437d9ade0df46b8421f99f6087a546ca27151929d65138a74953f30cc52b4a9d84a21eca4fec56d08f1087e50b89fc843b087c10e85cc953721044164a99876e05ec21c88fe952f2474481417f938209040bf85e6952b247422285588c27273c29e86128d7b28e435e4721938a30fc35d872095272714620850508452a463cf89868c4f14143134a8d98921336282894e84af30ac53e408b938a022c12b44c9899a13244ee44b193a2115c258464f937e040c3274a8b8b46356c6b14a89925e0f8233fc0830cfd0ffe4df80dd09de00ec1ff4a879472289c35e886d03dd2a165118c2b0c31280e67d8a028a3b015428e425784ae22022ecc5b9109d160e4df810b0b0617623d5c83f0f552a0e67e85748cc3101408b416f939205bc4e642e1888a0b82244c9990911024e0498660950335bc6b8886f135a205452749198ade1ef443681c28e6b271c1f68a2906091a2639a86888f6724643d94a7f89e623843314a4d86022f7a51ccbf1149927f64f2898711c318ec688403193820aa401843e387c6090a415c83f10551af65ef831e897312e44fe4613939e0e5c22d444793a2184c22388e086030c0451c86bd11ce0c2a0b7c85502dd29f653a894f13c221462828a648d9f28e436780ee905f2144419882e94f31ef4367856e91b7130c46d451d80a6147253bca3b143129be4ba86fc8293274c276814894db249c17c4a6b8e7e20d43c54a6790aa208a532cc3f0f79298e4e28c410a0a295e624859c8f9b1f344e540ef81de28e435e88e713f5293651e8bfb0d7a2f7c4fd4a4b863e2f7a508c64914210b0e44189750c96288c1614a1d910625d432586fd0585261e6968986931734b44c546639a5a198a32acd2b131512162428654942f121468b446988d21952501c4691a2d0c0e630830293c331845014803900630da4d2c8031871002e401800a816702cc61b4975816630e2441c0b30015156e441855a8adf220c2b7431f910630d2180c301063d15ce180857281df03bc18f46b18d6227220d7c1af13a124a650e89d2825b219c09648bd801a27823f0c8bd13a5073e49489c6839b073c0e6428385061f82476c44511d9166e2cd89cc8b1f16e42c7492b841624aa439ca17138d217643989d28caf195c4e941fd83fa27321f3c97507cd111e42e89d085730ae422345db841a269209fc13f0bb525064a089d287d30edc1f44a43907e128a2f9c9c9127217ca508c64b14210b0e51d82c2942328441614a41938a3104282864c947b03bc2b94a25938a310428289d69447271461f85a513ad1f8e081807f01bd17fe10a89d0896327441cb8a0c825322140944453938e0aa422940cd89620332277c9bf071203620cec19f033a03720b7c16f0bfd083e04184b3041e202a066c4ef0fc503161b880c501992886049852093ef27dc1ea49e78732146a49fc93f012125e64bc89ce927f03242f845d780420064155826100fa07fc2d645b581620b1c2da42d3816214a210ac9c308c6054c10a82d300a624fa2cdc59b10b2175a27dc9c70162) (ReplayFast.packedGroup 6 0x137c1de8d590dde0962060c41f13a5021e0d789cf138626fc0608087139616fc47785591382072448e82f1072907264e789c7041612bc4e0804d039d021e4df883f139a06bc4e780c10732270c41489c7041620744cd810d14e223bc2ac89c1123a04ec154871b052a0e54235894b010a0b441b28087124a000c2f482e912aa1fac0e442d58e9a036a142cc2b135a2acc55887b312fa0b52060c9cd137e20a44e3899b139e270441f83ab138630ac5aa85730166293430c89c11866207461f8c4910522fc45ef830b0506192c18989cd137e144c0b0848516d620bc6fc82d70b4616046848a5503ae33cc67d8d1118da0c1c08980c10aea042c6a7852b050a35646b143ab9396130c02685bf11de20942bb85bd041a11dc00081ce82172fc408589c2875327945488ab3156225f44a741af939a20a440e89bf110627044e188c713a204a423b89c70416273c2578885133624c4315860302760aa431b876d10c208c4396875d010a0f5420d83ab0752055c44781af05a20c12441c829139a220c4e1481d937e27044e382c703fe2072441c9d1118e22140948928905f2fc44e18b5513822f7c1858882862b199c3ef8179062915b66158b55137e09fc060816311b215b44368a9c85ab21b416a4829938227144df89c703fe0b1c40ec5bf05291db648e8558877b30ac2e28a9316d60ef40e14769817e1bea183c9c1138e0aa442f89bb0cba16fc14b42599b8a273c4e58d43154235343348d6302f22b244578259030e1f7c33e8d6f1ae221bc561881d0eda0c1a1bfcc2b149a30cc5f889c313822f7c185837e8e2b0304417827e83af1da453f415d98562d5418587bd02ba26fa085c9ad15662ac40b18a0712fa27a45c08b7f10da042c5274161938630ac5b589c1187e2fc45aa8bdf0616220c5268c33189227144df82e502c21c542fb81d68673274c42a8839105202fc3844161938630ac5ef89c117e22d541858339149a30cc62482e50f8e0582441cbdf067112366158b55149a30cc61f8c4917e2270c24689be90a330ac5aa8a4d186631242b980b30c3226fc2ce830308e22362417cab302c629ca40fcab302c6281a40dc59d10a20c0a3e5cb6b14fa06ec5c08b7f10da042c0e14797945a0e9a3b8c94906ca26ca18acdc906291236246837e8dfb296c4e3448d816a253c238c5f713710a166e2847082bb0a140ae848c8577273c6e28493057519ee1a183450f9516062bf858112b6110e143892886732d544df83390f790cfe6f8833e850716743e3867a82c330ac5aa8a4d186631244df828302be058446b8442850730ac5268c3318922fc418589c30386246414144438ada110a141c28313720b9233dc59d06061c540e187bc8c67375c33e8ddb1be6190412d87970c7d17164e28505188230ac5aa89bf1526267419cc6ff0ade24640b0856c83af30ac5f889c305ca0ce4141406d83060aa4261844500da075a2d3c17d0c65075e0c182a9027600c443081d6854724a423b8a8f0545163e25485f71279129626484a4862b2b3418a867a837706ec5ef855a8a9f15b42b743df91420f7a293c4930a4d0ace4e382a9056506ee266837e804b273c26189c1088a04ec2a181830552013401881bb004a0e8c4af87050be2169c430881a89ef163c2e244718cce11c2260c5990af91236615899d13720332238c30d14ba2b3a16bc9c9137e0b5c4e6437f987e31244e2894f073e29f21bcc9d30416130c229804d030205f444a80ae85bb25144e942a393a6266c206422393a6266c20641fd934a1bf2044c9c7138205dc04482c5016218d206dc15713750226044837911a62732044c379138a022445489cc811312344e582a306f2274c4e286bb1382271c4e6899b098222444498089003e008403f877112da036c12789cb0446166c39d81fd06fe0b744178471103d036e05882cb00a60dc406d87f681130de44e984c1076e0a8c4e089cb138a1aec4e68089139e266c4e889c7055e13dc25a83d911de02c44ab44f788c6006c011805302ee0b2c32844c186f2271457489cc891b0de44e989c5091a273c1b389cc891b0a8c4e089cb13a2118c1bc89d3138a1aec4e382af02ee2734044899b15d221541db80b1096a23bc165805312ae2b6c22ac65100460f62151c2a306f2234c4e6433f90861302151c379138a0a8c45489cc854727141bc89d30546273c1b389cc808f078c02342c381de115418042a3939227044e5852f138e05dc15784f713a2124c1bc89d31a8a2f7c3fa8dd71a0e271435d81e518da2734044899b15d221546e283b71122224c15180b1096a2a6c4ba82c31446197c51d84df19e6360c16b833f0a8a242451384450d3a37e444140478596011a151cbdf054603bc1808b6b16ae12342a78286959f375c4e889cf1b8a124c56742bb9b9237c415d8641076218fc12d4ae993a6266c4a0400993260022441cd071ab2220c4e64ae796d61dd42ad4aaf930a047a469c9d3110a234a441ccfb155e344433488830e2305e46a6867904fe1a04558814d04b624f438844f98e7613e2452c8a513a51d2631f825a8a1f37e43a443a7830e37c428786670fbe05e46e483151bb60e9a1e9c9a307a52b764e889cf092637146eb86471ab6168c333852b15b92b96058829e95c737e42874a09895a28223a5c5b90e952b8617c8a0e8b87170c4114a679b86))))) (q (q (q (ReplayFast.packedGroup 6 0x944e3402d805a0fea012c9bf004a010e3a58859139900c64e18c2b0ae602cc5268619187e30cc62489c513822fc45ef830b05063424400837f19f6344438a8654804b02f404389cf05ae26fc4e0813b055200c44e984af04160e6438d8861004a1fe4163812f00861bdc2df824d07da0604433834905fa027c04d89cd139603dc29f87d9064d00964e689c301021974012803113a6273c25789c1017a033449c843314b2272c17882fe819b021c01889d3137e20fc01288250b7a02f44e080811ab227145b58c3f10a205845aa8573185602cc52686190c960c4c2428c6d022633f450b8a7f051e360c1548df91386033432a82d50b460de412c42d5939e274c0c0817d1ab20e64257813b092637144e58d45009a16346a688670c8e0b544bc42ff809a219a16ac3e51bad02064e689c516d630fc428816116aa15cc61580b3149a18643258313090a02f40188cf319f6285c53f8025010e26fc41f82d7138616fc4128c6d0b7a16ec08989530aea02046a680c108663512040c9d31b06273c1cc8df9092637140408df915ba1d3416a4081939602046ac876d0c8e14246eb42d58a122192018c03113990a5608683c484bb33ec36c8d11115e09fc51683148393197437e40c19a12058461f8bdf13822dac16b8c2b16aa044c0e4810b1a9d00c6012808717e22d545ef830b13820aa44e7813b16d637e405e84931b8a0b5c6158a4d186615cc0598619138626fc6c187d90b7e31b46848501124223bc04886f7142228ec3e585590eda286452a81d70062168c16a8dd7018207fc1ca8d4315420bfc16381ff0552273c09d84af09d21394247863710c21b8412e82950f7d0bfe5688d4d0dde17143378443047e0bfc11887e7010a140a060c9c3004a26fc28080bd1bf2360c3ec85bf0122273c4e088ef0eda00c416a8dd70b461564487891716aa15cc61580b3149a31b45088619147628646848c3317e22f7c18587cb14aa075c37b8857109a0aa45b584931b8a271461f81131336168467e86ef0caa0c6415489cf0276124c6e28c2b0416252c1ca80c11a860f5a18cc55d15a208346a683951a8500c663680871382273c2498dc505ae272c6a284c3009a252467982f505e2219c04086fd091e27140188443027e375a12ccb550ae630ac0598a4d1422186451d8a191a122dac6e2825914aa075c3328179159622bc36c8cf305d327145b58c3f10a23424400825905d1057617d831880632d542b98c2b0166293430c864b0ca627145b58c3f10a2286426f8d09100230cc62482590061043e61f89c516aa0c2c6a28d0916d630ac53e815d14aa2a44377866a806307241d4866a804b00944df85b9109e2732012c087145226fc4e085bf0dfa26fc05e80871452273c1cb89c1088a13b44e982d7004a272c01882a902762714087866f047e1e8c430820d069e1572012c9cf13821114514802501010e563b889ce817b270c04389d1017a274c27689c1137e0d9405e89d31386021c27689bf138a09ac4e64379945e14242e4865d0ed20b9a1b2c83f0b7e209437e85bd0b76197419cc5090b9109ae4e88931107e231c41285bd0b76142452340bd86ca27444e180bd139626fc4dd865b0cba19644e0826b138a0ce44e64365817a272c4e88087139e270c4df8907145202444428931086e10a4086885f0062270437e813b05522714315899906ca180c43089f686cb266411f85b3089e126a19cc57f0726208412140bd93860ce44e880871376270432e89bf04d6271405e848f06ca273205ec9c313a20ce444289bb0cba24c44e2862b1332180c4e082a9110a273c261876d10be02f21b2c8c713a2154436180da84d716fc37e40bd84d602f219cc08705ae26fc514883f086e10a401284a3010102462de859e8103270415489cf0276130c2f882f3012202f40408483051a08bc183c05b11010ba60e488e085c3050c36083b884b309644e241af835e090a14ec995074d03ee07d89f3048902f64e789c10276103a043c087017a274c18b89c08283273c1d089c105c205040648445027612bc10581830552103a14ac9cf0d960f54088853c821f28bc3d7828681f7043c07d4259891a27020e4ccfb019906be3a98488819b3424688856c817b021c4e789c1088a0b5c05e8397138e060c154879b0f5a0c7418d87048183261425489e8817b27444e08087138e060c154885f0f59021e4e78087018202f44e040c1810e273406689cb0b46350c5aa8d591bf2273c4e989c70416195c1df80c10732124c2b98c2b0166293430c8c6d147628442578dc513820dfc15484850f5a1c6c26f817d0302010c1208d83013633cc08b821f07ca375c32140cd819a021c4e789c1017b274c4e3820b095e0de402682a9017a1eb4504834310cd03364e689cb1386021c4e989c70416168c6a18dd513a22d542b98c2b0166293430c8c6d147628440d789cf095e37e46e28c3317e226fc4e08bdf02760aa4185886119e6360c460846916d61f2c26f8cfb043e356432189b111ca261425483d3019a34244a98258835f273c04389c5035e27044e382c713a61c2414e83db017a169a0d7cd431396273c04389c5018237544e88b550ae630ac0598a4d0c32192c6198a630626310462489d3040a141425789cd1bf22fc44e189bf13822f7c09d830b138e31b419c82a9129e360c6848a1910c2) (q (ReplayFast.packedGroup 6 0x19940bc8acb115e04bc36c40a9938e27144e186df00a60b2c28c808f0fee04fc4e181770596014c4e7839908c613f408d81ad034e02a209fc9d11346142450a813f0c5104be32a827f02c604ba0e6c74d02ae0ce209fc1bd0db904be5aa89bf0f7209fc5598a06822b2d5452689bf0d7a289c5c08b7f10da17d40e140ed81da0c5c4e040ed937e01d442288250e7e27044898569017e16ec2d780bb138501d64e3807501da060c4e040ed938201d44e384ed01da02fc22940ed937e20fc41240a182ae155a03ac0751399026e5b589cf063e21b42548115027600f203ac9c1137e20fc41285bb0b7a03b4143812f124216fc4e5825d139e12b44e381f701360b1c384848f090e07342ac876d027e07dc4df80ed013620fc41285bb0b7a0a1c0e6825d139e1db42df812f0e1212444e38487091e0b1c49089cb095a146c03a80a1137605ec37e40a1850e273c4e389cb0dfa05ec47f846710ce000412588f30142090a09fc9d104d6265c4dd893101b6022c0bd813f0ea60fb417a877f0c1a181415b8117089a188440980490b0603e203ac08d00ea00a41f0415382ee054a0e6c9bf0b7e02ec4e1409b937e03b437b8857109a1f64684883f104a16ec2de828703ee1d040978b6b1b0609746e289cf18da37e46a28cf316aa15cc4e28c3f0b4a1aec4cd88970c9a25b418781cd0ab209ac4878bdf09261b741f98515060215f4389831f12ea2a142c987eb0d5e1f0c52b869d0a7235646b88dd708d2026a0e6c9bf0b7e02ec4e1409b99f6087c36c84df013503b64e080ed137e16fc14a81cd04ba26fc2df80ed138e272c4e789d906860d1443386fc839b0d944e8415382a627e4231899f0dee09340e642958176270a076c9c118da07dc4e289bf107e20942dd85bd025e2dac2df8d83139609744e78df901da0a74135849313f2356419c80bb052a2f7a14ec9bf0b7e02ec4e142959a8a33cc61f8b550ae627142d2864d061e29344ba8a85147611a426f8bf11bae37144df830b150e1a7467d821f0192191c0bc8d4d159611d445786d91ade35c4437858f102a07ee0e1847881db31b46798c3f16aa15cc0fb89c50b4a193418789bf107e20942dd85bd025e2dac2df8d83139609744e784ad1b8a37e46a2829504d619640ab8399092627e45ef87d91ab20c046848975150a28ec23484df01762fc41858a870d3a33ec10f8d11019205e40768d0919e633ec6888b550ae60c044ba8a851476087c6e289bf11ea14240fd8dd7159605c432388af1a9a1b6455687b881db1db428d829d13461b343a9863105ea03b214ecdc516aa26fc6eb8acb0c8e22bc6a686d9155e1ee214ac9bf0b7e02ec4e1425d922626fc12e883f104a2404141c5bd0b76152a12ec913137e09744e1865b03a720fc0e9882484bb27044df85bf017509662938dc283ef009448989c1137e16fc41f80bb104a0c5c4e185bd03a716ec2d741c18c22136a066c1f7159103266ac8668817b22bc14e40a58de61c9a04fc84510f621f4299824281373444457827f0f2d016655882751115012e41f84108087154c4e2403d939e11242f883d5019210641224025937e00943ec89cc803f007c0118650804b00944e3402f939e14f412280c3022d00960178025137e270402189d2805f27340178025059600f44df89c90136118c4e082a902ee012c0218153138a266c2bf87a5010e176c2ae403d807a00944e989bf1382010e10585bf017500f6012803d02ee270201ec02f1b0626fc4228cf3004a272404d8463139e124c6848dc516aa15cc615808118da0c3c01e8d4311fa04345388091145e248447786df09b2014c16580590532010c4e4805308c6027c0668429139a07d430982f5138e18544e0892906221bf44e240439bf20bfc0118ab305f627b412c832909be032c4e08bdf1ade04ec15482950ed614644e28c3f01fa1ccc05e84431ab6029201ec02f137e211401289c90136118c4e788fd021a248447786df00a60b2c16b84d900b208341058a3105fe2704203802302761f5c12c876a805f26fc0178513139900be4e389bf004a272402189cf124216fc26c803d005e270409d810f855205dc0e040cd88761d9205dc0cd138d0296550825c8087029402189be814b00944e380a502ee2702052c9bf004a026c4e589c705062724490846300a6273c2df82d5076e0b2c3fb853d1b0602ec6fc8b550ae630ac0408cf318da0c3c2618d450926371416b81ff13822f7c09d81e50ca20c0407e82f3014a30cc50c83cd0856137c5f981d31bae043a17fc2cb00a6118c32889c085af16fc4e3829f0552270216ac9c900a60b2c3fb89cf0986118c4e0817708a902ee4e382cb139e053c4e4805309860e5c49080bb0eca1fdc2148a888177272405d888f0b9a17e2141c0250136272423189cb00a6271c14189c084b327243fb825885070b2c10589cf098604ec4fc82a902ee218432842598eb209120b0cab1157904be42c874a81fb30ac5b580ef186630fc62489c516aa15cc0598619137e167418184710add02f66158b6b01de30cc6248b55017a253c4f0800512fa12a42b740cd855221ca05ec0ef18662d544df8c49129e278455a854e813f271c2768764808b120c07e805b008a08ba04dc0251382271c15489d101361464439820d0aa2273204dc5bf137d021e14385bd0df50206059864a804b) (ReplayFast.packedGroup 6 0x6456d408183ee020200fc0fb139d006e00d801e83a307444e3410f821e2702116c4450ed9088e00c88e28427084c236400990d2002210ac0150de107de5268a4a83af219c52f4047808e270a0e9c937024905be4e689c910aa1b5c4e2816f048e1d3c2c8809a839f12cc0e78345093d07461528a44839730ac43687c7093106ce48981d282fb20fc412405780ae1bf40be834880af12cc3978057076506be51787af0b5d06b649c8157108d069e5298283123d054e6028c0703e6157a0a8c9d312d2263424d413f931e274a091c9d312f61aec111411b8fd235643ee4113940e11e2088c2f50c59042e37f84f7139103f641f84108117272449c885512b61eac2dd83ef050e29243a7808b0c2903262e680ec804b273c4f5853d123a158408b4007938e001c10589c7000e07fc01289bf138a03244e640ed888a0e5c3cd40c993a623bc57440c190f2247a012c0251399020612b81e5138101b62938a66805b274c0168576804b001c4e3820b13a607fc4e2899b004a0834025c9d310f215da003c007138100b6547840c800f26fc00389c900962732003c007139a271c0648183137e00b401280811b8603044e980910546051c40880ed13a201b44e540c1938a16fc37e4081937e271c0648183023600b44e380c9030626fc00389d3139a176441f84111a122dac0488d8318da33cc5aa85731856020418780250546051c408869501da16fc37b8dd70fce2f7c6a280bb0dfa35c407e80c1187e0ba40898d5908d203346b1810b09be22bc3ef86070cca0c940c38dc90221046e4e285bf0df90446190863281db024417b40c9937e00b4012800713a60cc44e185bf017501665598ab11116016425d88c3046604d443140bd95660162054c33113a500b64df883f005a272420889cc81171de4245402d805a26fc41f8824805b270409189c7137e16ec2de8007139a03b405487e113a2022c22284b1072e00b2045c0ed139a26fc2dd85bd000e274c2dc87e113a2124c6eb8b6b027e31b46798b550ae637e43a0812d050e2f7c48f8c410ab225041808dc5121e264c4c68a6f143a145451d831f08d231242ca8cfb142e29fc0888d830fb23424064402d8b72274c2dd85bd0fc22744490883f08220b1c05f812d050e10ec05e811b128200b428f846501160912088c941107e274c2c489ff02221c3a09fc123000e27344e088d30bfd04be1c981ae8247001c4e689c5024626fa096c9d3050e2ba2091c9d3054e0b7404882868237046c4e9411d8ae60c044ba831f135e28ec10f89e5103e21d208dc9cb02a21ccc4ff40c99ab2032208ac31f189103266a28cfb043e3444064871115b1044639987ed154903ee4e88dd7092619e415d40ed800e274c4e78879000e27344df89cf017b274c4bb84070122250447986950fde1bda054c9c7017e23aa04fc7df120a070204dc9c50b261b942be4007800e27244df89cd10aa1bda023c177008d01d62f182a712b61b1a003c9c100ea07dc4df8007139a024404d874d0591026e0fb89bf00ea1624422800712f6273404889c7013629c447780ed015217643d285bb021a1c24483809f1b8a37e444c8487058e022c620847f082234245b58d830b4631b46798b550ae627446eb8495042a124c3d98bdf060229bc50e8a3b13da20042798abb02a627e46ac827d17e207bc15084f119f6254c2ba89ad0db202f2076c5fd05c61fa44b3409b939a01d40fb800712f626fc4228589139e1cfc45881b3139e10f43d04007938e02a403a89bf139a03b427685bf145e1ebc00381cd0176270a003c9bf03ee01d405489cd1182271c07684ed14e228bc3d7809f022a09342df84e509d20b1c4e884950732001c25689d9068a0d5c1a1811707fa219c09687bf07da013c15287f7095604444d04007937e07dc03a89cd138e02a407684ed145e04544e884d1092a230453887af013e215c426824d0fb2342452985bf1bf2139427482c71b06168c6368cf316aa350c6ac812f1a8602a46e289bf03ee01d408a85dd1bf22dac2d1858919e62d542b98bdf060225d4325830f000e11f404d814d0bee197c18f84df135e199451d81791002046a04dccf316aa15cc18089750c960c3c4df88450b1224546a1811513a20e6410a84951b8a17746fc8b6b0b461b1409f898101362acc17c84d701f61a6c38087130c39026e32f84df0cca05e456588af0db227944008a3b135e0c7c04d813b03922e0428a811d02461b2c2e3822d0ec504fe4228589122a1b144d4876f0a5a138c40281170e661a6c30f8405048618242f740079a8627441cc8dc50b4633cc3978aa3047e129c51d89a908d2200440284df000e2b7a097c08b0a0a1ecc6208dc51a1231b42b9864d061e27b426f866502f22b2c45786d913ca200451d8a6f1499046e36d8aca813f21142c4891311621ab404f85af07021f9c3f482150c2e072c3054115908a273c4c4873f12261ab404f81b303a103b64df85bf0e1102a64e281f7015226fc03a89cd11de2262054c9bf00ea211441289c10152271c27680bf12b902a603a80a9137e211441240a980ea26fc5178d83187e2d542b981f7138a16943268cf318da0c3c2ee8df901da371405f85b90b7a2dac4e089cd0b461f645388d09049a213442b80a917be0c044ba8a85147611a440081cd01762fc418581150d3a33ec0eb8d111ab2))) (q (ReplayFast.packedGroup 6 0xc3c234877502b627444e989cd1bae015c2498d59026a37144e089f9055e0e644e1890b095a360c1708ab1029a058c31d893d140e09fc0bc8679056e096c54b82d7030e22bc36c8a9104ae351423c883514a62d5c2e88083041604ec0e7823b004a13a42728271017906b613789dc82b704d44e280891386273448f85e310f6056c42c873b1045056e0448cf3139a31b46eb80571ab204d44e1891f13820abc5f889c50b4a30fc005830f0bc621ec2278b57078a29345428a3b08d22284489890b13a6360c5b5877512ae110c4a78a03082613a42728bdf02b62d5c61f89c517e2270c3a18a831a1211e442a89df035a301c33985990d7219c407d81e9099d056e1fd815b04a21bfc49e857108f209fc16686d900da1f7c6b183650496351441a8433146634243278aa887f7113c5ab8913138a16941fd8d4519e630fc005830f08d227146c1821f05060d3c0668d6300da1f7c04f8d6f1ae221bc1bb837d0a1a2054527815308f226b468487b10d19104e4e8890b039d0fee41a889b0d5a294c1c0877311610d3e61f89c519e60d945078a6d08f108763a18d8304ae1b6403687df1ac6092c1b289ad1a8a106429c41359216015c4e989d107320fea076c4ed01da0874098405793a602244e189cf00ae05242768135042e05b62ab80b1098d052649886d2826b273402b89cf13a613b40b689c080af273c4e98089138627444858057139204d40a489df1382197415782c705cd04d64e68057139202bc6a2852f1a0e02244e1890b1bae370c4e78c6d19e6360c4e28c3f0b4a002c187865f13820abc09a834d00ea05645ab8a4d078a1dd44ab8a8508861e3c51d894f069d05664e4866d10aa1d842f185f30e9e209c3be8158826b242c4e089d309da2572057c855106a20b202bc90b015e27044e889d3042e0b1c37a846f0022015a057c0891386273c4e689c5015e247c2f1887b026a216439d8822826b31b44e28c3f015e02244e689cf1386178c48f887b089e2d5c1e28a4d150a28ec4e082af19e61694005830f08d2244c4858dd71b86360c5b5877512ae10f44a78a031ab204d46a288350e7e1ab420c843314661e3c68486850e86040c215413593a627344e88dd70112270c4858c3f138a169405789cf0bc6247c43d844f16ae33cc6368bf100160c3c1e28a4d150a28ec23489c116d61dd421e894f140635640e784e509d228dc15789571b06087c20981350e86342442a81ad13be166435c8bdf0cba03ec23c82e70386301c16886e50ce2133a09ac9d30eea273c4e185e3123e21ec2278b570966020c6eb8dc31b062fc45ef84790dfe1a8c09a82e088270a0c6e189cf15060d940668d6300da1f7c437893d08260534170442b949e0b8209ac2f9085604d4137823a839f274c105841f0686073a057c9d309da27441d680ae87f7274c27682ab0af2082c1fd444f93de05f20a4c9d3075a0522221cb6b087b04545ef442b85f202f44458135097608ea0b6c913055e21c442d816c883f274c259820b093d05b64e28089138624c4438862b1022268c05887ad080e079c106816c8837082c0984419931220d439f85de859b27f416682568223180408885fc881f27ec4b2830a832b29340ca8a38880f197445a44058e4622cc34f410b97e2270c5268a3912c22d5c0858b6a815f02bc4e943fd941e0b341b243fb8cf60a5a0cacb5710562daa057c935041606540c980ae87cb14ac5458ac887c327bc2cf42c393ca087c400894f1a120b0c3594363906a104210ac35506c60852164c9c70552060c3d6425995a60b2412c43db941e0bfe1d9899c85ab1b7438987c284b30b5433e82ff04b2096a174ca0709e9096631f82e91bda191412c8dc487af200c56343d3934a2b1a1e2ca4d13490efe18089a4877b05dc4e043b994ea133453289e083b301440ec43b395662ac44be43b18416243218cc8af14c20c6215dc6d9019a168c15d406d915e01b2151c729115e29840bc82a2875731044e285050c99066e37c819a874f1b641bc406d864a01b21d0c9c910aa1b9a1cfc4ad0732251c1f2849c872b1f7c171c84315a60b8a1c9c6d91ac622bc1abc7df06ad0ca633c88af06510de60bc88af05490ca60c382e3856e0b5c54b825a859337541648493067d0b864fe829d05c605e46a286790b460b82036c06d0652273a1b2ca8315190ca66e282f6852b025c194427d84fa24b414a42a5830e210c15242f795a62b5415b82f704b50a9615282d70e910bde54b82d705ee124c6ea8728859b2acc0b182cc838322bc0e08357830e1ca4151cded05450d3e400874305c50a8e33e82f705450c66192831885c727f4507831f019a0b8a15dcd45141d0a8e15d82a304b50c7e6ac8294863319f428743158b3a0e7c40d42e382f222bc171406d94c219f415b825b152e0b5c03682f6862319e4170c6d9056e22bc170825a860730ac0dd89c085c7061c42182e305ae2b5a170c18705ae2a5a095c9d302560b82180ca39147a1b3a17fcdf30c810bde6f98ae285d337cc1d842e39be22b0216bcdf115c50b566e58dda8593372434142bb9bf2286a15bcdf915850a966fc8680854737e431e429d89e619a214ac6630cd10a0e26f866884ff198c332427d8cc6199a12ec31f135d095e2cb898a8497165c6a741f7847e229c55c41bb83ee06ea097c12f13a108ce22189d281f7) (q (ReplayFast.packedGroup 6 0x26c4e082af13a202c403f8957138603044e784ad073227e442a8a9b00ea24241288403123a0e4408b82f50d1901fe4e48d090162002c4e286bb0112270c4e6899b0136015c06089cf095a27441cc89c1055e255c09b8d45106a1e9444c88911126056c05889cf095a0e64157807f0446040c06e8387070a0d7c08b870d05ce06740d085f082b7268429e89eb004a094408b891d0ee60bd41138aa4826f274400580891386015c0608c6d138204dc67989c50b4a30fc3ba8b570886253c3a189cd032a26945428a3b10020f4c18784690d76266c04d89cf092637146eb8d83043e0c7c0bc8bdf138a16940448c3f0eea110c4a7874301622dac25682af17e2270c2b8847907fa03340e089ad149e14e403f81030d5e082c09d823b05a20c1a0acc9c503a6266c35d874111de05f42e986f70b9615644b3884d121e0fcc36e87130c3a18bc33a867111fd04de15780b112ae273c256839913f23014493889f06e20e1c1c28685035206c40cc83d50e1a0b9a09ac14b0e4904564e884931bae087c55f8179054a22bc6ac86d8821703341bc407592ae150202bc50700ae27144e689d11382042c42788590b8602fc2e080750259042e22282af139a271404489c303a6002c1b3826713361aec25a838f016201d457488a511ee23bc4b98957121227ac42083850206104434289c9007628cc3c282f5055a045c2be870d083901d6276841a80af271400589cd06ce273a009c0af1a11002e005801300ae274c04489c3138201d404fc9310da60abc25680b1058e1bd435b82e708de13a4272865d1532000417885c9022e10d44448137033e113c342841706e101d649189d28017004c4e689c51346274c04489c3022a004c04489c3126233cc6368bf1138a169461f800b061e27343118b6b077e28e45428a3b08d202c43ba89a30c56274c02b84ad13820abc01e86d31b8a2f7c08580891386004c4e689d300ae270401e8bdf12621b4c157862301621dd45b589c50b4a30fc2568c6d19e601d45ab8443013e0abc058895716ae274c4fc8775095a31b45f88479180a249c0f981ef113e04ec0e7864f070e0e1427481b10d95027e4a78a83002602244e18931139a274c02b89c1007a1b4c6e28d8319e631b45f889c50b4a30fc005830f0c462dac1df8a39150a28ec2348d5901620abc2568075013e255c4e98399134618ac256874d080e1e4c48e890906be0d541cf409f9a8a087c141817912ae124c5ef809f0a5e21543aa82bb141e15344578d63127a0e5204fcdc51b0633cc636808917e227142d28c3f00160c3c4e189cd0026188c5b583bf14722a1451d846900ae356410f828302f20abc058895716ae274c4fc84930eea12b468481cf09d2139404f8c05124e07cc1b8889f0d0a0e140d881a90d95027e6798d830ae211e41fe80cd1ac622bc17187df1502027a085cdd504d6231c5ab8957080e110c3c980e9129e243c48b8a03021624744e18931134618ac6798bf10e862a0c68484790eaa1204391844d049e111c370410b9ab22d5c6c189c30216379c6f484211362237c15f82230e2621041c6882c822b272436885631382045409a85990d7215f209ac9c910aa0e84220893107ba142418482b0822b02c4276841a82170b845598bf113860b840a68163127a281c13f857102f20b341884075873224c436989a30c560a9c0be85bd0672142432c84070d9a1d4c17a8661119d00f605884ed0835004e4e9805713a2242c009821713b20d0c1a289c1058e11ba009c05713a2356424980891386242c6eb8c6d13a627346798d83138a30fc2d2800b061e004c4e48d070a5e02bc32f8d45026a0d3449c89c117be0abc3fa810b134a2a1451d856b050600f46798c6d01122fc44e285a5187e002c18780131a0e2724297865f1ab227340578d45138604d449c8bdf0fea042c4d28a85147615ac141880113820abc0e9834d10aa242c6eb89d3123e01d44ef815910f62d5c32e865b16d61644173877512ae0454168882d127a253c3578833107a08740b78479132223c201ecdc502f219e415b825b152e04ec0e782d709d213940c388af0db20ddc1be893d007207c40dc81270cba22f2009ccf318da02245f889c50b4a30fc02b89d113a6242c25689cd1b0604d40ad89c1055e27e400988590e9629c45ab8d45149a00f4468894f010604ec0e7823b09d2255c13a8bdf061628046028c07124e07cc0fc878d113d00f663689c50b4a30fc005830f16ae0f145268a85147611a44e889d3055e37146ac83990926242c6eb84ad043e0a0c0bc8679056e096c54b82d7030e22bc36c886f06ee0df44ab8083041604ec0e7823b0fa200f427484e50359004e0ad89d113a602246368057138227e415789c50b4a30fc4e1890b095a2fc45b5877514722f7c4fd81e911a2253c5008443180a301c0f98a0703de2d5c041813b039e08ec0fc805b04f2019441f817d0ba213a4272801302a61e34110838b04aa1f8c48e833b006e08dc2c241e981122fc45b58bdf19e631b44e285a5187e002c18783bf14722a1451d84690eea056c4e889d3139a375c02b84931ab204d46e289c113f2360c0f487431506342442a80af1a8a087c14181790cf20adc12d8a9705ae061c45786d910de07bc23c86f716ad07a6636808917e22dac1df8a39150a28ec6798a0317be27142d28c3f0016) (ReplayFast.packedGroup 6 0x350c6c189c5187e2a142d2862b134627d451d8407100211a447f87931112245c2278b57023a110c55f894f02f201d437f804280eb272c41a84a316d6168c6a18d8308f20d9429588af05ee1f7c6ac8d6280e321d43a18a0f0a5622bc17b87df1ab2358a02bc9cb00871c8c478898109c500a60148923138100a627680250012272c05789c90112270c4e2862b134602c44e082af0086060c056875b0262079c45f8201126216645388a53119a1fc40b489a6804b00244e580af1a1227242d18c6d1a8633cc6c1808917e2270c4e88dd7004a274c091897b138a29042c3830f005200244e58025024627144e989c1055e060c00489cb015e27244e8845712f629c447e87a5007a09342da839705a60b1c09a85db0bc100a60608a7111fa00f46e2819516d616d424981fd0eea293c51d865f1002279455f8179054a22bc295811b141e25043a188ef13822d5c0e18aa6804b274400489cb015e272463688350112015c01489d10012272c05789c91382009401e4029821a29c447e803d049a0e6401484d10b6a125416982c70e4a09144e08709092203dc17a82ef1286086c237402999e6272c0ca83d3061e23f43ba89a513a200f4249839916d629c412689c301823714086897b0b0e375c0578d091392168c41a8d431b06271461f8159150a169435d899b16ae28ec2218469129e087c55f817913822f7c03882510dc61abc2be82d1011e1fac440802905b6040c1b882f50a7a0bec04b8075022d01c66798743187e27144e585a31a862fc44e18539080a0d3c23c852b135a01c203ac47b07f101c6457861106ad015e4e88009139602bc4e48c6d106a02244e189c1055e010c538803d0172128c12688570732015c26885b505a60b1c35b8495026a14f412282e708ce28fc0b2865d02aa240c487891701ee0bd417782db08de0cb404680f500aa14740f5861a80af02244e180091396294c01e80711b8a33cc5f8819507a60c3c4d289d10926375c2d18d431b06271461f8a850b4a28ec2348bdf081e015c37f8a01129e087c55f81790cf20adc12d8a9705ae061c4578d590db1015e5f889cb17be103c0ca83d3061e26945428a3b08d227142d28c3f106a128c3ba8b6b14a6168c6a18d8300ae272c4e1843d14022d5c39184050b12172c1c085930d69015e4a7805680e3272c41a8697123e244c1ef81670b5d015e6eb821f157e05e433c82b704b62a5c16b8187115e356436c40438012272c05789c9004a00f64e789cb106a294c55581671135009605880ec8017273c222813b127e17b2004c9cd0012234c004800b0112270c01280c1139e270404f80250112270c0058009110a156448b89c1055e03044e784ad152a06f449889bb139a265c4e281590c5604943bb896d0162101c01e8957118e03ec4f389a0807b271435d884d05aa0e32012c03d1381002663689cd001633cc6c1808917e2270c4e88dd700ae03044e78dc5032a124c1e9830f0012015c4e082af0112273400589d1138603044e789f9073212b4021807f109e176442c80bf0b821a4c54a851b00e90026012884f0bb221642e1800911fa128c2e08b57025a0a1c6a28833107a15cc5378559128228ec5ef877b131a11a41858d1f11e20a84501821f021604843a14025811233cc4e6800b1bae27444e180c1139e124c4e0809b17e206541e9830f1b8a360c5b58a3d004a03f43a0808b02fa23bc37b85cb1a1216d416e85591282213442b8a6f17be243c4c687f30fd228ec4fd838d11e235646b8846910020a843a1827f02f20a94457811b152227f46a2819b149d0096058877516d6022467989cd0016375c4e889c30182273c24989c101360abc5f8819507a60c3c4d28dc51b062d5c4ab815b01122d5c4e082af0162255c5b58a3d19e627340058dd713a2270c06089cf0926026c1638775032a16d429e8025139e274435d899b15d212d41db83d913d6052c224844b09aa132c1294025988229bc2218a3b0b2a00943ba89cf17e2270c3a18a831a1224e45ef84f1124e072426180e907b1009608a8d45106a25ec3d2814d041a1afc2ed865d0302009421386a700f20854046875101aa0cf41ac819f0799009615780b112ae273c4e8813f139e274415780b112ae14f4109828702ce009425b84bd06b20d84038860f0212041c433809d026d04fe47f86ed027d05364ab89cf13a20f1c2f083b7026a052c1ec846108a216c208ac21f140606541e9830f08d227444e180c1139e124c6e28dd71b06042c0a6893d0229056e4e48d07069a14bc1b184110cbe09a46a28833107a2f7c12e8a3b0ad620040858743129e21d421e8c05180e310435286a10d76074c1bd413f88ce04d209bc5ab07e9026e0ca83d3061e26944e180c11b8a360c4e28c3f150a169435d899b03a622a457488a5147604fc04d8d451122224c477897308d2246c5ab8b6b0eea10f44a78a03043e056c09b810a82b72d5c5f889c30e862a0c684885501f62f7c0fd410b863e283c0854137938a14e426b87130d5d0486684855512721ea4090407f8182273c256839913f20abc05882c70dea1adc23784e909ca0bc408b811900fe022c49087be80ff100c4ab8075045214f2021c057139a002c04489c3138a1aec0e9807f109e128c38b85c1106620f402186930dba243c2ac407f8112270c4e6800b00ae05644e286bb1336)))) (q (q (ReplayFast.packedGroup 6 0x1a2c2b340259396001c041800913a206144e189c1055207cc6038c0503f21c8c0308025014601941c3838506a60d4442080b10822272406f8199018208d40c184570152001c04182a9001208d413c878d09d60aca054c1ef092e001417d80a501aa080c05440d5830606644e882a9138a03dc2c983ed0566116404a84eb04d901960c289c31396018401280a3000e020c00489d113820aa43918927130a03544e789b302760a24261820d045e2714098858b07d215dc2be83d9112622442cc8065048606241b440df9382249c4c28c05139e252409d822d036208bc1db83d91126224403183e10d0903564e58061004a03840c289c31382028c0cc8007010600241548c07180a1a84352887902a2035443c818513862704003810b0306028c0cc808300120aa46028985040602a42ea8437086202c406f81a9136a230c11c846507ee08f41f640d5938a04c433789b512de06a4058838d01a9038601281850182270a051c007001227444e08c050416083c4628747069206ac0cb89cf027e028c060402580c22614493811f000e0024615880307ae272c0418dd713a206144e189c10dfe30144e9820b041e23143a383490356065c6ac89cf1b860924351813f0146038417c8cf3185635144e1891f153621f443d885910aa06542278b6b1a1218645ab865318da00f451d802481c306cc3cc40a389da0eb421f4061800e00244e881851386270415489cb03e6301c60281f9031a03840c689cb000e020c00489d1030a270c4e082a903e6301c60281f90146082c25980c1021612941c28060814706340c289c30662001c28380a281c3274c20f820b096613b42728153070a132407083ea82a7272c259808300c319fc1b780c700c207ba054c9c10552301c60281f902a60af427581be814706344e280a3047e21e433740a3938a06340cc8185138627046038c050146272c0038083030a270c4e082a9001208d40c681f3180e30140fc806104f20dbc054878d09d602c415940a383de125c2c98331030a270c4e08c050552001c00489cb010608c40cb8723138a261411a858b101607cc60381f90216028c0cd83748147001c004823513a2272c1b78373070a0e2417684110a7627241f680f708ae025422c81550145066e27587ac833308340ff816f005906364e58007010600244e88185138627041548723124e26144e789b302760a24261820d041608bc4e289d30262162c2bb83e90afa224c44887d10b32090c02f81898492044a0c2c1e51381060642f89d282fb274c10681ff0aba05be09989c482cb06140a6415b89da13ac49489dd109627120acc835105905361558ae4827f04fc4e484331399052e01d89da827f001c00482ab139617ac04184b313922704107890b139a1f6442a8a9b105a1cc43cc8541069220c209bc36f0e6201843e4411180121eec433403d98560dfc282803c814b099405289c48203272c52787b3100e06d4300823f1155039e4e586010a6a11ac4e783c10221025604a80e70202277203fc2ab00fd04d64e988c910b904864e28505188230ac51e80b3144a0482028c9c700120aac04189110266014409a8745047e0baa09ac9c70012020c155820d00a22444099804a80a304d44e189c700120aac04189cf0272130c01f806b0126019c0288209139e130c4e183b7110a25e44e887050312118c0ec4051826e270c028818d0596077209bc70505e20f3448e813703b6064448041378596271a09ac9c700120aac0418911026603044e78139098600fc1178093041a07fc13b857d0aee04342cc89cc821b273c26183b7050e25e4443406780d2019c11740ed81da001a035c06b021904ce4cd89cc8263266c4e6412d923a0862093c705102e0902013c9cf000e27444e089590276009c353872a824b20fc277403593920124193832f08ce00d402089c1024e04ec32e87cf0371008e0108023003a0e941ec4123816618644eb88b912c104860778a9e823b001c4e784c302ee0aac4e886910e7a049c12f80370225046e01c81e3021d04564e7800713a22524089c0090e8e0bc438240d58dee2a6c06a410d80e608ba06fc109070a037a07ec9cb106a03f2085c4e70571041e103813281fb273c39f84e081f7193432585a5185602ca06cc07d0206036201ecbdf007903de168873481eb05ec4db406f80de2882076c009138d02fe00489c6813f284c04d409d954218ec4f2409b99e6095a04bc79f04fd023661f89c5141e2a3455981630225022e38383a681132afc2958179115e19e40c382b705ae2a5c12d408799e60d9203fc91d077501e614589d280eb05e41c940718e0e087c0bc86d9115e015e4e88dd709260a92021c0871072144201ec94f0eea156a012cd830cbe2a8414186d9004900a66c18abf0a5600960bc83288013273401288d3004a00244e580af1a1227242d18c6d106a350c6798d8301122fc44e18029029224c4538803d0e9a37140ca80b90946213442b89c117be26941e98b6b055e0c3c3ba80430b6a0b1c173865d137623fc3c98889089e2d5c12e8a3b100211a408e8abf02f2015c0af86ff149e01c202bc9171396168c6a18bf113860a0402b8070808700244e588350052128c3ba8cf318da02245f8819507a60c3c4e1802513820abc5b589a517be29c442b884d017205246e2874d007a24c40578d090b46) (q (ReplayFast.packedGroup 6 0x6f412d40098012001a0dec63f00062a5a086c10d13a504ce09989d28113000c04440f581ea274a014c003005106ee00181ce836b000c18c406d800601b20d9c003056d06c600182f6835f03044e940db81b6274a0d6c85f13a506ae34489d2825304a44e941a9936e274a0d2c33113a506861f489d281ff03fc4e9419f8662274a0cec9bb13a5066e3fd89d2833326f44e9419791de274a0c6c57f13a5062634a89d2830b11dc4e9417f9122274a0b7c6c113a505b636189d282d721e44e941659126274a0adca0f008f011c4e64131800e00244e782090f7504be4e782ef0a7d044626187d080eb375c03a410f9396350c13e83e511960a8a03ac9cd1ab2047c14e8074811b30ac0dd8743011a2f7a07ec9cf122603f2055c9c10d22043a052c2c50a2d023e00383bd0299011e6ac85a31409000e09880070006273c06089c3136e271c1058164800702fc00380031396271c1058747138100be4e0803912b1000e4e389c1000604ba00dc0ab187d000e1cc89cd015e2724538824d000e02fc155820b095e04ec38d83b10a6e006c41a80bf0416001c3a389cd05561c6c04289150a6e18dc09d8399015e2724538824d11fa02c425780030262001c05f82ab04161c6c29b80850e8e04ec1cc84af003a10044a581170ab20bd4343400381ce000c082804902220b4c05280f9011e2714168813308b215f430f89550705006e4e180470596014c2318177003600ba073c0bf076220d410582451296039c128825f0e160e02097c7a5000e02c4155820b13a2056c0b589c113a2056c00380bb02f6270c51582e70cb229ec4e289cd05a204bc31583c882b704c444280070b92270c0acc6c91381055614d89c282a70bd41e587a682a3001463540c390621044061836d0196029c3ca41378e8a04da098c131138d02fe05f80068263082c48382c91381046e30883228223041440c410b915a274a071c1771381037e08d89c081ab2fc416f89c2800b001c00289cc819300240be849b047e1c7a031c17d13e2126a005c5ad001608ba012c063090616b4005c23f041a1032002c005106a0092002c0d5000a274c012818513861c8c37f8381138203244e7813b001600241548c07180a1a8435280df10a624ac2fd84ff010a0bd42d681a50e721ccc1238a07014a15ec0ab80e3093626345388901122e0e32071c9cf13a210044e08c07180a0edc2f2891d07de102c23386750a622724506845881bf06144e1800513a600946038c050d421a944b8896b071a29c206ac00513a600940c289c3138203244e7813b00120aa4391898501061d1c46d84c3041a05f442f892b138a08bc4e887d512a2162c2be8599050e092405c811301bd032600289d30016061406089c2800b002c0128185138627041548c07180a1a9439189270192272441a80d511761cfc489803b0f1606bc0028025106a002c06a873f030a270c48f887d10f622ec6038c050d421a9437f8723126e27341c08a71104a21343b980e2800b211c32d82d914e202e42a3864f045611cc0f78341000a1f12071c97f0fc903861c088250ee614d206ac00b041600240c289c313820aa44e7813b0e3612bc03e81ef01c624c406a865d02220bbc21a40d5801206144e189c10552082c4e7871b00fa07bc00284af0e8e04ec0058025106a1bfc3918985126203546ea83990a7a252c08b80e10ab20bd432d85090a46273206ac00b030a270c00489c10552082c4e787230e3601f46038c05092e235c4c289b10e8e350c09d86ff0192272449382f9004a20d46798d0911ce149408582f501a9042e49889cf095e37146c1820b001230ac40183d7086a31b44b1830f16d6197c47d8a2b060230fc30c86b31476253c5508743141e0224442848f143d038e4e789d1073212bc0c289c31382261400482a904161c6c03e853d022e0bd439187470dfe009441a80d481c31e4c07486e081ab0aa410589cf0e36021430083811399032601280af1399004e41a80e302b21e4409f400b804a002c4e480af1399002e4e081830012009415480e1002608341058207041205f41db80a9081a273c11f813b001601f4241822f00b60324105888513a503264e880c905220a3447e88808027270418b89c1030600241548013004a03843754013939e04ec2f38013047e1eec43080d4802700940c289c30dfe249c17c8cf30146350c6e28d8313a6038447380091856200c1eb87230a4a2f7c4c2840d0936071c636830f0f4a28d40d18b6b0eea141c18089c5187e18643908a0b1476253c23482c3157e05e4009899d11b22d5c04885cf0f99004e6c183650a5622bc08487df1ac618446ad8013135904266e289d315a6221400f40e1804a03844e98185138627040048141021213b423286ff0e4602b410884d307022732084c9d309da082c232823f09420eb44e8892309ba2712070c1330a0e271206ac3a30015031e0b789d2804b0094003406591ba031c1f34025804a01944e540a9841606644e940a3810600244e082a9139e150c2618107009a05fa032c0830012270415489cd014606144e1893100ca1b4a051c9cf13660834105855080cb06144e18c07180a07e44e081f3055227340858811010621c428580650012155c32d8659089e05b41d7810902b50196438893100120e1c1c286d30aae20440b6865b02b5009601289cc80c3) (ReplayFast.packedGroup 6 0x2fc25782ab041602c441285d102ce000c27284e9007a193c011873f122620d4003891f0b5e22740ba88370cee054c3f2874502320dc4404809c807b270c04740038046273401b8c6d017e30ac41a80070162082c0e080af113620942e88b57149a06fc01e8d090b46356467986191476280c04b8743055600ec01984af1b060e642498003053601d44e181491bad02761a0815c80eb008c39f8913139a168c6ac800706b6350c04e86d9036a011c507810100fa21dc1ff403d804631b441a803d09462daa01ec00701620aac00280bf185627045ef80ef0a321c741dc4037806e009200dc007056a008c4e685a31ab212bc61587471a861c1c0bc81b3030e22bc36c83a913ca1acc5598ab1003500de01189cd015e342405f8c2b17e2200c0ca86191b8a33cc2d18d59095e360c0038399138e31b400282ab041628ec0df880113822f7c09d871b0e8e103c0428d4307721c1c04e874302f21b6445781b1008e283c5598ab101cd00be003877516d62fc405a89c3017e30ac4e08bdf15ce00dc017803d02a2039201bcc2b062a0482017c743000e02fc4e082b517be008c4e685a31ab230ac6c18469100200bc04b81790366061c45786d913fa03045598163076630fc17440338046272405789cc805f11a4501874304ae09fc01b40278496043a012c9c1000e1b244e380ed01a627040bb800701b6041c0be89cf029e082409d820d14562714099840d047e05940bf818119e630ac5ef87f50166192c636830f16d603bc30c8a3b08d20edc61f80b10e061dd406f82b50926360c41a8a7114a609344f78b570a8a15bc0408a03004a14f40fb802f1382045c4e7813b000e037c0bb8cf31b8a10ec013891d0f0628cc0b887870156282c0f08ab305e626746a18a8304ae0d9403a402f805e28cc01980ab025e1c12012c0ed00fa0094005805b1119036e4e388fd01a7272c0518022805f001c4e7891d0dc200bc29e40c1840a261c4fe8d4315662ac443f40b793fa073a03cc47909e22712038cd451ab20a0a036c9c51882189a01bc179006d017e615897d04c2108a028c2ab00f1012e12688590a51008e4e08051004602fc00389cb138e082c3a389cf00960ad448f887b10fa242c227895680a3008c00386c9138501364e389d1121606ea025c04d004602fc00389cb138e082c3a389cf010631b415a820f00a2247c485887b10fa113c5ab804b1082209439d8b6b0eea14640de4051800e1b244e1404d99e6008c003804d1a12014436489c2809b013401180bf000e272c4e3820b0e8e370c4e7805d18da0ad4041820f1856360c6a2874300be247c0a4890b10f621f46eb81c1139a3564227811f00962104412873b16d6146451c8619037e28ec383821f02f21b64457806d030e1f7c0d98d630e6e2b8202fc023000e1b244e14051804602fc00389cb138e082c3a389cf12260ad4041820f123e102c485887b038a273422788551536012a026c023138e04fa025c20b139612cc3cc8349026d00de46a81b28047271c4e68007006e00e40048023056a272c041804b00be273c09d84c302261d1c026812700a208342a8853f13a1017e00380b1056a06bc4e180a910e500de01b89cf015200dc4e781af1386023a028c05f045d00de01180071396020c02584c302261ff401b8051139210444e640379396001c004813b0986008c0258083009a0ad4093811306e60a244e28133006e13141c38385000208bc02f82450156270c060804d000e044c1b880b10daa140406d815713a2045421a86a711da24e41e8816513921c344f78a431092203a01bc74701a6031c0d089788047271c00389cb016e03d44e58071000e020c15a89cf00120a244e281330e8e083409d84c3045e01fc05b8037049203740038083056a273c0048289138a04cc3a3820d016e00dc2bb83b702ca16dc0bf89d107c2008c327811c81bb270c2ac83b702ca16dc0bf89e313a20f84412802301ba062c08289ab0af903d6420814c80e306bc4e180f5000e01c415a8133005a271c10680b710e501c651589c4809701c40e3804b041a06944e18007056a0a7c0bd81a8809701c40e381dd0096271407a81da83bb01c40d789c283b729444e3414d907e0532025c1330095031e3a38083056a083414480c7005901c64e389cf000e272c004874703fe2714099820d0986020c15581c7033215dc0d089d1032e008c03880370f321a141a8825f06e101c64e78007139600243a381ff187e2714099820d0aee065c5ab857301f6068467981c703322744636830f185602cc5268619147611a401182ab12ae25f4359894f1b06130c09d8dc51a8a044c12f83d11ab21d7c03841c7800e02c44e34051838e01444e241d9929e0b9463580050f7906b62d189cc826f04dc1b540638012018a0ccc20b03590606105818082fb082c0be405d855600242f5402393f2008c4e9402580ba0092047c08f138d0186099806113a5049e0048126814b02944e3414d8d3226fa032c19900ca274a06cc0d9137d020604081bc820f05344e340a38146001a060c0c113a50146003805113a501e600481068007000c03c41d380120ec20e7c2bb13990136004804c828300240a041c98012175a0e3c00904c5070e004863681f703ec1d541c1938e00246158802837f18645088a76837b2fc44e180b5060506ce33c81b305ae))) (q (ReplayFast.packedGroup 6 0x1c4e38017063a1e744e04017801e02bc4e44011938a04a42cd80fe801f001c4e380b10556272c041800f06e204944e08007139a10444e4800f06e2271c058882d049a128c26c8d0919e6004401d87428023001c4e68c3f138e00246158011082227240078371016220b412684a309b22dac51c86b31a8a34246368cf317e228f40918a3b10020ea401e80b3037e35640558d83115e0c9401180ad0556272c412801709ce28a427589c5025210a401680071386271c15589c50c5602e40cc89310232028c04580f7130629a2016c115009e00b44c1811f013a0f844ab404f800e271c05882ab001227140948dd7022a02a406380cf0f6a074402c8dc31146283c0c38de91ac625340894011800e273401189c701620144027800d0022270419b84111391013e4e3802300c2001c4e380b1009e2702030c70505922702028c0070556081c0c98296809f008c4e589c7138a04a40c185430c4a00b201dcbf118da271c0048c2b000a065425183b916d627ec5ef4017800e00ec2e88684801f001c4e389cb0106008c05882ab139a013c0078017040e064c02889d5052e041c4e780a7012a04ac4e0404f938e008c02781831381013e00389cd138e02c415589c5025202840278061048201944e040a1939e02a4016813f052e041c04589c3014e025440880a0812b001c4e489c70046139c05489cb055600244e2812913a20bec22b843b086e021c139893b01a20ccc19a809507f1029e4e689c5025200b404589c3021e04d2032c0070046272c4e38009018e150a030c0071396271c00484c304121eec4e0404f800e27344e580830046013c0038011049200344e689c71396020c01182ab138a04a4080834b028a018400380230bcd01864e780a9005a041c04580a51386018405f80e70d6202b409e404f814e001c12489c71396020c01189c5025202a40168107011602944e18061017e036c11f80650d62034c2d4804f0185029e4e784c305e620ec418836b0196029c20889c9063a013c2d4832e8283001c4e382ab138a04a439a813f0206116a09fc007138e0aac05483ec826f001c05884eb059e0a6209ac08702ae24e40ef41278c0e0c84093408980060222099c00302c904be00185b6825b000c0bf40c78006031a031c00300c5032600180c880cb000c032406180060182084c0030211042e001810a8257000c09a400b8006002a094c0030265010e001804313a5015e0018056824f000c12c412180060a9208ec003035d00b6001802c803f000c00f4119800604aa08bc0030465044e001833e821f000c0d5410380060682080c003068d03fe00180fe81eb000c0cf40ef8006066a076c00307e103a6001845e81cf000c20a89d281cb000c47440e18006065a06fc0030cdd0376001818c81b7000c0c440d3800607b44e940cf80060baa062c0030ecd0306001840c817f000c49940b98006154205bc0030a9102960018184813b000c0b7408b800605b2043c00302d501c600188b680bb000c2bb404d8e8620046ac808b0079000e003800313861b244e040338066272a01ecd59016d00de13e80708053033445740138f6e26fa001c9c1138e082c00184ed0591000e4e380070556082c04380bf0046006c01e89130296274405880030966013402e84e909ca02940d383b50d0a0d7c1ae8103018a102404e4003938e008c04380130046021c0d380070046021c489814b16ae34244e48d43003627440018dc3138e001c4e68023106a02c40e080871226276c3558dd70b460aac6798c6d017e30ac6c1891f094621ec43e8b6b149a02e432780370c3206fc0af8737149e00a205cc0e1139502de0e781610db102d661586b303b20ee462a8c57130a1c8c2c540ab87520a0a052c9c7027d022e61583b90e86027c17f80b6810f021c0a089c6810f273c4e080070006274400d86c9138501b603689cc810330ac46c80810e860f6c0434089804627346ac85a3011500a651d802880f7001c03e86390e3d01b62d1807a8097087c55f402f93fa09f2014c743141e2a84044401b92621b4c63689c7001200a4017820b000e02c40e08a25147602ac6848c2b014a273405a806d14aa29041898a19138a360c4e48023139e37140e480031baa29c44e0804b1362006a05ac0231472259452640a5805e00a44e28023000e271c41a89c101720292017c19d00522714003865d145500a60118029026616dc094855d02da07344e64029816a03046e280031baa07046368cf3138e00246158ac5061e008c4e6883500521d340ab89a3015634243158931000e073452380e91206209425187af123a27045ef816902ce2dac5ab87750d9211ac30d825d0f1200bc0b9842e81832734014893100461d340ab8564816b00a401189cf0e7e21c449885650cb2196c36689cc8053273401489310da500a667980070eea02d45f88dc5139e008c4d185a3028e050c0558d09139202fc0018c2b1baa12bc40189c7000a082c3ff819518da2dac30c81bf147620045388a53089e27045ef824d03462d5c1e781c302761d1c0de8a83013e074c6a18a8d005226c447282d30e5902d600381588157008c05789cc812f0a0c4968abe80eb008c5298007145e1744067812d07c500f655b8022806f1dd463681bd0d922702019cd4302b5000e4e38007004620d401b889b0076244c53589cd0066) (q (ReplayFast.packedGroup 6 0x23e409c832b0fa61094001880d09822732001c0030219003e4e28129047e130c06789ce801b001c4e380090016272c04180010556003411f81990e8900364e2812f01bd002e0038001138e00244e280e5139e04e4005812f0332037c11f852100de01cc034800d1386006c1e1842d08720f52006c007025e02c415582cb020e1cd40c8801b11fe119c14981d48017001c005820d13a200044e38009138a03944e78139055600341db839d07360e5c06f823f0e8a01dc120807f0ab2270c3c08106801b003411f80071b0627140728dc518da271c00480010f8230fc005820d0382275c51d8c2b0c920c4c6798469139e04e4155803f1a8623f406f804316ae2934359894f043e025c0bc8b6b0eea23644ce8365019a22bc0238108801b001c4e380090002002c1068835138a03944e78139055600fc4e8840304a21d1412f86e1010a0bd4385860107022732005c0070002271407289cf13a2100c4e38009027237146368d83187e30ac3e086490252030402e823f076e04b40998043125e07dc5ab8cf3123a15cc47e87a5106a0c3c0598a4d0f06275c35981670ee628ec4a7810b08d2280c0c5800b0afa270c5f98a79133a2a0c04d803702f201b44578057085213ea005c00704a2271c00482ab0656020c0db86008003003c000800b000e00044e380b1030202ec4e0400b938a03a44e88024800327040038011138a003c00680e9139e271c004813b1856200c4e1801b1b8a007c68489c901620aac0948c3f1b0631b400a800116ae29343598a85037e28ec0058007138e0024615880318da007c0078011138600540008b57149a06fc4e280e9139e04ec00d89d11a121dd409480210026350c3a381030221004e0d68ab318da271c0048c2b17e2200c5ab8a4d150a28ec6c189c501d2273c4e1801b13a2124c6eb8dc5187e33cc01e88fd100205e45b5801313ca04840408028801709144be807d01b2253c00580eb0d1e33cc52a874304e2016c5b5803b013e0dc400389d10926375c004888101e20a3405e89ad0e8e009a000c007138a03a44e789c70252010c3d780c900ba01dc04e80a50002219c03a4015800e2714007800d01d2273c4e389c3003e272405881050072012400a80831a86005c41c80431242128c11680f9051e086200bc007020a2ac400e8c6d1b0600444e2800f01d2273c4e1801b13a2124c6eb89c7001230ac5f888031b8a007c68480b10eea30fc5ab8cf301ae15cc526868f024606fc5b58013147606f404088010e86087c066802f061a22bc0904015800e271400780e9139e271c05882ab0252032402187da801b001c0078011003e00c400a800d19e634244e380b10eea002415589c50252005c48e891313822f7c6e2813b00fe00b44e18bf1003604546a1802b00fa31b40eb800100c6002c09988f504f6006410682250afa273427c8599008a045c02a86a91b06014200cc007138e0024015807d002a0aac0088017138204ec4e28129003e003403f81d7001609c44378cf3187e30ac0028bdf0fea00b45f889610d6602cc54287c70b3a03ec3298a19123a244c4e1801b022a350c636894f009634243a188010752000401080191b8a003c058830510c201ec16784bf014a02f406a8a0f00be03344d680328057001c00b89c7002a270409d807f001a075c003800d002a004400b89c7138204ec03f802d1386006c4e886a71226247402680070022005c01689c30036274400f89c905fa00544e389c1027624740078031055600e40158035037202640208294809b091429e82ef08b500c61268a70805b001c38189c0802f001c00b87031381005e00389c7001230ac5f888030022270c00d801519e6007c684800f0eea001461f89c518da360c47e80e516d637142ac801700862a140df8b57147606f4400874317be00c403c8037050a05e4125802900ad005600789c501ca273a006c007138e002403b8015001a33cc00f8d090022003c0588c2b138a360c47e80e5009a2dac63686e90eae07044e78dc514720b041678a85037e28ec400802d0e86013c43580f3097204c44e0402d91fa2dac51c89c501ca273c63689c7001230ac002802d0771013e4fe803702f2015c03688ae809b001c4e3801b03320552019c11b061a015a00fc00f015e2732008c007001e1dd400889c317e2007c5ef89c1139a31b441a8d8319e6271c4e281290822128c05b8d09139e37140518d4300a20374048804f01d9007e008800f138a03946c18c6d138e00246158bf1100600145ef87f512c22a1451d8cf3139a20d42088d091386271461f84a316d627ec05a87bd009a22bc3a18dd707ae0c3c23485a31ab2273c6e280a31a861c1c1868187003e011c019836500761eca028cd59138e002461583d7061e200c00287f512c22a1451d8469139a168c38389c5187e2dac4fd80b50f7a013418688af16ae0f3c0468285008e049a027c09d0116029439980ee807b20d467980970e0e27946ad880108223422016c00717e2271c4e2812911fa004c01689c08077001c4e3800900fa31b44e28129187e072c5ab89c1005b0384064401794721c645b54011801e004405789cc8023001c4e389c908ba02c40c782cb002e275418d800f00a600440038017138e063c05882cb13aa13ec09f89cf09ce04dc1b8841705de10a40a04011802207d45384017939a) (ReplayFast.packedGroup 3 0x189cb000202bc4e640018006272c00689c7001230ac0008bf1100631b400381bf0c3228ec00589c30036375c4e88d091b06000c4e58d43000a124c08e88fd1b8a2dac5ef89fb07722a84044400d939e01c404380fc800f000c4e58a4d06022d5c5b585b90df5000600389c70162001c00089c7058a038c31a400b800e141c00040038002271c00189c303fe023a001c0070002271c004808303fe0aac00189cf13662702001c0070002141c07a4001800e00044e3800905562714094800b1396008c041800d13a2003c3a2809300ce01ac10680a90206031402e89cf125e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008042400040010000000000000000000044010000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008042400040010000000000000000000044010000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008042400040010000000000000000000044010000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 76, 86, 90, 172, 186, 202, 205, 210, 219, 235, 250] 0x400080008042400040010000000000000000000044010000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036)) (.fork (leaf 0x16a2cc52895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1d239c728e3)) (.fork (leaf 0x2023045e8a1) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12781e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c4578ad) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xb6565234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16629451883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11318f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d452895) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a839) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2d459893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xb255d2b8)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822c457831) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x85)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xba56d236)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x17a2e45a895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e29c4782f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec39833) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1f63cc758e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346588d)) (.fork (leaf 0x10a16f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x19222424809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x2022043c841) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17626c4581b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc59893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1822844f89d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb8569236)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35469855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1161bd) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb4561234)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 1 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1111f7)) (.fork (leaf 0x1822c4568a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x2023045f8b9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39462865)) (.fork (leaf 0x1422644a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11518d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c48821) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xbd5732e4)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x6604c)) (.fork (leaf 0x1ea2d459895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e61ec39863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a25449815) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee19c1b827)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b448831) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1de3ac738e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x10d1cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1da2c45682d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4e899) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11b806)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10e1bd) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x10e195) (leaf 0x106605262))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb355f2bc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13a2540e815)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc48831) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1141bf) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1722644b889) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a899)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x87)) (.fork (leaf 0x1141b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844f891) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11018f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1111a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb155b2b4)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434831) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc54831) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466851)) (.fork (leaf 0xf21d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x10d197) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f460881)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4e821) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xb956b236)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a83d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xa213c2684b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x110a1f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3b47586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xb5563234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1101ef)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x2023045f8a1) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5702e)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11d80a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5d03a)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc39833) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d88f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1da3ac728e3)) (.fork (leaf 0x2023045c8b1) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746689d)) (.fork (leaf 0x16228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12222408809)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc56891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622b44682d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762dc59893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xb6d66234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c629451883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11518f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a472869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb2d5e2ba)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc29833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c457891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235464859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7)) (.fork (leaf 0x10f1b3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4c821) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbbd702de)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10d18f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x73066)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4748b1)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10e1b1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb0d5a2b2)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c437851) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x20220438841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578a9) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd219c32863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb8d6a236)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x102a03) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1762d459833) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb4d62234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61dc39833) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10d1ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c69897)) (.fork (leaf 0x112a23) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x11718d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x5602c)) (.fork (leaf 0x1722d459895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f821) (leaf 0x125643484))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xbdd742e6)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c6585b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6704e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43a859) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0x122814))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619431843) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45a839) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1181cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622bc56831) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf61cc2d853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4e891) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xb7d68236)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1da394568a5)) (.fork (leaf 0x10f1bd) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11a804)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439833) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1e22c457831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x118a2f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844f891) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xbcd722e2)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(conC h 11 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11218f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d44e83d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d44c839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x105159) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb1d5c2b6)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2dc5789f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da39471865)) (.fork (leaf 0x110197) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x5)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb9d6c236)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132834))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xb5d64234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc29833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1121ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x2023045e8b1) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5a034)) (.fork (leaf 0x17a2d459895) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844e899) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11d88a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e0a0cbcf91032e3e4a167c88b059d0b4e3b28bab0ed50b46581877d0f4e162c56c8764859f22240b4417582ea2bf2166c111026605ea08bc11702f5070e6c581c31b190aa61548b0884f72c1c13d8b5b04ed09ee13d8b0685871df416142c988ae2c32163c7df10a90b0e2748a150cd9022604485511611052e464814b119d0b065808aa90e590afe08783a082df05bc57e42b78b722bda159c34b056311ec22942af88fe2ad458042a591b20a92156c31305f20aae14f82a102cd0aa60a988b1054b23740bd429d8b7a2bda14bc47b08fa1cca146ca97150a116a13ac87310ee05a20a9cb09115a054c4584273852e0a4c0b3427195ee0c6c136c085019509a613f828502ed09867d98fc283cb07946f8425d83ca37ba12dc1e51bd9092e0f28dea849307946f441a7834e33fa122c1a719f9090e0d38cfa8477069c67c4237834e33da08ac11519e108be08a8cee844f04546764225822a33aa111c11519d106be0d78cd2844306bc668421f835e333a10ec1af1999086e0d78cca8433002c661421783a231c210ac1d118dd084e0e88c6c841f074463542098362313a0dfc1bf187d081e0df8c3c8383070461841dd838230ba0d5cc2103ba06ac60941ff83ba303a0fdcaf50a1107c657a850683df2bc4279409195e60242045caef011507ae18582f883d31a7c313867283cf17d42fb8b1883cb37940008de683c733543178cd683c31cec39e873f0e8205ec433886b163105ae0b58afc83b725a44b5816880632c14127803104ad07163398b7b0ce106f66238c490373153c57f41af998e0624664411599ca339c089c1130c8a2c0408a8b0a82272bf40898b0a8353335459f8cd6834f33cc0c88cf4834b166458141a3996a32cc6458b3b1919002e0058ca11961002e0f081a703a231cc0e58c65038a31540df8c45037a06940d481af0372068c0058fc11f7e2f52005c00b17c5068e0d18bf0837306e45fd41af835e30220d4c1a9183106960d28c28837b06f461b41a783a2072c0d881bf0382321c6448c7718e231846318c5918a230fc61881db0356069c6088c13181a300405a8bfe83b730840ed8c1c83c307440e581b1193a327c6458c8d03be320c6388c63189e311c59a8c4883bf32346458c75167231da0eec1dd17fa05fc5ff41dd834e30020edc5d115f10746633818f18d1072e0d881c518a506c60e581d1036206ac0d38c23184a30746088c13181a30040598bfe83a3070461941cb837e31020e2c1c5038206f461a41c5837e310a0e0cc2b000630b20dfcc39030e30ea0dec1a50362309a0d2c1a9034a305a0d4c1af0352301a0d7c1b9035e2fe20dcc1b9037a3efc7de8bd2837b002c5f041b983462fba0d8c1a5035630520d2c1a9034a30120d4c1af03522fda0d7c1af03623ef47dd8bd08363002c5ef41af83462fb20d5c1a5034e300a0d2c1a9034a2fd20d4c1a903563eec7dc8bce8357002c5ee41a983462faa0d3c1a517e6069c0d48fb71f6a2f2a0d4c00b17b1069e0d18be6834b06940d38fb91f6e2f320d3c00b17b506965f481a395e62f92005caef17ad00260048b790015066e0048b770015065e0048b75001506560048b730015064e0048b690015001e0048b55001500160028b29000d06460028b27000d063e0028b25000d000e0028b23000d00060008b21000506260008b1f0005061e0008b1d000505fe0008b1b000505ee57a8af1162905de5798aef162505a65788af51621059e5778af3161d0596574800a82c72af40054161949a002a0afca4b00150576524800a82b7291c00541599022001a0abc80f000d0556406800682a720240034151900e001a0a7c805000d052e40180068293200400341478ffe001a0a2c7d50005050e3e9800282831f44001413f8f96000a09ec7c3001504ee33080068273197c00341378cba001a09ac65b000d04ce32c80068243195c003411f8caa001a08ec653000d046e32880068233183c00141178b02001a088c57f000d04062be800681ff15ec00340f98af2001a07ac575000d03ce2b9800681e315c400340ef8a6a000a076c52d000503ae293800681d3149400340e78a46001a06ac521000d031e28f8006818b147400340c38a36001a060c519000d02fe28b8006817b145400340bb89a2000a05cc4cf000502de2668002816b132c00140b38992000a058c007098e0012052c007098a0012051c00709860012050c0070982001204fc007097e001204ec007097a001204dc0030972000204cc003096e000204bc0030966000204ac00309620002043c003095e0002041c225000901f6111800480f7087c0024079843a001203bc21b000901d610c800480e7085c002406f84260012036c1e9000101ae0f3800080d30784004406782420012032c11d0009018e08d800480c303d4000405f81de000202bc0a300090156050800480a7027c0024051813a0012027c09b0009012e04b8004807701ec000403980f2000201bc077000100d60398000806301a4002402f80ce0012016c065000900ae03180048053017c0024027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x373a103c3d31bb907fe0ff82430382337411341ff9a02341a0eec1dd0476089410e8cda83bb340468241bd841e0ef40de820703ba07fc1ea44ad89d6013457b44ab9db20c5476b44a9927e2be21b3c8db11ae0d9c15240f7831204bc08480f687eb0c3c1fa433f83120cfc07d80f6875b0a7c1d6432b961a11a4195439b82fe0e6a197c189065d07b600081f7067a07b21adcaf70b220d6a159c2b31619129e57b85b7170a0a72091caff0e3e2e1c38e40fd83220ed4082817901fa048a22dc54b031e1d3447a858488af2c3422d8b6708ad0b4e1698b02894b1a5457e44a38d362bf2250c45b1619114e2298b0c88bb117458643a187422c2a24fc735160112763988b00892b1c6c57f44918e322bfa247c7331601001e00387c8856b0ad4584448b80021f62244c19b093d033e0678af6890f16d457b44858b662bda240c5b715ed11fe3b38b0288fb1d8c5814479831e161223ac8b3161111be4578b0881230c7c048446d800207b2235c8b11611064e0c9894888cf2174582446390b62c1222cc18901ed0ae615c8b08857b0af4584433783260cda15dc2bb161101fe0c3807e8193032457b40d381a62bda065c0cb15ed03360668af681a3034457b424f849e2c12019c17f006509361268b0487470e8c58543ab87562c2a1d4c3a916150e9e1d38b0a885f0654217416d82da2bf2038c00300e111560c48618836f06dc58041bb83762c0212bc2571609095612a8b0484a30944582444f90a62c12226c8551609111e0cd8ae4888b2164582427d84fa2c1a221ca73161900260048aea88831da4581443d8e2e2bfa21dca71161910e65368b0c886b115458644318bbe2be2216c1870a7110ae2f18af88853176457c44278bc22be2212c5db15f1108e3b58b02883b177457c421f8eca2c0a109c761160501360268b0509dd070610f8213197a32fc0d1841d042632f40d18cb3196a32fc2f68ca3194e32440e08c75034a31da20ecaf71942329c64881c118ea02ac63b42139942084a1a7cead069e3aba20dc7631605105e57b87770a9a0ada208c31912220bea206cd350d4e34da205c9ff176627da1eac3d5183d084e1098caa85bb0b747c3440985ba3e120dec1bd18950ef61de8c5a880f2c243f5892911590ffe42b8b0487fb3d847b1842116150fde20e840d162d0fd6584831306322c143f588b487df396c1438e5c87db362c3a18d8c87d73ab446f8eae80ef2c14127807704a10f9e002817687cb372c1048dc887c736646cd8d8b1b1a35fc5a98d7687c31cb458043df85ee2cdc18043dd8f4e1d821edc5a30ec10f663ba876287af043c1d44253960a095c5968252874b0aac22f4327960206ec0da83a900960e0a0b9c17315f90b1646d88d716310b0643a887905630ac458642799602159c1604219883204a41f44215903a138442a420996061eb457c41df864e2be40e8c5670bb1072e16288df161106c628281af84f22c1a0d4c3a51615069e0bf84d4822b189438b40ad9cb60a4472e400b83520f5c0d38115037e338c0d782150412002c0d881cb03a2330c66281df043231dc63a8cb51966311c62480ad0b562bda10ccc4f18c6086463b8cb518b2170457c421998e2317c6378c85193232846564209841231fc10c81a31929085610c81a3042a3264657800b19890f5e6808d0a8353347c68e83d71a1a06a21ebc1bf19be08bc12282219a0234220dfc22107ae084c65781bf042a326a1ebccc1042632846554213837e325c64a81df038306ac63d41bf8356082464041ab84260f5c1ec81bf03820f540d543d9837a31321ebc3bd18b90f5658383d515f230742828c1a87ab2bf460e805d18350f4e6eb80071bb10f4670980051c290f3e5838e210482388a1e6caf91dce24fc77443cb9eae0d847ac42dd85ba3e0c2358f8085bb0b7458643c99f46066c7d242179f5600247d642158412321410b83bd03963182104c215079206f410443c9877a317a0decc4715fe31240de808915ed0f1e5838e071c0a084458541b5836a2c021e2caff15060efe3168716877b315c18f8c5887772c1442b885d09ce051c0bd43b9924a247c58c43ad8a7e150c2a28af7161211a418781f905690e7e0ab817a873b1c7457f439b8b12137426a4399941a27f21cbc8ab16110e5638a8afe8723362c6c6875115fd0e3e22c8b0c871b2be42d1838b8f4e17621c4c95512ae05a203ecaf90bba03cc031c5e702f500c6582825700620e541c6807d00c605da1c3c5bb15ed0e0e1d983b502ed0e06432886f02f503ce57c85dd01e617621bfc26904a10dde4568b0886df23cc47b817a86cf1abc58c4365941a205c4fc4361880e285c582435f8d262bf21aec60b0c1a2c621adc5410b690d6636186bf16310b767c08f8305ba2a1c58443578efa1d8a1a7c8ed11ce05ea0b8cb4102e109de13b8b06868b34ec6a8434391a62e2446643358ed62c0a199c8b516110bae19d82ea8663234c5c588d0865f188c30c432d9ed606547b6432b86821172194c17b0fca22d218fc56915f10c4673f8e94861b3bd40c98ef685db3e3417643058696114a181cb6508b50bd639b8b0085e70d0422a42f19106223417b4197832e3e5a176c1971f290bae234845c85d3177c5c085e085cf1df4090c66f024219b2172cb07083209e2171c6a10d4a2c62170cf37076e3ce216ecf8108e2)) (q (ReplayFast.packedGroup 6 0x8920eecaff0f061cec09141ab9d1a3a8475b41a38356068c0ee45bd9c72393a2b6cd350d7a34da1b3cf3713ae3ce2016c0cf005a032a0c0cd35030234da0c9c36703262c620d4cb0b03522d6c1d4455989ce15642b645bb91ba157446745b99e323caa2dbcd611ad10dbe756836f1d5d0476247811d07c116d650a89f88b670ccc08083768b5708fc11c81668b5334d43568d368b432c2c79382e109fe3cbc7a085748b3b37cc1028df486433b5c1908ed88b3337cc1018df4875f0ec41d745958fd625ea2c7cd8b0e96363213ccaa90ace09e408e848e8b071cec2c145898fca119c0aa833288c72dfc23145878a8605a22c2c0890a9a032a06dccb51966036c0708176885f11540b44135826a0e720c5c18b085d160e3a08b1881033a9475d407f810201fa2c0cebb1d9d148602d85208aff031405e84248afb0a94467457b861e0be2063c66d018e19ca2bcca0914262c622bbcb950cdd072e0e581768aeb12f41e68197097e08841768244875f0ebc58b4573818603a421245718e7e05ea207c40f16150bf617e8b5f05f115be6b48d7e8adb2c142738a150ad70ffc5d6844482b30564468411795f2159c467814b022e10c22b4c4e102d1103e1d7840f0751158639f855f091d1566075866e8aaf136c0d34555960218dc39e849e8aa704ec08f849e883b10ac5c4841c8aa32c1450687eb01ab113406a846686532c2415482a50a960ca22a7c2a502f61f9423a454795f217942ae843084330fcc10c454596121fac54a83768a83158c216453f95ee249c2748af70a9a1e1c2434471952e11c458440ff887a03fc1ce440796122a54203453d8eea0cd202ac0a70152059a028c05500a203421b4c369070a117229dc0a70152146a29cc1a702d114de0d381da81cb1dd43b640e381ca038c58b453589be069a299c12b02cd14c627081a686ab25b45868355161514be09284588a5b09445ab82548a5703d408884308a532bdc2a485e5056d124631584908a4f1dd43b645258eea108a0dcc1b915ed05c6104847e82df2bf40b8816e807f08cc054803e8a47075c0ec8b168a4300f4054812700650bae1758b0c8a3f067c0ce81668a3b082410941098212116228dc35306a2059a0bcc17902fa05da28ccb0504021014127445f88d2117a01fc03f026200ca28bc59b08590c8619089291611080e10187ed16091456581877508810a1e43282871609092e7848edd0495144e7598ec68a233a24751450f9d123a72286ce611ced12ee71a8e4a87a738d472843cf87a60f3a25ccd911b4d12de6c88dac896b12bc6bd43e59aca35ea1e8cd651b0108de11b8d508437086c69643c79a2634b2124c21b1a4d08966898d26840f081c1f28e62840f081c1e88e4c840f0f1c1038225049237ea1e3c3c71c6d081e25a8207097636fa25ac4b3097236a2259c4b1096e364a258c4af096a35f2257c4af0966359a257c2370962354a11bc223095e34f2111c21b046e34a210dc223043634521eccb0307b1142e58187a70b3e1d820cdc789033624945108a9315c913164a0851289372aec55c43cb95ba28f21e4cadd0a190cb656d86ca83ab126c0ea408d893602320d5c1ab098907760d58ca703ba0f2c65d42238356088c1e48ca885bb0cb416e44c1865a130225ec4bd098114267998f468a0f3cd47a244ff9e663d1227dcf111e4513e67888f2089eb3b4c12e44f39d563b02278cea91d8113be7558ebe89db3aa475f44eb9cfe3a5a26cce571cd9135e72c8e6c89ab396473744d3848639020f2cdb303c913466da81e4899f36246ce44cd9b0e3672265cd891b3d13266ad8d708017002c6a444c78016351a262cca7044506ae26281ab18f9131663c8c92842f3e6c10b42459f32085a117cf9b1f3d08867cc8f9e837f06fc69841ff837e34ba005c1bf001634ca0e0c1ff1a2d06fe2628221048a08bc0e081bf19c113160ff8d1a898707fc68c42179f3a085a0cbcf8f032d0b767bf82dc89833df416e44099ef6102225fcf7908110cb67aa832c897b3d4c19643d59ea20f521e6cf4f07a90ef67a583bc84bb3b9412e425b9dc6096a186cee1061a0f34777430d861a3bf21f2ce4907a30f1c71942439c06090a11dce010475089e6fe8226879f37e411243c784920f3c1e88df7078e38221e8c3d11c2d0f3e1e78e2483cb371c0f2421d9b8a0872107cdc1041d0f4e6de8206849312ec12483d31b760f946e643d387a6376a25dcda50973363c25bcd79096b358c259cd4f096334e4257cd25046f086c68842239972077210dc3cb095e08dc1118cd9196e086a257cd011a050f2e65283c998f2323a0decc0d0379098660581bc842f098410b83c91f51085e10b8fb084c309841e583c91f4d0f2e10b8fae865b0cb47b483cb1ebd0cb61968f7287ab0f547b383cb1eb90f561968f70877b0ef47b283cb1eb50ef61968f6e84bb09741e68ef284bb0c34780425b84b60f34778425b861a3bfa125c24b079a3bb2125c30d1df5090e121824b078e3842125c3d11c3d090e1e78e2c847708ec12183c71c1d090e1e88e1c84770f3c7154227844e08ec1e38e0c84770f4470d4227879e38a2112c225044e0f1c705422787a23862112c3cf1c4d07960f2822507ca3752112c3d31bc5087612e821d07ca374a10ec3d31bc1083e12d820f07ca3742107c3d31bbd081e125820707ca) (q (ReplayFast.packedGroup 6 0xc1235bc7750b410afe585847b057d1ad636d8afe8d63166c2cf81688d5b2c643a08a8d09291a9e4648bb711951a7e7488f410d3b3a947978ebb0cf6190234dc46b046a0c5618a8b048c531a7c314867280bb017457c46998fd2130a1c3caf70a9217941c344cf8f46084a265c4cf0996362c6c68d831aee2d4c6ba45e1904227e2169c2d3043e12645864591952a2bfa27cc59b0b3e076a255c0ab08f900ce01e817f006605a402685e0864f0c9c5854321864212aa12ec25d0955089e12e84f8841f083c11341ff83fe350a27dc1bf1a8912ae2c884fa8487164478f423b847612ac1218e428d2f08ec71f4695847638f212dced104b510862108b0a89072ad42418b008843108458346798f162bfa335c6db0eea11f2289c3890cf10ffe00a866a8133026428940d18b160342149c23905260ffa1a3c875068d12ce58187a70965184e04f861284f309e4580453d8a7a2c0a28bc6d70a86145a10ac21516090f5e585847b07ad07d61a881f48737140c1cd4235846a2c220bac17515f915ae2b58b048d271b5431084548a5b14b4582408b8112022a1e3c1e3078d069636881a48d1b208440f81688d1328540a844018fd6283422643fb88020fec58b443b950a10ea342c6d9087119f6310843c8cf73b3c12d467982d218f436786648cd7146c2e6463b90ea18ea334c4e9095a093a333c8751619137626e85a08ccb189422a44479526111a31dc1db068f2a14369863a85370d1c1a48166834b150c14d40ab8156069457b4663864213e2282c81916090b2e16583eb1611017602e850515f9186e75b830d8c363b2c18646518efa1942330c6590425197e4e68f388cbb2bdc15b8b7b070d03e635180f88cb71e8c3b646598dc61b840b44657827205ea165cead05963aba32ac021003e036c57b85ed15f1194e3d18af88ca3087c5d3847c8b033a942c0825a8c9f0b84585464d9cb60a3c72e451387121f8c245428f851e2c1a125c5130495192e3d08440893b24544854471891e2e6c24e424188e22bfa083cb0b076a041c0d440cf819e2bda06fc241160d03661d780d901be0e0a324cb011aea0fb4323cd7f1b291846274861087530e8403a83a88acb28a451982c4822f2c04218811d022d10b6440888502d10a6e4428565085907d614d81f5045217321f1cd9b07c635d46bf42e985d22be2322cd8b066e3632108c21116150dfe58283f106fd190e75d8f411d9e3cbc12d86418b223c7231fc7791436111a086c10d03510f061e08b0a8b4f169c2d281688c732c0c2d386388c772aa453b46398c722c0a1f0c7a307c106e63bb854d090d022604481b88c731dd423e437f960a08b41bf4635950a10f2318c7f70741188e3fb83aa8bb3176458143c5878a2bfa2ecc7a10a290f1636c83c482ab119c06a815502f5018e2f280628b4318b4507866c85e72c3423482f280bb0174583421184222c1a2bacca1034509ce139857a89eb126422044c39612176423744b38b16108a130c2610b410ff6130857486430c8427a424b87fa0c8412543bd84c20ef2186c3210619078e0f184c2879f12ac1e742278956089a0dec1e3037a12cc6d6423b895608ea269c4ab09a507fe0f181fe8383078c0e0421b837a078c10d41bf83c606fa25ac1e3037a12d2258c1e3037a12c2103c1bd03c612ac1038e76849306f40f182488c3b06f40f184b31b4d08de0f181bd046d088e0f181bd0445068e0f181bd034512be0f181bd095e3602264c00b099112f613084bc85bb098416e44c184c213021eac26107a90f3613083cc89f70ff427d44f987fa13e212dc32104b509761908ed504b9186e1fe8f0c8b230ff478742058b22164c0b442038406081458446198b22164c0ed4459821a1162068c77701a10f761ee8b028c2f043c0dd461587c6357c6b4461395f20284280807c866f1d3c3a5817a85070a0c19b8b1681a31e9c3b640cf81a22cac067423588de2eb4235407980f205da0bac16d169605d2044c08915fd08c6118823502cd17b665a85ed196518463c3866c8c1f3cdc2ff8f388c1b06f40f18223068a08dc2068d2285070a041418b1684fb09a4105827c8c17391c5838e691cd6181e1f78e4f1c5e38e2302c197097e0bb4303459d89322c345688b0287870f0c58544c78eea2bfa005c1e3098e167469085990c0a002a2cec1ff001516660c08d0c87fb3c0c1aa8f0483c7078c57f426187fa2c1a0dec1bd095a0982255c5990b3a2c22190ced91dae182425583211609182618e8af68c0f3e8410b4605838206fa2a7c54f1611180e20983e88c03104c1d045ff93ae27540bd40ed81da02d40b445899612162458245f182aa052446545618ac22c022f7cacf12a629da2f5caa9156a11722f4c1690c42031a01ec03d0065178e06080e708491786310866c8bbf02d40598428886310c405f842882b3053c0ac45dd960a218c50384668bb72c24101854d06ed17665c283328ba710541f4449195fe1cf424845d195fe1cf4315839c8b9f287c316866c87ff07e42e6415187fe05442264133887a04cc24a45cd841a11b218ec5cd12620c7458245cd925a2c22020c041006517262f885ef1631118e23184668b8f0a240bb408f8d3e189c0f48b7f0ce901fe047807e81eb03d4088842481f31a7c0bd40f181f203c421245c59e563cf22e1cd35031a34da2e0c40d1a46) (ReplayFast.packedGroup 6 0x18741e747d79b421e3a14dc2a105351db6366876c8f8b06d402581ba85370aac14d81088f87365425b47858f8a195a309c30d1d6e3a64750420f95f2028430941eb852a07aa0dec1bd041d06e60dc8af688f31b343e1442b92761e1203ec55d08f1018e57c8063085601f23eac29b0e5d0d161a283d08fa7357c30e47d191be08d23e7c50108491c6e48a858d0e351c0e27a8b910e051cde733873688ff162c3d1847e8f9b1dd422047cb8b160f7239cc6410e711f261aa833b0f811f1e2d2868c8f8b1d246ca47ad86260962130c26904b10106118804083573aec727867b1cca09740d58260891332d465987ad01b5100e120846906ed0c5e2018465062e073c24444cf8d9a1ac426747c38eee108a3e0cb0d15a21a12356c6ad15fd1efe0c880ac8e930fb46bb4005800a0aea389cd8b1b1a071c3a44109824a04220d5c73703560c320e4cd8b1b1a19140e481c707cd1c466c58d8d0392071c1344037806e032a235c7110e2611aa1edc7a307b5090e1218f2e890f38c45828b071c8e0fbc28640c5818a121a3dece4f0f5d1eee32987b98156084a06ec0dd01b11ede6d786d288ff1b343bb847e8f6b2c14024876a8f6734fc39947b193f62f0c4fb47af9cca1cda3d6c19105751e766ca879c8f530134024844c8f3b393c6d5820f1c710ff673484ed0e62198c74884ff1d4a0ff23ccc3451ad510261a283e485db102417647979c76393a3cac3e509711e4e75086439cca1cdc74642899cb60a2472e43fd8c860ff23c8cea10c351e3e6d5820e8f1b0d146b58d7e84ab2c1412b8b2f04a90f0679b83c11e7118ae3f58a0d0c5504260ce81088f17189c09147898eea2bfa3c2c9111032242a203ca93151a2c62080c313141a2a5420383f50a861ba408047818d620f722b1c1690a2f158c28b43dd8f4e0f745d1821e8eff0fbc717477b8a9e2e1c19447738c4a1ba2315c62b12f5143625d850c8da31b3c36881688ee3237411a476b960a0c4c1274685961a2a1434247698fba130a375cb0d052a1baa1dfcaff152a0efa3b3c31305f5105e6c584171b19179e5818ad10db211f2271c4e30bce129a3b2c63d08a918a650786288ec712a449d83de8ec31fac1cb475596062b5c23e47538d46138c33747458d6a11f215bcd210e8a2bf2062c0c5056d04562a68a9502290c7618e891505f11d4631e85b68e9b2454243474584921d123a5c58b15f115162a685448e93105c0bb474796062b441ee4745868a1032004c93d0011184e03186130a0210ae5c4842a8e371a3449d890a81cf02fc07384a48dfb063c0bd46f1961a1184239845c897f12fc176429988c2119458b42618e36090c13041e585321c6c0f2460d8dfa1bc430647398e3609821fec71b07f9143614c850c837b1bc437e81bc89d70a64275431185320c4210dc6f1043512d637886fd096912c637886fd0961092637882488c3b1bc437e861c846f1bc437e823684471bc411141a38de2068a1a2c6fd068912be37e86f1095d132637e84c880171bf40058d5b1ae5065e38d819685db1c6c1764737853239ea39ac6fd1aad1cce37e8d548e630a6473e4545924e1512397cb0d08ba2d4421a472d8b16018c2df472b82660aa216bc2d7049d0b36281835e82a7054c16645718e7a15c2103c6fd05321bc472382068c0b1c6c260860487830f040c785fe8aaf13f42ab44b7896e083a394ca0d12a627e238fc06702ed149e3d186cd0a4d1c76134852c849b2c14202824c8e372c2c7c484831f150a6673882991ce221e4739429996120a6473947199b0a0f8a38ac113090606a2382c58b15f104d609d8134882f1d0c0e48b00859b1c3420b8487018a0b32381c49908f9042607d81088dff2c243f286ec8dfb352c35a8d4c8c2b2c046bb8d830c291bee5868469052a10d2179cb0d092e0a5417942879cb60a1c72e46e7961a1b9c22946f78c823cba299c12d0a6512e625c83ce86ff2c140bb804506fd1bd6287824a8bfb362c0e38d8c8bf732d465985fd0bf62c62379c2a305ed15d62ba86f198ea02ac63b46579ad635fc32b46b58d6a2c0a377c6951ca51bb658489270a9a0e5a375c46906820bcc5a8845c8dd3205c40e81688dcf2db41c746df8daa1b5c0b446dd854a22f446084308db727fc5da89fc8d3f04bc09882aa86130c8c18482fa89f704b409582aa857b083c6ca8daa843b01940bb4053856a014c15e420f89f6083a0f2c4fb099636140f28d9909a636bc26c821d06221a542768e530cc639a427f8e7d0d3e0ff21e7c4fb079d1b4e27d821c89a313ec26846cb89f60792103c4fb040d00e601c803b0369182e72a860a8b6f255c33243c39b320f8c1f685b682030404452889f02a90f061e083c302ed0cde19b8afe8d8b34d43628d368d8f163c57f46579b2e357c1f245c7818e195c33940ad9cb6397405685c68ceb19d45bf86728c5f18bc57f46c3800a05ea360c0f90c5a071234ccb0911b21a62300c60116151afe3b7879d08811af678c85c48bf3396c1c08e5c8a0b14144fc45299616107c15f438795ee0e1c5bd852889f736e433c8db6837f13ec0df85f31a5506fe0df8d428be734d469b8d23169e348229ac5930a6915ee14a857a857717cc2fc817a80e7162c57c406f80de01cc15d4083810601ec15d426d95ee059c02a826c860b1b3436c86db16022c3423d8295092e)))) (q (q (ReplayFast.packedGroup 6 0x63c397817708ca118414c81030306148c0ba407b80d60004582821915fe1dd433684e10dbe048c414843d075a05a422a852900022bfc36f806d15f2005c00a8b010c761c947bb807a80132be4582821915fe1dd410184190012189c310815505460a9c34f851707d21ba41b683d71602188c36687a313e21eec29386b102862c2c2ac8b010ace0a94198834309521c5420882f50e1e0ca20aacaff001218843138775040610641ef84a902aa2bfc31086270c5e2c143ba82030ff60bcc3fd86210c4e2c14101841915a227d439786eb06f60fa409785dc85e7202c35a86d90dae0bcc07b86e90bb90556580852b0d9a20ac4f989f1095621cc0a182fd06620c6446e81548a572c141018b010d9a1e8c2b3882b10e6205c245852b04220abc0cd85ea8cfb1b5433e447586520a9423a4623960a0a8c3ba8b010d9a1e8c311859f0845188e58086cd0a2e1ba42b1848b0422188c1d382af02260f822eec05505fa0c6410a80d504ea0ca20cdc37107550026582821915fe1dd41018419018e19b427085dd05461a7c1f4836d105e205c3f0814313ce27c41eb819b16021b343d187f700121eec09188d9066212a449b841110611f8657f848b07ae1fbc3fb8b008bbb2c1457f87750432031c101882d13e6279c4f8819b10662c1457f86cd0f461fdc3dd800902460bf418c84670bba1f82419cb0110161ad453382b1161520b657f8775043219cc063882d10661ad436c82b1161520ce57f8775024604dc41980ab00aa179c3f98b0a90672bfc3fd8b0508321f7417e8319065221d4397837107ad20b65828aff0eea086433684e1018e080c58086cd0fee048c41680a501622c042b383df0952062422a80550e4a0bf42f886a706320eec4fa880a905b20ac13a8817105920c62ee8582905f0a8c28b856303120aac02a803380b600ca416c7ef0915149636687a30a49158e13a856282c31e7c5828775042a1384298856b0cde01742e585d502c20b941dc845b070120ae35887750d9a1f6a414c06d15f2005c00a8aff04822a143fd8f7708ba0abc03dcda100f5205636687a3084504c6098881488c7118c582468782261a1c0b548278eea13d232fc5c10caf16643d944f38f3611021acc3590cdd046632f8f3681770c9417d407b883208f44088e2f092e0d0410c8d0d07be32840d185c1160235d40e081bf1ade360c1e187b70d2a002c265822f0952159c353821107c2044c3d1848f023a2c141f58e991d86080c5858f27074e0b8403d8379076a0db478980db07d22854098852b02ce02ec0fc81191d060b0c646860d0cae1e3c71c860b1caa1cd426a8ea5062213cc75d86630cf613fc3208f2f1e82130411084bf07aa3cf47958f19061a3adc7508e8d0f7a1ebc7238e4e8ae708541c44431960a139c2b984310ad60504358452b919e2c1408b811d01560a9417e84e70ae60c6422740bb90e62c142b387a304ea1ac427081d1104e14ac05d81af070215aa413c05d08512096580847b021e06d230bcb0108f6185a411c7750dbe11f2323cd690c8e1e3a2e0c3c70f66170439941d18f46074240dcb0b020a0ed40d44815825e059a409cb0509d22854374844c807f016c01f4811892e0d045ab83e9026204bc0fb80550559203e36c877510150f466af8d6907a22bfa406c49915a22c32405c47d17221102404c7770b2e11f2403cd950da51f4e34a87d28b2712a435341b995ee164c0dc48058b1611e2077c0ef016a0e22066c0490626033231dcad10c751bb65db86ec900739a4275480189720fb457f427b80ba09ea102c20508f11ef6056818f0bf11ace3c786499ad219222adcb071c8e0fbc3de43998dd20e62268c2a50d660b1211cc23909a1085e2ad82f4832f065c10b442b95ae168c21547ff9afe1ecc6b447fd8d6a1b64229413382662bfa3fdc241150a1cba3a4cb010f421b342aa44b7952a1dc20dec4b70e9206f23d6c0490f591dc62a587708b6716cc0aa8332841f027c107425b9d6e096a3dfc6971ca518de3df85f8826715343bb81328aab2c0431b873d0aa91fe65c582f48fef1b342b8812287a30f443c247f589220a923f9c19d05651fc60cf82b28e431b342b88720848b04dc1524221844209123f6cb030d9a1e84211455585ea2e2c2aa46ab8c921e3a354ccb5057632ca26fc6a90d562c620dccaf7124e137c0dc443596de10d208acaff0daa1ddc08a44b38eee12ca3f3c1a304491f4e72987cb9cd21cd23c0c2ab056118ce02483130195038e65a80e31965187e4ab86e10c3e18cc22a47319d4e3aea004caaf001111d65c384748e0f237446845ef955217ba138c1f504e2059a268c29f0b99054e584870702a508ee268823a8d971b2c11d44d389a2134a117c6cb09a5065e0cb822e8443065c11044eb8e6213aa3a8c7311d251cd63988e9083ff07fc39a41bf837e1cd2369cdb10da51cce6a08732899f133c58144e38f022c0a23fc7cb16050f6e1ed8b0288f311e458143ff89c62bda1eec3dd1605026604b8098802300441ff41d38cf2074a1a4c47f160504261a48108862f123418b45458d9e1d4219ec54516110a4e19e829283f701740fd41f180ba07c21e7c7d3079d1f864308582800b32d4659800501b51f7614a830f05f91f6e329842287c32c042b383e08fb33aec74c8ea4846306740cf8230824f049c09281668c3b) (ReplayFast.packedGroup 6 0x7e011801f02c1154e58186d90eee202a2a3cb0b01eb0cec1eb40f381e603d43ab875f092914d610487a3036914c67898738805b19e43bb802c843b1afc5814047960a011c10e444590462c0a1c5c82316050876142852c82e705cc015821c81a32b44068438196160eac5a283a684330d0410c42e7942a13a41734079942a01e20e5ceaf0596072a06ecaf90a06167c1c540d98efa19a433640d781b2037406b838285732c0c5688af9101e2bfa0a4c7870b41051e0a38149088901e6310861080af2c2418780850702033c15c805700f10e06584830f010a0ad20bec17d070114ae40e8534885721c42154527900a2c0a292cb030eee1b7c405448b89162c2a015c173005605aa272c21f1746084a14cc29909af2d1c0b643c581120f12257c727073907b610681ec894f2034581448b841614a20f9c1f315fd1206253829d0902022418c82b4890b28344fc444d8f66103221ec8e311d62c62086cb0b08f60432157c2af1552114a153cb0b054e05da21dc4250f1d06360c6816c85e718d457f4053810a033a018c053006104d607f813502f50b961728b0c83c30bcc43081e088631b3c3b2442783c62bf46918d2b0cbd0f0e6b486151b0a0f0a18ac9290629013e319804f019910962ba81e31a561ecc6b584af0f0a2bfa1d6c3cd0759106650789f884f32c043d1827887ff24a418785b287c718942c343d18142139439641bd896206f21ddcd770c390eb62608605097e20341104319863218221c3c6cd0425058669a8d37081a2bf42e1816087030634337416f82fa01640b7437b8952151a1b6c6e9013205a21acc11d0af9000611e800085e7160c43181e085cb11ec16442a78706082c1d5403395ee249c2748484800300045868aff0066203c57c400180020a9c35a83410832125c1f48aff0d9a1b64580801196160f5c23d836b094100061538aff0d9a125c34f8af90066203c0008b0100222c2a153caf900662bfc3ba880a85330824343428f8f461db213bc5a30a4d091618884ec827704ec3fc855283ef015417c41f38a860efa0a8c7750c5a19ca0a1c54b0e4104be3cd82c482431a8c338403380662b4458640f7950a0ca2019cad7006500fe46d814280672be45688341047a20340198419000200fc57b858b07e20fa434f8aff0a4a2c040088b0a80d72c0432c83e0807f08f440680330832000401f83f107d204bc156805504722c2a019c23d101a2c1450a821902422bfc3ba823d101a08645828a15006627d456389f1159a07cc0a8829f0d3e01ac417817f09c20aac336819d01ed0546406803313ea2b1c4f88acd03e61cbc11e841902a200040088b0a82a30fa41b583d682432bdc3be858b124e13a41ff8387024205ec4fa815081ef18bc07b406b8fbe01ac245413795fe189c3398137024507ce57f8775047a10645828a1516021e8c36681f30d3e07dc21184a9053e0a5458086cd0ace1e8c58280ab0b3e104414741f796160a7c58086cd0f461dd413b882f0b3e108a0f9caff16021dd411e8219160a28541ef84a9161607cc57f8b010d9a1e8c28b87750156167c3ee82fd06320a641208589048a07da14ccb010ace2c1422e85eb052e16ec353814b023a07841dd428f905e1f7c24580d5118e047423a427796021b342b387a3160a026c3ef848b0fde10c42b8829705ea044c3184245813e085631387f683ef2c142d983290fbe17a2098c211075500ce57f823d101a0a8c20c800102622034151823d0832000401983f106260fa417c812f00aa08e4585403393e220341518b05142a21dc4398aff0eea0004019880d047a086443982a3160a285457f877503e6159c57f86cd101a2c1411e83df09521dd405586b105fa1a4c31083190246031c3fb87250fca17c44fa846280672c040198b0a82632bdc2c5853f160a0fc41f4852516022c2c008c0110fe204c2019c23d00221fcc3f8805502ce04c401941f38d9a1e8c21141a58a9a0efa0c1c427172210920bac2110d4d05860c2817682ab016413b414391ae0a942738358822f2c3436c843a82070c343c98eb680032be40008b0d02061b6457f41038206202c3ba8afe820700045688b0c81d712a408b4001847a0d0424b800080f716940d2406b842214a2004c1230ce6031c1224001883200245ab83e90d3e10640048b5707d200040fb8aff02621dd457c85a300d6179c58087f1161501b65858f2705c21712004c009000101ae2d1852480132c14438842b15f100066af84c9043234340e081bf1ada132c1f58e9915fe1dd420c8ec300020fbc1008b5703ee204474183e902622bdc645869f0aea36843a585c115f2328429f85e71ad217b42928e311eee36141f1860d160208bc3db83d10e5e1fc434a878f06e20e1479284d71c723cdc78983110c1613b439a86631d4a13fc75d867b0c823cbc7a084c1044212fc1ea8f3d1e563c641868eb71d42156c746400184322bfc3ba8203160a28540008611124e13a431386210cde113c0758b05124e13a42268775042a204c4fa827506b61b5c25587dd08e9000657b8009000201ac0368af9160a086457f8775040627cc4f8807b0b3e1384090821f0f56058203dc9f10dbe202a036caf700da0f7c192832315f207cc0358001160a2bfc3ba807b0c4e1884358882b1602158c40e84e10a62140c2b5805d05ca0a3c14883810bce)) (q (ReplayFast.packedGroup 6 0xae0158afc81e708dc33840f181e203ca029c70d02a5005600a80528e4b1dc458646d18da21d92319c633160519263248b0288731b5421c45398d6214e20dec237037906960d28afe8d7f1d84584463f8e4a2c0a163c2c71609174e548863e867f049419f45c190022c0a226c80f160504ee09d8b00885b027c3e74427961a0a6c3b8441b927610b44854383909e213433640e18aea078c0df8da115f2170441e841b191a15d40f18833161a20a47188827084e11343d385150d9a1b5c36a8b0101c20fe424b8233142a1ba458586bf0ba5038650a86e913f61afc2108b0b07ae328410d8cb5196619540708382904f15d40f181bf1ade368441386cb0f6e357c1e145c19a1a1dd42e0882f0d9a156241ec57503c606fc6908d2b089a209c6b78da10d961edc6af83c2907723643f783309073139c427884908e903e607c867c8837106c2c58af8883736843bb88391076328c0d181e3037e20bc366841a907736841a4882f03fe11fc691482f904e20ba41ccaf908fe109c65081a2906b36843db465b8eea196a311cad109f2188a419cb03101e2be23c2c4cb0f0920be365882f0f6d20c63db86ca8f0b1e14365482f9ade1852416c1a303c520a66d0822f105206fc2ba81e290572c046ba83ed0d250f9e20b801d0d8a0f9a13bcad704ed20a600584cb1abe35b2413c00b1ade132a411c1df05f5204e58188118f46149a2c0cb0b06721d32258c6790ab10cfe085833e85e72bfc2a682f2877712c41dd45319e2613bc33185810a6120063ba85e685332bf4104811305310fa61f9853307d11e0e189823305f500c65828b0904020a5401845b58b6a2c121ddc8010775001e3c18006901f2b442c34761952a1d823cac04d009219b230ec795161911062208b930845150625c861d0d8e1502029caf700aa014a236caf90a061e9c20e419b833611b2405c18115f9194e3298b0090132234586476582d218843b2480592aa2bfc1c487378dbe07ca25dc7371c8e12ea3fccb030e0a1ddc23e47f79616083429447f38ace232a3f8c233092e0fa2328cb030b2e19423f0c6b509662bfa3edca1f09c219b23ebc0ab04251f3e058833689af108420a87b0822f2c3443a8116838b283c0e2416b89ae05aa3cac34b07911e4e7238b0709aa13643bf869488031004582478995fa348420686fc8f0b0f0c3db476b86fa0e143b5478186320bf23b8c51f056104be580849f0f4a04ba3b6c1890dd10ade15b83e481cb1b7c072407595fa2c2c1eb82bf00ea00aa21ec43d1d591d36585820b07660e0226ac4d51c8e394a035c63d00d51ce66af83c2844b15d41124611821e152200bc48d09262c5a007c00f002e1842392cad70af906ce24181b28e372c24387c29505d50ff634a84d91ca60c441fe46479aee357c6d086468c2318443eb449d90e21272308c51f0c211bf669587b28dcb0c4c0fb46cf9b421eda35fc35513f20d2c58544c396120ccc18a84c28d3f1d3457b4689960a13a4344469b96061e8c21142cf845a0b3a349cd831b3118ae1c484188b7f0adc3ca41058d8a18aa025c54d0b7d00ae580810f0056185c412804b02090f8636f85b68367044c0d983e08a93152457e468795a22c3208ecb010f46159c08e4549883e05aa1e4cb0d08f60c0a13ec781161905565838269083e055413e407d8a9201f20fdc3c903f519f631686768ce3357c0de441d883a2be2240c4ad0901072e0e58b0c887b10f475745418bfa00121f3c5fd07ce1912163c927058d0b3e1f8860283b725ac0ed82cf0a811986582831b0092146203ec5e511ba01f232fc67d15fd0c9e580810f064d182e1a5860a8b9f1dd42e741f395fe1dd40f9435786ae2c0a32dc62d0cd919263d0866087270cec1d7839281cf039c3e7453f852a117a0e3c1c7024500ce57b853f0f0e15345c680328c6b2c0c3d186338d9a209a317cb030d6a1e242ac462b8ada1bf40b046238dca196a05dc22b0175184657f8d5f0c91125635a86d9056110e6580863d0f4215c424f41cb92a610e2001c34f0006072a0b9caff150a153424a410582e604140bb460b87f208b43014439950610e2304c1db1619181634986210e4a048a2f8c24114ae11722f7c1130b6d10a63ad875f085117a6586846906760b92261c46f0986022406541b7863e159c0db4435961611ec19d810684fb09f40bb438f961a10d41c741718db21ddc0b845d38252174a241c4831615177634d8203049d028e05280a30d522be229cc1690a0614e20ffc1ff1a6a06fc0e08d0d169a34da2e2cb0b09062ada0f7caf7009a07ba1ffc31307fd04060808b0880af015c57b401180222c320a9c70f02a50e1e3d18386837b06f457f447588ea2c22212c8710e3508de11b8424887708dc21d43d1813e0f42102c205160515ce5e185728b871fdc57f45bb910617ba2c4c0ab0fb5131e54a862a81a31b6406843c5898e0f120b7c16f15f904ee08f813a8b0f203c58140cd819a2bda0e8c1d115f115f64048b02896712cc581455b8fe22c32290c7f3161913963b88b08896f12dc5844459884228e2221c353033a1162181cb0d0606114a21ccb0d08862efc21c447188e22c02114c4e5160507b611481ec893f2c043fc849e8307060c57c423f847e14822acc80b160508e61a882388a2f21dc28b41cb83963ab2226c44d084d007600e801902c1) (q (ReplayFast.packedGroup 6 0x17ca2e9c29b0dcd0d161a2830c89772b1c2e9428989763a32143cd2b0ced072e56881ca820b1f2c303828705120af408287fe8b97160c24f45198db22c3223bcd7708ed13d61e385990f311316582822b050a1be21fec23f05350fee416835d0322060468683c710990c2e1ae87510f6e0ff216ec6d509e9086635a842283e32b5c11441af8d0219ca0c8c799061500c60328b07006200020c5c23d092e0862018c0310d9a2c2403286d9161a1cd458041659afe0b72032c0310db22c3435a86cd16022c2c23d833b08ae1194230875900ba082434786d50dae1d6c30b810f0f8a0644584818b124e210c374854d0eee2c1c032884f02ca0b9c274868914861cb426281f083172c1402e82090d1e00c435a86d90d9a2c045858b0d0c2e11ec08787c50676115c230846500cb2c1c20f822b02da0194034815504d20c9419181af075e2c5c1fd820b031605da0c8cb0d052a17a20c2c191030a1b221abce850f9503de3d7869680972c2443a80f680630d5c58680310a3220343ae8b0b15f2172c3d18b0108f613a4025871a8bab01543ee441b9236206420d45bb961a11a43ea416580f213a450a86e902ca19ba28cc7770ab22be2240ca0d071227e20b2c9fb02ca0f621abc77715a21c1423e40d98fa614c2018c03101b1069640d82a681b32c3456887f8806300c440687770ab22be2018c0310f462be2018c03101b22c243bb81a4861735dc6bf884b0da503665828b0704561ddc3828af90b9612041ab8ad1160a2c1c115829506162c040188a0f0c5a036214ec29d069d0366100846901b20d8c39743578e0a0d5a240c295160a0c2c10084690cc2120428c4459950616ea1ecc15d08b100c601887a315f100c6018833b161500c65808031161211a414a872f089a2be218ec7bf0c0d0b7615e83e7061900c601887a315f100c6583868f041201745808031109e2c2a018c03106762c2a018c68f1a4632846868e47160a2c1c1f7800b105a34ac33b860d099638c41ae84d31aee2c041ec83eb1e2600c47a48e990eee2c2c3fb852904220c743088ec3052a3a0c6d08d5f05b90c762a68777063a1ddc2cb8754863b08ac3a58af90b96175c2ea831d0d4e009c40087248ca735dc4248b008c23165c3aa402f9c7200ba1ecc3d90f462be21ecc68f041201745808b0b0c222c1a18ec2f9063a0c4c32e4031892e0f645688031108a2c243758652806300c40008b068d77030405e866e87b31d2c1ec403186822c141f88233006111de3cc8476887b1e641a2429d8d7610f205fc0bf0539213e087841f02d50b0e31682c2908f113458640f3908e03ca017c761005d21266af856f1091012e493804a909b35dc6bf8b01100e1b4c1f3884b9abe1022424c30d108f0f9c15e48458eee15341df4843817e02f402548418f461f1214ec0bd053907ee0fd84f68e6b125c37546078f96181c39a44779afe0c32239c47708e62c5a2c0cb0b0826160241fcb030b460f7207bc0f7161120f63748400906320ac6b083c28ecf08ac3b346e19c721b82025c777009520be234872e905302ac19a408f8eea023a179caff0db20bca413c31905f5203e58186d9096500c65828b0908d20c2c018480b89720f9c1e743d39c760f4a400ca5b14ba15623f8cb0b07462dbc1d347cf892e07da3c2cf3713a63ce21fcc3f90fe117e62fc8b0507de2c1a056c0ad160d09ce05382728e672c140bb82690df30c4c37c45f38fce1022017c7351c8e393a014c02f005205b22dac2371ad109560fe8254877b037c11585b4846f08dc3d987330be608920b5c16b15f90c366af8aff057a19c41f68d770811020e1158b0680df020c03783a285db00d441242dd96160b840ff8f2703461f9c1e18d690f6e1a5437783110f9613bc33184ff1d4a3aec33d86411e5e3d041e682dd04420bb41de806d1e320c3475b8ea11d1a1ebc7278e391afe0af433883e70811176636685d88e0f05fc40246f9808a14b2365caf9194217b412446778f6616640d143e5881216641f2434d869a0834300465b9616104c1c045958aba1c1a2c7ca1f0b29137e5848a9508dd134646d84df09a1066650f819889c31edc3c9435d8c0a18520ccc4e10cb500ee6bf8806806f00ec01b40e181c22b5c0cc41a383461ecc39985f30fcd066640087cf0be632844058833161a2c1c57c87cf1a461e9c69087851b423284416857509961b2c3db882b01c2203418988291c62343402481810eea1ecc5668ac7142a066411f80ab05360bf20ccc7ed0a7a35dc3498d8d0722163c38885fd0df2001410d8c8d09d2083c33b81c903321a04352805900e20d7420e480b83461eca3e7cca1105a34ac3e788010f661ccc0c08d0d0fcd20066d087851abe1dc23e7c7851b4232843c78d5f0ee11e3e41687888f0b32844168d5f037d0cf619e8b088ddb0f1c3cc840d1016343219ec7eb152a1bb419e477189921e123b2c5750c0a132c41588308ea315d430284cb0c2a20c2193c3271615086e416821a8e6b39ac39a46979cd61d42275ce6b09d5135634b84d48ec31a5c72a46958d2a1352370c6951ca91b4e6cb86d28ce3365c3c741ff83fe35b2306c1ff1add002e0ff800a837f06fc6b64605837e35ba2bac1bf00150f9630683e4878f18346b542378aea0f1a0f1c57503c5068e0d183c682a71b843024101861e040203ac0751601) (ReplayFast.packedGroup 6 0x1222011cd8d085a362a010c023004202b2093c09d013e17e208fc0a5016217e207fcb09054a04a2018c03101eb2c3436c81ca8183195c11b40bd8d86058205cc7991b421aaa059c437078a0ad2018cb0700621dd43168a0f0d6e02cc06380c10d6a2bdc57c80b9033e18bc2268ad7035e02f450787750c5a031c54a880501fe163c58585ff083e03d205ecb090fba0a5405485ba81732be45838af700621adc0598a0f0eea18b433980c701821ad45808277055e1f745848a950172145c1c4858f02720a945848a950c5a145c1c4858f16021dd409185c3029e055c05e887904ea054c17540bd87121dd41b68153068502e63ba8a0f0c5a031c0d7403181822bdc5858b07047e00c40cf8126806309345838af7160200c458487dd055e1dd2018cb0100620abc3ba4031849a00c458287eb160e02e43c08a0d017a093458380b90f020bf406086b516022be43d180310a2e2bdc3ee8b050fd62a542b38a0d1616107c3168573067625ec08f813b076e16dc0898715074e1584247821102f6055c175444b87120e62061c6050e721b3a05ec0c3017a113a05cc0c10d6a2c0457c80310a2e2bdc5838b05047e2c2c20f82a3087e112c155818900be0e84108836d01721a6c3ba41ab8fde05ec030c13b098d00c65808b07049a2bdc229824d16162c1c20f80311e922bdc02480e116022be43d1823f1c8e06040608517046a3ddc03082af0ee901861f58a951602159c57b8ca11d3208ac1f783131d861ad464681e30fba0ab43b382fd1d060624030805f09520a8c21f8da11abe0ea41d081bf042220ac35388d10f6e2364244821b0f66003c0d58e3106da02e434d86dd0cf21614248445396121f74157877488872b1c56681e087b7368464681e31a561ecc57b864708ee17f4363800504910c0e79b8f390232183c4e985c885370edc1eb424d9616030457b829b1602067c1268b06842f1cfc10b429b81822b5c57c86b507b5093611f81278a361fdc28f40c1824e09345858af7160e03041818b00849b1dd43168a0f018e06ba0a6c3130556020a060c24d01822c2c0938b0515ee0124189829b02160d4c297814c85372c2c583822b047e0c4c15581ed03ed05363668775077e0534157858483f7323457b87e70446348c2aa8004818307ec06080bd053507ee09381af03f62be2208c7750dae150c38b41fb9616168c56b805d160e107c0fd85a315ae0e1a0fdcb01021e0f740b58209045106be3ba862d141e06bc0fd86b6849b093405e80c10537283c14d4403803e00121fccc8d044a2bdc2048540849b049c12687750c5a283c0d7866d03f702cc0fd81ee849b2bdc0938b09160e08065828049063608043308b5d04990e9656a8586873b0d441a98082806310541a58030824f049c585437389ea35fa157c6cd0b110a6e3ba867c824f049c580847b021e0abc54a829b067618b42c783b703522c1a181c33f067611ec20f823f074a0dd41eb429b855e049c580847b06aa254c229897105ae1c1c14d42af824e2c0423d8b09067614fa097c35512a60c0a093ca0d15ee1b3419d812f152a1fac11a86fb024e0a8415184b7055e0cec09782350df62a54506897106e6049c57b833f055608fc58343738eea1aec14c42af855e0cfc155823f160d0abe3ba862d0b1e1aec2c486730fb6171c09c88d9029e11d4094833106da12a40c484110b562c1a14cc7db071204d62a1812911b21c82093c33b025e08d437d8a950d9a283415782b1024e04d4093833b025e08d41588d5f071e0e141578e990df60cfc14c8b06826b1dd4316858f03e61aec1ce813502ae053c58382eb95ee1b343ba85890fd6283417582fd0f020c4c08f84670cca037c391859307bd0a660c081e3037e20ac2ba83ed1aea133411a8e831eee0fac3668af700ba107c11c818b047e01540b38f49030e0bac76182fd0f020c4c71784d3023e187c2a286651a460a6469585610f6617e46d08d690f6e1aac72381ab9c72136418886ef0c0e13b475281aa823f0c4c3f58a95141a1ba420080b304ea0ffc08f84c685d710ac57c4127825e2bdc583823512e20b5c1c78385024e08e44ab833f047e01540b382fd0f02061c18983890dd202cc20042d78eea1f6c402423595a2254c1a3412f86761b3457b8b09052a1bec1878ad108b21eec17e8b06823f047c4e889cb0e7a1fac54a86cd02761e6c3d283b9066612ec09741298a8621dc11a412788562be2018c12907f10096012858b15f10096012803108f10096012858b15f1010602e84210d2205aa012c02505ae1ddc0188b0104322c2c09389271086249c2a686d908f60cec37384570546100c02087df02fe1b7a093c2d70db22c04585847b16120a54175402596160cec58082d70be6184432e8ec31d0601745858b0707d61b647bb877700620864087847b1e4e114c22b81a90fee00041508f49004a0fac0938da11a1a0dd433b402586ea2c04087847b160e06a422b845305421fdc7618b05083e08ac7bb8f2700220dcc1b88da1088619dc0b380251a1919de0e08b05160e3a641f78e471c623c4c170830b1942068a32ec03115ae08a2308cb0b052a0b5c36c8b0108f60baa2f9c2d70db22c04585847b16120a541754083810607da16bc7770062108a020c92708f6153419d86fb0dce0a6c160828d05ce0aa2012c041004a0b5a2ebcd0d0ada))))) (q (q (q (ReplayFast.packedGroup 6 0xb60048b07161208040378af9160e00e4016848508160d9440e868b07c2138a016c0f500122c1c00a8b0100722be458487dd005a2c2c20f816f00a1015e58583510fed00b60378a0d01ea0024584830f024a0d944fc80b3103a021436f8559005a014200acb0700721b343dd8b0716120024100806f01ea2c2458387dd0d9a00e457c8009141a2044249848d0ace1e8c11f8295061e27e41b280df099e06243128455022601ec03a8167008600545848295161611a419d80d700ae06a407e8743052d01ee585835103f2173203ac30f06ca12c4267818904d9019e0248125096209c2028cb0b08f6107c11f8295021210d4149833b01660a9c224807e807303d45848295061e16741e582fd16020abc3ba402595f2159c0c1400981ea002424c8b071616107c50781510eea00e4580847b021e00941aa895512ae0f5c2458af90c5e138c358806705a5009601c8b0100de03d4004849902ee2a545838b0b083e1adc507862d0eea106405b8af9004a1c0a01cc0f5001218d457c400982ee2a545838b0b00de1adc02687750c5a03d401c847b00122b5c028835512a625544ab85a70e8a1044250830103a21daa028c06f00122b5c50785e10832242440f838a80132c2c01c80f508f605dc58386b7009a0024028835512a604d4582822b15f218bc3b584a080a3002401c8177152a2c1c585841f00de1adc507862d01ea106405b802500de03d450787750c5a031c5838b0b083e05dc097803900122be4317805116160cec160807a80a32c1418983bd0d6e013425580cb05f5009636f87e312f60cec14d4009961600e407a847b02ee2c1c35b804d15a201d414f800906aa25544ab8135160a08ac57c856302fe147c3b584a0801305dc568807510f22c2c01c810f01ea11ec012812f160e107c35b804d141e1dd431680c700f62c1411580090d6a1d7c3ad841d0b5e014429d876b0941014635a8b0504560c4c57c8b0b08f60bec2548429036e014419d81070e9a1cca004cb0701ea283c3ba862d018e2c2c20f8177025e00e403a887900f62c141158313053e0024087847b0d6e013406582fb015202ac28f84230412185c3e281c702a904d631682d681972c2c20f833b0a5a097c15f407b952a18b42a384b70bfe163a03ac0f5161600e4583841f0676151c1ba872e801300e40978177160e2c2c20f8a0f0eea18b407a86cd026a21e419d8af9057e048c004856704221c9c466403982ee01bc31687751602032c56b803900f60744328807481971dd40bb8b010d9a04bc5838b0b026a21e40c68299159a2b1c3ba8a0f0c5a031c54a8b01014a1b340a880f506762be43d1834f16021e8c2b38775018e0edc09c815f0b8e0564152814f126e032c466434f92f61fa40bd85710236127a14cc55915f1074656b87db103212020c6c7750d9a162435b895512ae0634582831304562be417d85670f46158c25485de831b2a5450787750c5a031c14c40cb8e2a032a09ac775141e18b40638a95014a1b342c48b0b02a203d417e878106262c1419d87db0fd604d41c4897b076e04e42e382a508ea055c0a7827508c6115406f871507be2be425487f282ef2c240e88b0101ea04bc14a8b0b0eea05dc35a86d90bd105de3818af880cf08243e2861700ce05dc02c818c860308ac1de8b050fb60e220e8c0f5025e18d457c412f80de03d45858b07141e0c04580847b07960d3c097862f15f104be09784190bc2207c0e8434f86022c0407a8295160e1dd43ee80ab0bce0d3a1e5c29515a22b5c3ee834f961602a429d87f70e490c0607a8b070eea1b342c487dd04ee2be2147c6b1051d0a761a786b9053901be037849701e901be037834101e902ce11f81ee80df01bc0008b0680df01bc585841501ea2c242168b0b061e0a5423d83d708be0de40594025804a00c2037c06f092e03d2037c06f160e00020a1c8dd0a9612dc35f88790f0101be5808b09160e2be43d181431276168c037847900610bb618782950af60c0405581de828703d418787a3047a0a542bd83010156204401881de81cb03a42bf856a814b02940a140cb96021b342e5404195f224ec020806f0f8a1c7c0dd403995ae283c0a886830cfe1b6c3d8895512ae20843e380e4806f2c04585847b109e016c0f78039006e0bb406541ef9616146c3fb816683a32b5c57c85a3088901d63ba8a0f0c5a031c0a885a10d9a2b5c31c847d088207bc2d287a509ee0e241e583d913fd01be57c85a303a100ee5808d7507da00ea015cb0108f6043c28f882500ea00ac28d803500dd10de2e98b0c884b016442782090451106e28b8161084901962c5806508350a4e58682930a3e17a2216cb0d052a20ba032cad70b2e1ddc2958065043d04ce5428132878b07042ba84cd09a608dc7238b07044a1e646bf88070f261bbc18884ed0cc613fc1d68f411e5e190433d8ebb1d4a1f2c303864d0f86038c25a43638eee0d8a1bec3b712f50d8e2a6892707a10c0e00584cb1abe07fa08cc1190f0a079c18143439c620c2a0b2ce4703460c2a060c1e31a56030412484f502c902f62b686c501790bae56b883e856b0df41b1845c849b0df41b18456842b25541b241cb812a025c26741af96160cec26b81a786ea0f5a010c021079d058636a863e81631ac434d409f8eea027c058821482a71ac40d3413b8ede13ca010c11f0042) (ReplayFast.packedGroup 6 0x43ee82fd045613647a48e8310f20bec18884a901d6052c1ac858b0d5215fc2f18c8d0cde0f1c50a803b1c620362032c77515a2188c1a340399616107c0d24031960e2c240188af900722c04585804188d20a5419d803680731b343dd86350fb900de2c3862f05c900c62ce8b0b15a22c2419d842d16022c1c3ee82af0ee9009610d87b2802b1dd42ac4009801203d45858015004a1ddc01b803909322d9c57c85170b1611fc20d804101be2c1c20f80cb00622c1418982ff043e2c2c20f810f041205ac1378088808303d40048037004a005401c849915f2106c5b38b0b021e11ec583841f019601940048b0700de03d401b8af9007212640658025002a106c28b8b67067a0c3c0204065960a0c4c024822b05fe01944398099067618c2032c51700ca02540424039804a005457c806701ea005457c8517007200dc5858009160e107c0188b05047e015c084814c80cf2b5c20d4039804a005457c858b00722b5c49d849c80732c1c01b8039160a032c0334065822a05a2030c39d05f208c4158405195a2154a01cc037004a005407a833d160e2be421580cb0fb900de0128b0110222be2012c0151616002403780f5160e08fc20f8037160a283401280570a3e2be428b8031007212645b389f90e520d540d782e4807301bc07a801516162c1c20f8037160a009457c8517006200e456887288083283458580f5090227e404b859f06aa01ec17f82290a520824135884f012a138a01cc0f516162c1c0128009047e015c28f847b086d00c640e86e907121894028402581ea2c0457c8635004a2cdc5808af90ace00dc58280150856145c03086cd0fd628345858b07083e002411f8a9501ea00c4020881d0dd20e240c4862508aa0aac4bd811300720bdc1db84a902ea1fc2020cb0508562cdc187814306322c042b387a30a2e1b343f58a0d152a03d4200855108ce01045db88730de60e5c25481df0bbe03b407783e30c3e0e7c4bd40419602159c3d187eb141a0ffc08e87eb141a0fd41ff88bd117e187c2ef836c804b2c0457c85670f4600dc58280150856145c03086cd0fd628345858b07083e2a5407a802509322d9c0e5838900821ba431284550fae0cec4bd811305fe0edc25487f10e2a05d2020c06f01ea00945808037160a2be400a8517008100965808af90f4600dc58280150856145c0308009160e08fc07a803105da009458082af0ee9009617c80651602159c3d18b050856145c3668a0d01ea0bec17c8143104612a443c82ab0b3e00940c48563071203940d5836c80cb1db4155406196020184157877480c301bc07a8037160a2c0406f8af9002a145c02087eb141a0024583823f1616018458280df16021fac5068a9506320c3c16d82d50aa2119c032873d0ae20ffc152815710e60e5c384870d12f6255c221828e80cb2c042b387a30d9a03d424f8039091d0186030804d0f52249406f8b05141a15ac2b387a30856145c3668b0b083e03d401882fd10f20a84155851b0312042c0328211028e0e8414b857103c203a449e802480cb02640a9836c80c32c0457c806f006e2c1400a851701be01940378037160a005457c842b0a2e037c58086cd0fd62c1c004823f152a03d42ce8acd0fba0bf443c82ab031201844aa838901621ac42ab86790b0a1fd42614061960a2c043d180df0d9a1fac5068a9500c216cc06f8b010d9a283454a89fd0eea18b42c781dd0246056c3a083b880cb072c24040418932072c240403986761c541ba85ea806f2c2c5838065001201bc07a804904562be401c80cb00ea0bac2d18425002a10ac11f80570a3e043c23d8313083e08a4104884f008203d40048b070092019457c8039019601d42d182290f46082417580150a2e2c2c0878313103e208434686df031212c401b40418f6201dc1aa848b00820f5a03bcb0b083e1ec44fc836100ee094402082630745032e00480f500ae042402a40b784122102044cb0b083e0cec15f4075802a01bc0048b0706260124115803900ca03d457c806716ce0bfc585841f0a2e01ec03a8b0b083e022412f852c81132c2c19d82be810b2c2c35884e30452082442782670a5901ee58580f506aa25544ab85290d62138c13782290412213a03aca0d00a21dcc4fc406781ea002418983fd05f901965808af900721e8c36687cc80732c1c5858009047e03d42ce8ad115ae019402b8039084d01965808065055e1dd2032cb070b3a2c040188ad7045603d457c87a30d9a00545668ac70626002411f8a9516160bf405d8309055a0bec41188790312042c1a984a90eae1ac407880250ba220ec15d817b019a033c2fb85f5039a073c04486ad032a11cc58b83b1035101463f58a0d152a2c2c1be854680730d441a9814c805b0c44277402b839a033200ac06f00122c2400a8b0700562be456b816100ca0802015c0f516120a545838009047e00ac3668b0116161b64149402b96162c1c004823f01ea2c2414a802b12a600b457c80150b462b5c1c3402d85262c02015c01515f2168c5858b07083e002411f806f15ae03d45848295061e00ac57c80150b462b5c1c3402b9602015c175802b047e049402a8067141e1412015c51d0055005600a895301ea2c2414a8b0b00122c1c11f8293005a00544ab895516022be43588386805b00e45834015801203d458380151602015c016810900a9)) (q (ReplayFast.packedGroup 6 0x2c0a042c8d709a1004e009827280a301445814015802a2c0a03fc6cd027501ee0c28afc80ef1c3c586407582522c22038c3a5160501a610b8b0080cb213c57e405786720b3a022c09f15fd010e1758b02806f1cd45864035869a2c2a018c5d9160500ae18e8b06802f08dc1e34011961a21d45858b0d15a2045c3e484830071002605e843a800f001c58682b8800f00ac585833b160e122c20f843500ae043c23d81a915f21dd40038499091a124c31a862f0082035c00480a7166e02ac02a82ef05a60f7408482090a6a02dc19386170e66024402c8029142a024c0b6808d03aa05f4034808b03a613a4064400980562c2c087833b08f62c1c0d4800716ce2be424c803706e20dac3178635091a0044582800900562c2c19d847b160e001c2468b6715f218d424c862f021e06a401b836b06e200442c38f770eea1c0c36a849301ae3684020803100023d241d8848b086a3a6420782e10a2e0fac7898a150dd2011408480b300fe00e40bc8059008601c41458291002e148c2b581cd036a13a401a40459c8e38bc6af84c91d063c9c7618d0d038206fc265822f008a357c68681c1037e3a0c6bb8f271d86008c047856d05ce1a4c6918c8d19420f12022c7bd09b20c44276866309fe0eb47a08f2f0c8219ec75d8ea50f961bbc3db823706b900d601a80d280232c2c08781a90762107c20783130456021417f82590646011403d4007960e00c40008f490eea00ac0048b0b0676122c21a80db00ae3a6423d8af9000e2c14717801101523684157844d1942147c213842d105a0b041468d0d1abe3a0c27281a3037e18543a887b70d2a0c447238074802300446bb8b070fba3a0c0038b05142a38bc01880011e921dd4015800916160cec21a80571d320b847938af907d63b0c7898da1089a3ddc6af84c900ca0ff468681c1037e132c1178e4700ee008c04786931a461edc69586950dde0c44082853080ef070474183eb0f7a08dc185406580123ddc17083eb1d863c4c3928495047e04dc68687bd194207040b24011960e00ac0048435000e2c140188b0b15f2019404f87bd1abe3ddc3ee8e831c5e00047a48e9905c23c9c1f58ec31e2600441fe8d0d1c8e01da008cb070056002421a8007160a00c45858af900ca027c3de8d5f1eee1f747418e2f00023d2402b8e9905c20cec79383eb1d863c4c392823f1a1a391c03b40078eea2c2c583841f0056015c087833b08f606a457c8031062608ac00380a9055e113428f8725085a0b04146845700220b7c2328371010a094c12c8a1501561dd4585810f03520ec420f840f008a02bc3ca8039064e02dc0eb81d908460a0c38087d0800f2c1c650882d07de08ac0708313006200047a4802b00122c2c19d85290422122c21a80db1d320b847938af907d63b0c78987dd05fa0bec741887907fa12a42ca8d0d1c8e068c26c8311000e368422680751eee0d0a042cb0b021e06a41d8841f081e0a04142807b8a460c9a03ac82d0346181430a8d771d061dd41f58ec31b4211343db8f770a62357c18e8d690ca635fc11182bd191a008c03a40078eea1e8c2b383310d4e236c46b8aaf0e4e027c152857f0bc619bc5048a130af2079c0034077838206fc2ba83ed1b4216d40f2406f8e121c2c1cb403b958e1de4508844680572c040158af90c6900ae58086cd005616243ba402b9d3200ac7178b0500122c2c19d806f16020fb46ba803107d63b0c583818b047e1f747a48e8300f601bc583823f161600ec21f833f055500ee57c8b010d9a120c08e87a3160e1f740158b0500621e0403b852700562c1c2418b0b15f22c042b386cd0f460a5c08e806f00121d0c07e8005191a00ec03781810f66328410d403b83c615842fc87dd1d06062c7a48e991c5e00c41f58ec31c8e00ea03dc81b00f60aac19f84511b42078c6af8f770aea06fc266882b045e1edc34a809f06221ef429887cb1c8e1bba03dc7dd1d0600ac5828af900621e0403d8b0107da35d40f18575099a0024585833b103601bc0c58f49005638bc582803107d63b0c7bb8d5f037e20ac269809f0f7a391c26c83110a621f2c41a86ee80f72c04366827900ef145c568863b068e012c2cf84fd09b6207429b403b9eee2c041f68d750aea1334302882b09a6136418885310f961bbc01d8d5f1ad100ae583806f047e08ac004840506262c2c19d831716022be43ba8635055e0c2417c80bb055a03ec19f810b087e10cc40881a90726035c015406f95f22c040188ec30eea18d4157806f19422c1c3ee8e8300023d2458086cd0f46159c3ba8b0500f634340d1800916160cec71780651eee07041f58e991c8e021440d87bd00ed0216741807b16020fb46ba8d0d038215d426686051056134c1f584830ac217e426c83110a621f2c377803b1abe35a203dcb010c4e1cf433a811b05e901de7bb8b0107da35d42ba84cd0c0a20ac26984d9062214c43e586ef0076357c6b440758a9a249c1e8854e80df2be458086350eea0abc58380310fba3a0c0008f491d320fbc0378ca101c201947bb83eb1d860024585833b1036391c26c83110a621f2c68681a303822c043d186cd01861efc6d088110d5632340fd83c70f3215b4002406f9a1a070465081a30c0a20ac070831300622be458080651eee1dd415786350ace1e8c36683eb1d860024241811d0ac217e474c8b071c8e) (q (ReplayFast.packedGroup 6 0x164284809f0442024c0748f371e720d9c00c89d5017e018a02ccec30c26090a00cc079160e08ac57b860f07820dec00c40419616051c0c58b0108f62bf408787c5037601ec583841f00ca016419d804080f706945818af715fe1ddc0c58c8b15f217b4650802503c636843a886050c2a1edc2c580671a462bf46bb8b011a1a283c31680c10ce6031c26a807b041208a45638acd053a357c00d880b15f22bdc2c5877705a60b0c71886e11d863c9c03c8b071c8e0fbc2de80f702c205647418e9902d901ee0a3818b16162bf4412831f160211ec08787c503762bfc57b8b03141e1ddc31680c70272069403d849903562c242a68a95022a0e5413a8699066d01ee03c8b070456283c5818af715fe1ddc31680c70ce604e40d28af90b162bf40c58b0b08fa149411486d712aa1eac3cf862b13fe05040a2815d07b228ec51f832d093601ec0aa84a9119223440b185c482b3051c57c8af70b161ddc1698b0b052a05620d5cb0b028e062c580847b00ed069657f8af700a22be2013c0270a9106561dd816c80cf2bfc57b8af90b1a2c0c56b866b15ee051c57c8aff034a062c5808067161206542f48b0a834b019c14a8b08832b2bfc57b8acf16061b642be418d804a0dca0c5caf715fe204c57c4137871204da0bbcf3d02ed04be0978af68307357c1e141378cb204da0b7c6ef0f96020411384ff013e088404980e90dee19ec12d8ec31d422b5c3218da30f3904a63e5812881971424065416d82de1f2c040867b04ba1e5c3218ea10c36090c284809f03060882004c1e3004a1814058801709a61edc34a824502da3ab475782cb005e23b400440d98102198c33d80d8830b090c284809f032e060e04980ef01d1036637b80c9012e03a406c417d8dea01b2099caf909662bda094c4ff0102027c33d82210dee03a404940f3825203ca009caff0db204ca006c00d0025037e0f180df01d905e63c7882d050d05de7a183d4812f3d0404b40e99e8203a20bacf1b1e5505be71d8760813f3d2404f40bd900602f20b6c311017905ae40184ec82cb200c277416189d613ba00bc0170e31056e3cc8718824b056c09240838626020a08bc1171619019e0338b0281fb00941fd40f181fa0dfa00dc01b01e100e601c8afe82bf0f9415b407f80fe2c0a0adc0250dd90566234838e82af14cc305415390e21bca05bc565094901b67938f1b1e563d0c03680b6826f04dc0b4414f9612283c54a8142829b1f8c26f414b8c1613ec159414795fe2c3457c805115ed04ee57b854d0f0e01e44f1823307e21d4c09d8143961215340f48753055103e6115830701f104ee152892102760b8c256866e8277177423741398f0e1372082c3610cd1009601280ec80f301e45834073841201cc10c407982722bfc082807916050416585810515ee2bfc35a813b09662be209dc13b020a050c0ce819f15ee2c0c57f87770d6a2bf420f810f15f2162c211820902d6016c0f7414395ee2bfc580881315f104ee09c8b0d10ea2bfc5828b0303722bdc2a681050d6a1f0430c81db15f104e657b81050d6a2c0c57f8777027220342ac8af882732c0c5848aff020a2bdc09c813b16a21c142e08077161504ee5808af915fe204c57b413995ee2bfc586805115f104de31e832e820b2bfc57b8af9020a2c345818ad10db21ddc2ac4135907a2c12097c54d0d3d04a600b8d7e818b2bdc584804b0a9a249c0624105825204bc581810515a20a542f48b0a825f2c2c0948b03020a2b4424c8b051612047457f412996062bdc57f877716021b340948b0315ee162c57c412988461e8c57c4079960a2bdc2748777124e06e41ad8078824b0d14206411b9602157c39f847080972c24493804a82172c2415289270a9a153c0bd82a30ff61bfa082cb0315fe041457b87770db2156457c410595fe2c140858af702362c0c0dc8777124e1534585847b0676115c1208469020a2c1457b8aff02162c0c0dc88730a4a2be2082c3770fbe1b7c39583d115f101e658284e900f228540828168823b11ec19d8077051a06e457b8777124e153416083770fbe1b7c39583d115f1046e5808aff15ee0d2457c41178a360f22085caff02162be40288af682172c2457b829515fe2c2c2f48b0110262be2084c23d0c05006e6458ca101ea0f9200cc01900360552082cb05102e0b1a07ecb0507e208b40fe827f04ad03ee19d8b0a81f30c8c17d40f1991603c457b40f599161b2c57b40f195f232842f682b681df0b8458540ed83c61e22075c60d0c29032e7a480ca81bf037c11b40e99e920f32072c0071605038e7a083d4816f0f5405b40d381c606542fd40b7812e034a020cb0b021e11ec1eb83a90e3d00e639e878a8023362c25c40078082001c57c842b160e131407285a310e22c2c3e4810f002202dc0038ad7002a2be2008cb0b002211ec01c40b78d6a1b64586847b016e07c2072c00715f2168c56b8387160101c624f8561076a1c52020c007008201c457c40df8b321bf206cc093032d034e0498220819f3a840938642804b068c2cc802480832c24586800716162be456b827700822c02065c09f1e8208841e680928193190428340bd9d4a13c2059cea51d79002e00584cc816315d426540af8016132a052c4c90995027e7bb84bc812f3ddc26040939eee12fa048c3db160102363ba80f881170274052408985ba) (ReplayFast.packedGroup 6 0xbc58280e10d2a1b8479383eb160e0fbc74c816b1c8e03cc040801900a5045e57c844c822b2c0c0038afd022a045c08a8b03000e2bf45858497069611ec3fe8af90f4e14f208bcb0d0db21d1c57c4115960604045828233062602ac17c84a7092e2c3436c8af90029043e04981058442129c0cb41019606001c57e804315f100360808b07160a2be42268b0916160034253862f0bd1003658681f504560c6c17e800d0dca02a40ce811682032c0c0038afd00862be207ec4a705f103d61668afc81e71e5c023877f0c85013e582804f01c72c14189804904561c7206ccafd0a8a040206ac5b1029d022e3168775011500866508af91aee190c0108288817f12e46af80be81a31cdc0b440cf960a035423a40b39d0600bc2de8e831612020405980cf06dd031e27386a30aee031a065c2150a2502363f3806480e32c1c5808127023e1ef42fc857100e1007e273808c802f056c00b801f0b520012063c4e70241031678985f90c9e04a2060c78f1a422bf4686840d0fce1e32057c249015d02fe6508d0d0fce175c05740b199421f9c6468af907f215b41f384b9015f328457c84090806057a042c3af070101f630d86bd01c501ee03980ae80f307fc057407381be1832033c1790c19019621e830c808319ec121804080c70534584405b961223643b440538cf6097430d8184808f0f4c1444027808e1c4412a87128027024c017869d01d1002619d828c8003004c0a3849715f22bdc009814703162c2c1a580091606162c580847b00020a5457f87870ffa11343aa861d004e2c1a004c0011616004c57f8b03060a04ca000c1470026125c64581e315ee2be42f68ca1004a18140c586151b421edc58180531d062c24585814700260d2c580847b1aee3c9c03c8b0700022bf469087e10562128415182410296002457b8af903162c0c585814700260d2c5848079160e000457e8b0108f6014c3f084a104820ac4151814b0d32016c57f40099a1a3a647898aff081a1df41f582e1023a11fc02180f3079e357c71889e3159a2b1c76183d3051200bc00481e902761cc47508663072219ec30d84ff040e1bdc0be405b96122be43c3862d00b605240a781c50aba179403e892b124216b409e86a508b6019c174405395fe113457c4033854a1abc04240298c360f4c1448ea080272bfc0098af9028e2bdc0328033031635dc6458af715f217b46508025160200a458580631abe15bc0a3833b00261f8423d845704822bfc0298b090a9a0fac7418079160e08ac1f78e4705c23c4c0f186050c2a3c9c1608e991606368423f87a70b1604743db8751041e38c43c9824502de008c0e482a90632011a032c49908fd00ce0318af71616051c57c818b1602004c57f805316120fac7418079160e08ac1f78e471916078c2f68ca1004a181430a80b11a1a10340198223032238c411d87930dde1f2c01682d115fe2bdc3c38147161600a419d818b1602004c57c87e108f6115c120805316120fac1708f131e4e1b9c1608e990102089c27f809f0442024c07486f70cf63b0c2c68915025e0b640a185db0209018e57b8af90026203c57f40538fc20a5440785e880532bfc0098b0b028e062c580847b1916078c57b8af90bda328401286050c2a02c47938079160e391c1f7802900a62c24741833d07d638c426984d900ca3b0c58187a70b161ddc10c82d3041e36843db86ef0f960594031807907de3a0c57b833d1c62322c0f18af90bda32840128605031618546d087b70dde1f2c58483eb1d320202031c67b00c6097427f809f0442024c074807304920cec6908457083e069a031c079160e08ac5858af71e6e3ce41b3860f07822754031837b050a09ea039c0590c8616f46af812480cf24f458c406595fe2be4021801280b7283c360405380522bfc0098b0b028e062c5808af715f20a5458187a70b161ddc10c85e880532bfc0098af915ee034458140199d323a82009cc8b03c62bdc57c85ed19420094302818b0c2a02c457e8d2301ea006457f80fd0476019c0a380131b4235dc0c68b01161600a46af801b0ce21354581858b16ce12641708f131d863c9c03c8b071c8e0fbc33587bf1d3217a45848e8307d600ac0b580d880532bdc0288af88027062c6bb8d2315ee2be42f680191616019c0098d5f00362bfc02d8b0907d63a0c64581e319420094302861501622bf407a80fd04760b847898ec3031a3c9c72387931d32091433184ff013e088404980e90dee19ec040802b1b4219c2009c06715fe016c584814710ea2c2c19d818b16022bf4087847b15f201e457b8b07083e08ac0838b030b162b443bb86d9002605c433582f302e603143e2832700a609a401483190a59016e0a38b0b0676062c580847b0a7e2c0c0138b0680332bdc5818aff0eee006435a805b00322bfc5818067004e2c1a02dcb090a9a0efa020c25d0195009e03c818b1602051c1188af715fa1ddc039819f033a2be42c58b0b021e19ac0f7849900b6009c0f540198082082457b8af916062bfc3bb858b05a6062c6458ca115ee2be42f68afd1aee348c07a818d1b4201ec0c0830d03c6009430286150f6e391c3df8079160e0fbc02082090ea213540d28b0315fe1ddc2c580671d863c9c585801903162c0458581a5028e11ec03b401996123a0c19e83eb0a9a1f2c0168e310b7a190c398867b04ba)))) (q (q (ReplayFast.packedGroup 6 0x6640044127862e0002092c53b000103860708000824320cc586411f87861dc42704047808e0232024c049075504765818775102904160558aff01d32c0c57c87a30d9a14f204fc6f7012713fc04f80e90126041208cc2a3101101e66af8aff000e348403c41179abe2bfc0038d2103fd00260048000812701f4049400d80fa003207ec07d01f9010603e804080db01f4036409f80fa027a08ac07d0859043e03e82b4820301f4126407780fa01da07cc07d0b7500de03e803681e301f439240eb80fa09f2072c07d0bd1038e03e855a81b301f429040d580fa1b9a064c07d0e5d031603e8368818301f419540bf80fa115a05dc07d094102be03e845c814301f4164409b856601f204bc01515f1023674c83eb0f21022e4e7858e804f009c000407d96062be45688aff0b0d01ae000802715fd00f609680a90079018e65080ae80c304dc04a86e900a1016e151887105f9014e580809b00d501462b48538809f04c4468404d92221e02024c1b3074d001e00380008087068c57e8d21081a0232014c0e500622bf2003c0071605003637b800c803f028450f801e804f2c0c0038afd00862be200cc0091606001c06c4017942a031a009ce470055003604b85b901a900260048b0d16062b4400c40099e4e2c2c5828b0707de003458180e11c62001c6908afd1b422d9c150829f052a3a645848e8307d62be4650804300ce3b0c0048b011aea20ac3db8695048a005c0ab8013160a3a0c58483eb1c622c0c0708695048a2be41f6800715fa010c7618ca10f1e2c1c7938b0b07de368411a8e470dde1f2c17080810082186c75086430b7a0af46af856e80273c4c170866309fe004c04f8105012603a437b867b01021f2c72386ee802f003474c82951d062c241f58e3116062c140708da1000e34846508067001220ac3db8695048a2be45808813191a1b341f68afd0e9235d40218ec30f4e0a8c5b38b0704560c4c7938b0b01821dd42268335057a16242cf802f05f60204254867b04ba005c57c85670a2e1e9c35b8a950a2615fc045883b02f5005e78982e10dee032404b8105012605dc2dc80bf0051004e58186cd15a21d1c27c834680132c0c0038ca10f1e2bf457c800d052a2c241f58e831d320a7c15082a316ce2c14583822b06263c9c58583ef01c238c46908da108f6005c028847f10261f846bb80eb00121edc34a82450026055c0138e8316120fac7188b03160a03846d0800719421e3c6908af9102603ac3db8695048a2bf43d3858b041e35dc23f8acd158e1534259805100863b0c7938b0707de1a643228e470dde1f2c040804915f22c241b38119054a11b403186de8093010430d8ea10c8616f415e8d5f0add009e78982e1004e357c2b78e4702dd004e0068e99052a3a0c58483eb1c622c0c58280e11b42001c650878f1a422be400b881301d61edc34a824516ce2c2c23d8afd0fc200243d3858b041e11fc25980510eee010c76182a306262c1c6868061081a1f9c78984350cc6004c4f189f501e207a41cd818f0dbe016c0bd40179606001c57e8af900863b0c6908ca100ce1e3c006829516120fac7418e99053e0a845b38f2716162c1c58280e11c623684646801702ae0134568804f160601345688b05001a2d9c585829f05422c1c646801702ae012423d800715fa2be40218ec31a423284033878f052a2c241f58e831d3208ac1898f2707de03846d08e4709b2091421a84050676060c013876b01c61ed43db8d5f08ae19541bc8249035204940d6816d1aee16fa027cf13086a060c07187b71abe063c32a86950492091409286630dc2004c2d480c4809b2c14646801700922c0c0038afd15f2010c0068b67160e08ac1898b0b07ba02ac07c82fb017610d419d83170a5a014c02740179606001c57e8af900863b0c6908ca100ce1e3c006829516120fac7418e99160a0c4c7938b0b160e0fbc0708e311b423434206844d0fce005c3db8695048a391c37787cb010219ec12e807d1b422c0c0038afd1a423284033878f15f234343f380170f6e391c0068e99052a3a0c58483eb1c622c140708695048a11343ba840d00863b0c5b38f27160e0fbc31481011606001c57e86b7009a003457c844d0eea2c2c23d80430f4e2d9c5828b0704560c4c1a583f10ed614b4127845706f21ad432d882904be0bea080c435000a357c21d819480fb3c4c21a82e100261bdc07884ff1abe025c32a8065077604142de84870512024c288807c81fb025c06ac177021d0216366864a80272c2c79382e109fe357c04f806500260412030cb03000e2bf435b877501a900662c38af8801b0034582806106262c1c1158b0115f20062030cb03000e2bf40218af880332c0c3668775002a162407e400d9606001c57e8019161a1b640308019161a003458188750f8213e457c40618e8e2be200ccb0b1606006404284a715a20182042c0191606001c57e83dd15f1018623d8b030eea001c57e8af90f4e0864373401996162c1408083130156045c00c84a700c100665818af90b1602ac5858b0502020c4c00c804906760c5c583822b05fa10d417f852d0926013c191805384ca097c0e680848033045c58180071a422be42c580ed16162bf408a81011d8600346d08d0d081a00c4317822508ee35dc65085e91abe3a0c1fc8da11606001c690807301da08940ad87b71c62) (q (ReplayFast.packedGroup 6 0x3c4c0138ec307d63a0c74c8da100f22c1c24b80571c5e08bc6af8117069604241f98d0d0382348457e840d0dfa0f0c3db8695048a198c27f808f001610d4004822500ca00bc040867b001a000c72385bc807f142404e403d806e002e0058afd000e2bfa005caff1b4235d407a8d2116020fb4005803d0002009c24b8b07047a0f7c08287831c5e08bc0858009028a0bec5858a15053e0a8408c8ec316061d24366834b08263c9c04f8e8307d63a643d080191e260b841f48d0d018e103429e81c1044a04f40a08789170e1f943ef854f018602e421c820501461a5401781490d6232340408663194619ec27f83cf008e003201ec0271d862c0c3a48b010d9a0fb40048b07016e2c2c1a584971e4e2a7c5578b8b0906027c741810b07d603d46908e991aea368400084a9064a037457c8ca10a2e12cc416878f00ce323441887650f6e00f408c8873015e357c2b782bd09aa091401d85131c8e3c4c01582e100fa1194331808109fe034c33d80fb001900f6581810b160e2be428b8b01016e2e2c25480dd0e921b340048b0b0696104c55784830f4200ec01f8b030216002401d8b010d9a2c1c05b8b0b0696104c57c84b30a2e2e2c25480dd064a1d2454f8aaf0906027c3d08001007a27ac4ee8a2913ce27b404287b900fe12c41dc82c508d60cc4027843102d2049c06b813f019a033a01ecb0302162c1c57c8b01016e2e2c25487490d9a009c004823d16160d2c24b84130906027c07a87a100020304152833104221804089849f06be15c402e87e50fde00f40a080df062a062415580af03361f3a01fc7750052285401f89f1018e0cc436887ef0c6205ec08980688183039c57c40b7821603d45818b010f422bfc00486cd007603042548af90ace014c23880dd0e7609d446780b706b103065838b0b1606125c085809f15fe0d2c20980c1004e08f400083df05420a7c1f440c1847a2c0436680090f4214f450a80c7018212a457c856700a6167c13a835881832c0436687a10a7a02ac3a480090276051458086cd018e046c3bd401996021d2400c40b78a02178c05b409f82162c1c11e8b0316021e8424b8001052a2be42b3876301ba027c280811f052a125c24180c0823f014c13a83590d9a2bfa085cb0716122be424b8b01047a000457f80270af602ac08e40f5800e2bfa04fcb030f4200041c6809f0af5032e58380ca81d32c0c57f8775161208f424b80010aba152c099865f023209d43b180dc81972bfc1a08b0315f2032a06fcafd0f4e03d42b140cb96161604209820b07662c043668048813f02ac59b810a81272c240948139011e09d40a140459e26027a016caf9005a2bfc05086670d0e001c28c86850a2e2bf42858608805b00b43d18aff008a18ca03bc00701962bf2022c02d014201140a680a115fe145c016800715fa01dc2a286e9000e2bf42a2818f014203a42cf86b104ea02643f7817b003d01de7238d5f014205342158da1161600b457f8813191a001c690807301be060c3db82e11e2601dc0008b070fba3a0c7618f271d320b2c08f82450cc6024c37b867b010236841f6802b057a001c69080df15fa1954206843d1942092203bc02d15fe02ac08e402d805a2c2c580847b067602fc03b84a70c5d01de58080a1029a10ac5858aff082e35dc08b869300f236843db823b08f600b419d80bf000e2bf43f08c8d01da191c26a8d5f05c23b0c7938e990caa0b2c03b8e83048a391c01580810082023407984b919420ada016c14d1aee02842158da1029e129c57f8d5f022e01e420b86930f6e08ec72384691d062c2c1708da1082e35dc34987b7000e3b0c7938e99059600b42348e8316160b846d084171aee1a4c3db80071d863c9c74c8655059602840978c8d01da15bc08f82bd048a00ac0408041011a03cc25c8ca1056d00b6789802d1aee368401582bd01da15ba016c0810cf61bdc04983210f2600b20a7c0a1029a10ac74c8b0b160211ec6bb8da11d863c9c1658aff1abe045c03c8007082e1a4c1708b6d08d21edc741823b01da15bc15e84d5048a053c789866301261bdc33d80130101053e0038afd07ba167c5838375042a06a427186df0bdd05360048afe82970fac3ec4149805e00b2053ce99014d03ee00d80fb0119042e411810482072be43d0859f0a06208c08240fb897203ca058c7a30ace02c207cc0071a420c0a04fc2e1013d02f65818363001101d616280748153001c57e84e315f1029e0b580bd07d60d5a018cb0b052a001c57e80311602039435a80a880071ef40018102810b001c0428afc8143042c5848469052a029c57f80fb01f202842538b0b08f62c0401440f9814e2bfc25386b50153005457c40a795fe2c1c0858b09052a0004187802705fa029c05480ab01f22be4580811c82172bfc57c884681fb38c41c18e2e813b05d407e80ee80970024085804a8077249401d401f8012027400f41478ffa2c0a0a2c911104d02c6241847b091d01c6058800080c701c4004401b80c6006a02dc05b0ccd03460688afe828720e4004414188ea002209ec3290011014e04a80528277054c1788b0c809700240258b0c81ff03fc004403d848e00f2063c0c7001101d603a80088273173c004413783c20022099c4e5001104c625b800880fb0cec03e86f081e703cc583402980520002097c33d0011023e04780088253) (ReplayFast.packedGroup 6 0x1edc37780a70cc6011433d80810f963a0c018400f817a012a001c00315fa001c57f4003960a2c2c001800f002e28a451980a10026249448f847b16022c0c57c80b10b062bfa009c017160a004c40e8087012a003c5198b031616000c23d8b010f4202843f58a0d026a119c05a8213158e2bfc57c81370161005e5818b0b000611ec58086cd15fd004e5818b0b000611ec58080130d9a2bfa009c00f145228cc5818b051616000c23d8b0101421fac5068013158e27a457f8af9016204dc2c1891f08cd004e009800b001e28a45198b03160a2c2c001847b16022c1c03580010f761f7457f80a100762a5410e807500ed004e0058b03160a2c2c001847b1602129c10a86490026166c57c4013960a002c2538b0b000611ec580807715fd003e5818b05001e25544ab80130dd22be4028401381422c0c585800308f62c0437181f2801f2c14585800308f6120c00780a116062be428b8afe801f2c0c005839900a62be2006c00b00d63b0c02080ee8007004c57f800b16062c1400184a7042a2be405487a70eea0222001caff000e04bc64680ed1b4200343db8e2f0016045c00b822f0d2a3a6405083eb1d0609146af8d2116062c14585833b01de391c3778f27160e01ac761802d00362bfc003812f01da368400687b71c5e002c08b8017045e1a5474c80a107d63a0c1228d2116062c2c19d80ef1c8e1bbc7938b0700d63b0c01680191d06002c5818b0516160cec74c8f271c5e2c1c0358ec3033a017c0078749035216f405983b50006010200cc01d15fe151458187a10d6a02845828b0b06761fac583806b000200642a286b501422c0c5828119055605fc0f98775003e18b4068836d0fde170a00cc0af018a0dd411c81a900aa044c0d6804d093e008417e8019030e2edc13a813500de02d43f640218b56059c0fb817f04ea006200ecb01020e02b43e580810082023432185bd081a2be465080908037035405d811905420a7c1ba846108ca04c431b87cb0102010404686430b7a006c1f686cd0a8a0af42b78d75021a2be4075851700c205fc3ba801f0c5a0db409187ef0ae1006e5838b0b067601ac6d08001160235dc083810d0ade16ac02a82bd0ce20c2401181c307ee1d3406d801a802f029407c8d60802b009457f84770d9a0052009cb0b0026129c57f803080270a545838b0300d600043ee8aff0156049457c81470f4e14f2006c11715fe001c076818280172c1c00584971606000411e8b0b001a046404d86b515fe001c0138afd15f21e9c009857b015614f2009c0130002003408c800b161611ec24b8aff004e2be404d80071a422bf43f08ca1004200740488b030f4e1ad406c8413047a2c2400b8e2f0626020c142805b006a08340d887b9022627ac1af40218026002c5858497001a046457f80070002009c650878f01b2032c3898647004200dc0054021802e38bc0f68082802f00bc006811900162c2c23d849706962bfc01380071c8e16f408b8d5f1b4232843c7877107861edc34a8ec30192013c0718413047a3a645848e8301660fac0a4867b04ba005c299820d0335005e58483eb1d060004006811900162c2c23d849706962bfc013800715fa004c7238d7701362be43f08c8d1d863484064804f1abe17c47938e991b42343420680e900e200842fc850d011a143c121824b007d004e000800d0232002c585847b092e0d2c57f802715f208f41ef84a9000e2bf404d86b501b217c458181ad0ace180401a80dd0422175458482750d4e1dd431084ae801b2bfc0058b0b08f60d2c01784971606001c0048afd0026032405f829505420a7c27d8a150d6a06745848167011e031c0bf8775002e391c0058b0b0696125c00980c9052a3a0c58483eb1d3236846af8117000e00bc27d8d0d03821e241e187b70ee200040138ca100861354122802b01023b0c33d825d08f602fc57c862f160600244938c8d124a247c57e840d142a031c0478d211e4e032c4f88acd086a0b8406d84ff077600cc3cb86a10d4a0b8c0018407001a04cc789817b0c5a022a019c775000e2bf40478e831612009c76181510cde3c4c0a1800d1c5e011a00bc13d02822e1c5498a8d0fbe153c57c862f0ac6188433a866d02461a84352883702222b3417189370325004e0058037009e09040038afd0012004c09e80170482004c027813d1612001c57e800900162c2c23d834b005e125c58184fb025a03c401e803b15f200d410187a70a02044c19984a306be28cc019404f800e2bf45858413001611ec1a5823d005e125c581808f09f604b4078820d0335004e58480271616104c005847b069608f4017849700020c5400984fb025607dc106819a8027001c57e8b03048204cc04785f916160b847938e8316120fac74c8da1000e2bf42068009124e32340768d2100e63434112815b0f6e01ec11d8001004e32840058d5f019610d406d81bd09aa09141dd801301023b0c33d825d09fe2c0c3ba808f092e391c3cb80f300060164036800d04963c4c287862d01fa143201ec00b092e08e4078402f805e001c57f402f805e125c585834b15fe2c1c084836116062bf4004800b08f600f45848591009e2c2c1a58497160e0fcc084404f818e04a4047862d01fe0e242c783b70202043c32d81a90d6a2be431781190422044c21789f5013100be581803d16122bfc7938b0b05c2))) (q (ReplayFast.packedGroup 4 0x3846d08d2100ce060c3db833b094e2bf43c98245005a10d41348e4708f63c9c57c8ec3081a00340038d21057a0c346c58d8d00461d3c0028249001e3232006c02b029619ec006825d011a0114079812f00e2323468684050f5a07f41c2837901b602fc0d482b70342004200ac0131d0636840058b0300122c2c0358b070002000c65080071a42019c3c781830f6e0cec7938afd01c22be476180a107ba11fc2cf859b191a3a641f58029160210d404b8a15081a1b5436f8e470f261ba410a824513f63c4c21086630e9a011406d867b04920054015814a8027005c2538b0300262c043668af9000e2bf43d38514802f004c5808b0700d6000457c87dd01560472009cb0b052a0cec57c811501ca129c31740039606002c0358ec3014236847178b0b1e4e000c789833b1c8e004c5808af90f462bfc00380f90d9a2bf4690822f01da01cc41587b70d2a1bbc2aa8063014e198c022867b029603dc2de8d5f0d65004e001800b16062c2c57f80071c8e36847178079045e00b45838435015a136408b8d5f06763c4c793806b1d86028474c83eb0026129c08a8e83048a198c022867b01021f2c37787b701da0f0a009c00b01420fac74c8b0700062c0c5858aff000e391c6d08e2f00f208bc0168435015a136408b8f131e4e01ac76180ed0306) (q (ReplayFast.packedGroup 3 0x48457f800b16060024585800715fa01ac583800100062be411583130676004c00a84a7001a040c50a8775000a151431680930f2a1014007400580062c0c005806b01420fac0098e831d3203846d08b0b1942001c69080670f1e060c3db8793048a391c7938ec31e26198c022867b029600ac6d0800d07da0af40038afd081a2c0c3ba8b0700022be44098c8d0d9a32843c78d210142357c01c843d0d66092421a8004801f1b34050851700122c2c0038afd005a151413a836d089608442108049076a0de4130400d9606002c0358b070002000c65080070f1e35dc5858b011abe15bc050822b002a0fac0098e831d32) (ReplayFast.packedGroup 0 0x15fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000804000000024000000000000000020084000000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000804000000024000000000000000020084000000410000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000804000000024000000000000000020084000000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 86, 91, 101, 170, 173, 206, 215, 230, 235] 0x84000804000000024000000000000000020084000000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc3)) (.fork (leaf 0x3105209411822042804) (leaf 0x1458da))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xe75c738c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xbad6e238)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11361f26a)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1b22644b889) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfbdf025c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xd3da0246)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13c848)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3a06c0a813)) (.fork (leaf 0x19a27446885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12c828)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc758730c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11ee3646a)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023fc7c8f7)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x108e0a264)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xdcdb224a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13f84e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 31 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3205404805)) (.fork (leaf 0x1922a444885) (leaf 0x1488e0))) (.fork (.fork (leaf 0xca12422805) (leaf 0xed5d3254)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc0d7a2f2)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x118e2a26c)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1722dc548a7)) (.fork (leaf 0x1762744d88b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x101dfc260)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xd85a9350)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13065927a)) (leaf 0x1f23dc5c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x16a2744c895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf75e725a)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0xce595242)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x125643274)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb55632c4)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10d613266)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12781e)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x142854)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 11 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 33 4 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 1 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 26 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x14e23c43883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xbdd742e6)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11562326a)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x14226444819) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xfe5f525e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd5da4346)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12d6534a4)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a625449883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xf4de23c2)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12263d272)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb2d5e2ba)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ae0e264)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdedb636a)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x13a66d280)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 39 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1322240c809)) (.fork (leaf 0x15623c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x105145) (leaf 0xf05d93b0)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xc3d8023c)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11c63126e)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x2023e4608b9)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf216424819) (leaf 0x105603262)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12589a)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x13365f27c)) (leaf 0x2023e4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16e27c4c897) (leaf 0x153876))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf95eb25a)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd1d9c244)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x128e4a276)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xb8569236)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x10fe18268)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x128820)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x145e84286)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 42 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xf3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14685c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1298a2)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xbc571238)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x11462126a)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19a31446885)) (.fork (leaf 0x1b22844c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xfcdf225c)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2342)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x12c6514a0)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2744680d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xf3de03be)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x120890)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x139842)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c264)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12681c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x9a11406805)) (.fork (leaf 0x1922a448889) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xca13422805) (leaf 0x12b826)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xc1d7c23c)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xda19431845) (leaf 0x11a62d26e)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x103e00260)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd95ab354)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13165b27a)) (leaf 0x1f23d4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xf21a42c849)) (.fork (leaf 0x16a2744a885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xf85e925a)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x122894)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13b846)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x11b806)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615266)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x142e7e284)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 5 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 11 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x19226444887) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12a8a4)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbed7623a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x116e2626c)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc4c897)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1005f925e)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd75a7248)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13d8ca)) (leaf 0x2023e47b8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x15229c14827)) (.fork (leaf 0x13a2644a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf5de43c6)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x10616d) (leaf 0x13a8c4)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb3d60234)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10be10266)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xe05b924c)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x13be704de)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 11 2 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 26 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(prev h 39 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19a2744688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce12423807) (leaf 0xf15db3b4)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xc4d82302)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11de34270)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23a46c8c9)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x106e06262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c)) (leaf 0x1f23a45c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1021fc3085f)) (.fork (leaf 0x16e25c49817) (leaf 0x154878))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfa5ed25c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xd2d9e244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x129e4c276)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb9d6c2d6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x111e1c268)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xe5dc4386)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x10f183) (leaf 0x148e8a288)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(bitC h 0 1 1 (by decide)),(inc h 43 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x6604c)) (.fork (leaf 0x3105209411021441004) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xe7dc838e)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xbbd70238)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x113e2026a)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231444885)) (.fork (leaf 0x1b22644b819) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xfc5f125c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd45a1340)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x12be50278)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x420740c815)) (.fork (leaf 0x15a2344280d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf35df258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xc8589310)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11fe38270)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x119882)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10960b264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdd5b324a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x136e6627e)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(filled h 37 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11221404805)) (.fork (leaf 0x15226448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee5d5254)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11e80c)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xd219431845) (leaf 0x1378be)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1762744d81b) (leaf 0x2bd))) (.fork (.fork (leaf 0xb215424819) (leaf 0x102dfe260)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xd8daa352)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x130e5a27a)) (leaf 0x2023e47a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19231c24847)) (.fork (leaf 0x16a2644a885) (leaf 0x151872))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcf597242)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x126645274)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb65652c8)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10de14266)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe1dbc24e)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x141e7c284)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 1 6 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19222443885) (leaf 0x1478de))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x11d88a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1368bc)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1422744c895)) (.fork (leaf 0x1b22844c819) (leaf 0x158880))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xff5f725e)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd65a5348)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12de544a6)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1422741081d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf55e33c4)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xcbd90240)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x12363f272)) (leaf 0x1161ef)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11a804)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x133836)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdfdb824c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13b66f280)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xba1340e80d)) (.fork (leaf 0x1962ac4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf0dda3b2)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc458123c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1388c0)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a2334648c5)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x105e04262)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1b42e83d) (leaf 0x133e6027c)) (leaf 0x2023e45c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd259d244)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb8d6a2d2)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x110e1a268)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xe55c3250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3043085109211421841802) (leaf 0x144858)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [54, 46, 30] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 9 6 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 2 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x7e07c)) (.fork (leaf 0x12e23c44887) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xe95cb252)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xbcd722e2)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xc217428821) (leaf 0x114e2226a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722a44c889)) (.fork (leaf 0x13225444819) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12f8ae)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd55a3344)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12ce524a2)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc216410819)) (.fork (leaf 0x1a22844888f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf45e13c0)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc9d8c240)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x12163b272)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb1d5c2b6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xde5b524c)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x140850)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x11e21c07807)) (.fork (leaf 0x15226444809) (leaf 0x14a864))) (.fork (.fork (leaf 0xca15422805) (leaf 0xefdd8256)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc2d7e23c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11b62f26e)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1822fc5c8b7)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1318b2)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd9dac356)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x10317b) (leaf 0x13e84c)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xc21742884d)) (.fork (leaf 0x13a25442815) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf8dea25a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd0d9a244)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x128649276)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xb7567236)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x134838)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xe3dc024e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1438d6)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 11 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 2 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x2a04c02803)) (.fork (leaf 0x19226444885) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xecdd2254)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xbfd7823a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x117e2826c)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23645c899)) (.fork (leaf 0x1762744d893) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1308b0)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd7da834e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12fe5827a)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13a25449885) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12d8aa)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xcd593242)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x124e42274)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xb45612c0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10c611420)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe0dba24c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x13ee764ea)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 11 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 1 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 26 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(prev h 40 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a2744888d) (leaf 0x14c868))) (.fork (.fork (leaf 0x107147) (leaf 0xf1ddc3b6)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xc6585308)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11e635270)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023e4788e9)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1328b4)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x134e6227c)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ce38c33863)) (.fork (leaf 0x1b22844c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xfadee3da)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x123816)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a64d276)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x11c808)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1358ba)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x14a25444885) (leaf 0x149e8c288)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 66 [68, 74, 82] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x64048)) (.fork (leaf 0x3105209411821441004) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xe7dc8250)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbb56f238)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11361f43c)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x15229444885)) (.fork (leaf 0x13225c44819) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xfbdf03de)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd45a1246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x108177) (leaf 0x13c8c8)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a624c29813)) (.fork (leaf 0x19a2b446885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12c8a8)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc7d8830e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd219424829) (leaf 0x11f637270)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x119802)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x108e0a412)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdcdb2362)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13f8ce)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(filled h 35 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x9211404805)) (.fork (leaf 0x15222442809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xeddd4254)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc157b2f4)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13783e)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e4588a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd8daa248)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1306594b0)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1021fc2083f)) (.fork (leaf 0x1aa2744c895) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf75e73cc)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xced96242)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x125e44274)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb5d642c6)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10d613424)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12789e)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x1428d4)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 20 3 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 33 5 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 1 5 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x14e25c47887) (leaf 0x14785e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xeadce252)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x11d80a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x115623444)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3345688d)) (.fork (leaf 0x1722844c819) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfedf625e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd65a5246)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12de54278)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a626c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf55e3258)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x122e3e272)) (leaf 0x3dc3f8778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb355f2bc)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e41a)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdf5b724c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13ae6e280)) (leaf 0x1fe3ec7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 10 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 32 6 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x11e22c0780b)) (.fork (leaf 0x15626c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf0dda256)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x138840)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x2023fc608bf)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x105603404)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdadae24a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1ec2e83d) (leaf 0x13365f4bc)) (leaf 0x2023e46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e2644b887) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf95eb3d4)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd1d9c336)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x128e4a492)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xb85692d0)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x110619268)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x12621441803) (leaf 0x146685286)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 12 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 46, 30] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 2 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x7c078)) (.fork (leaf 0x11e22443883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xe8dca252)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbc5712e0)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x114621440)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x16a2944a885)) (.fork (leaf 0x1422644a819) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12f82e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x12ce52278)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13225c0c817)) (.fork (leaf 0x14224447889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf45e1258)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xc958b240)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x120e3a272)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x109e0c416)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12689c)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x13866927e)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(filled h 59 (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 7 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 2 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x6a0940a805)) (.fork (leaf 0x1922a44c889) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12b8a6)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc257d23c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11ae2e26e)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f23d45c8b5)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc216424819) (leaf 0x131832)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd9dac248)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13165b4b4)) (leaf 0x1f23d474879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a32c2684b)) (.fork (leaf 0x1aa2744a885) (leaf 0x152874))) (.fork (.fork (leaf 0x104151) (leaf 0xf85e93d0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd0599244)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13b8c6)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x11b886)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x10e615428)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe35bf24e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x143856)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 5 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 9 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15226444885) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xec5d1254)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xbf57723a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11762726c)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1822e450899)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x130830)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd7da8248)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12f65727a)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2644a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12d82a)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xccd92242)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x10c16d) (leaf 0x124641274)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb4561234)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10c611266)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x13e6754e8)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 8 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 33 2 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(prev h 40 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0xf1ddc256)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc5d84306)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34466)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4688cd)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x107607262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xdbdb035e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1346614c0)) (leaf 0x1f23645c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfadee25c)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd2d9e33a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x129e4c496)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xba56d2d8)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13583a)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x115183) (leaf 0x14968b288)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(bitC h 0 1 4 (by decide)),(inc h 43 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x73)) (.fork (leaf 0x3105208c11021441004) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x18220420831) (leaf 0x129822)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xbbd702de)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x113e2043e)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15a29446885)) (.fork (leaf 0x1422644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xfc5f13e0)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd4da2246)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x12c651278)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1322540c815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf3de0258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x120810)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x11fe3846e)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb0559232)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10960b414)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdd5b3364)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13766727e)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 0 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x3a05406805)) (.fork (leaf 0x19226448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xeedd63aa)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11e88c)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xd219431825) (leaf 0x119e2c26e)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4608b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1035ff260)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd95ab248)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x130e5a4b2)) (leaf 0x2023e47a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xc216428849)) (.fork (leaf 0x1aa2d44c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xf7de83ce)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x122814)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x126e46274)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb6d662ca)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14426)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe25bd24e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x14267d284)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15226444887) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12a824)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbe57523a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11662526c)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1722d44c895)) (.fork (leaf 0x1b226444819) (leaf 0x158900))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xffdf825e)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x124898)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13d84a)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1c628c31823)) (.fork (leaf 0x1a62cc49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf5de4258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x10316d) (leaf 0x13a844)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11a884)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1338b6)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xdfdb836e)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13be70280)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12223c0880f)) (.fork (leaf 0x15a2744688b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf15db256)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc4581300)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11d633270)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23a4688c9)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x106605262)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdb5af35c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x133e604be)) (leaf 0x1f23a46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1021f43085d)) (.fork (leaf 0x16e2644b817) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd259d338)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b494)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb956b2d4)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11161b268)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0x1448d8)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x7f07e)) (.fork (leaf 0x14e23c44887) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe9dcc252)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbd5732e4)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x114e22442)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d232454889)) (.fork (leaf 0x1b22844c889) (leaf 0x15787e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xfddf425e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd5da4246)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12d653278)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14226410819)) (.fork (leaf 0x340580a012223044010) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf4de2258)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x121e3c272)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb255d2b8)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d418)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdedb624c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x1408d0)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb21240c809)) (.fork (leaf 0x1922a444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xf05d9256)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc357f2fc)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11be3026e)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc5c8b7)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x104e02262)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12581a)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x104a07) (leaf 0x13e8cc)) (leaf 0x1f23d45c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16e2644b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf8dea3d2)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd159b244)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x128649490)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb7d68236)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10f617268)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xe45c124e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x145683286)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 20 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 34 3 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10a20c02803)) (.fork (leaf 0x13222442809) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xecdd23a2)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc057923a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11862926c)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1622b4548a5)) (.fork (leaf 0x13a26c4981b) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1015fb260)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd85a9248)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x12fe584ae)) (leaf 0x2023e47b879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x820fc1e83b)) (.fork (leaf 0x13a2644a885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf6de625a)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xcdd94242)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x124e42482)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb4d622c2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10ce12266)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe0dba372)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x13f6774ec)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 23 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 33 3 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 1 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 40 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3205c0a813)) (.fork (leaf 0x15a27446885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf25dd3b8)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xc6d8630a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11ee36270)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023fc788ef)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x108609264)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdc5b1360)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x134e624c2)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1d638c35863)) (.fork (leaf 0x1422644b819) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef25c)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x123896)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x105177) (leaf 0x12a64d498)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11c888)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x112e1e26a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xe75c7250)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x14585a)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 6 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 44 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x383c7098cb71c2e38345018e23140a27b471089d913823854496893f1c3e253c4af89729c4727cc4f8884f132d38864f989f1139221544e54e1f9c1e384c65b8e0d13e627c44e089c3135e26c44d1898d1c2a24b449f894f12be25bc4b38969018612c43f94e15936226bc4f989f1124a249c06284b30fe538766f28e1d13dd37964f08de513c5387670e8e171c3627744ef89c9139638544b88991195a270470cc9af10a626c2656ccad134d38564e589c912ce21244b44e1b9c2e386c4bb4e179c2e38344b04e179c2e32dc4a84e179c26385c4a04e1d9c1e3872709ce0f1c2624ba707ce0f1bc2246a707ce0f1bbe382c482890711fa23fc47788db11aa209446b4e1d9c3a384c70b8e1b1c1a32dc4e38cad134e27144d889af125e25044a8896112ee26444b8897312ce25a44af894f127e24b44928927018e12e43f94cad9c36383c6f08e131c2e32dc7068d39195a38444ba8905131e246c4d4892f131625044b8895112c1386e70d8e0d12c5386e70d8cb712a5386e70b8e1b1285385e7098e171265384e7098de11239384e7078e131215383e6ef8e0f11e1377e4748ddf11d5384670889969c3b38747068cb71c36385c6f08e13135626b44cb8d39131e32b44ba896312a6250c499891d1212384647e883111fd32b64cb8967108e25a269cc99712fa212c4bf4e1d9c3a385c70d8e0d196e37847078993132a25f44bf8d39123a24cc4a1895312c625d44bb896712c225444a0892f123632b44788905013a23f2656c8e9195a23aa69cce131c1e242448588ff11e234e44754e1d9c3a383465b8e1b1c2e37847098e0f1c1625e44bd896712c6254c4a189311266249448e8909121623f4479801111aa236a70bcde11c2e247a6f0c9131bc2245270ece0d1c3a2592706c9571bd6256270eccb71c3a255265bc9471bc6252270ece1b1c3a251270dce1b1c2e24d449b8925123e244c65b89149c3b387470d89389c3b387470689229c3b387470889109c3b387470a88fa9c3b387470c88e69c3b329c65288d29c37383470b89209c1b3844706890e9c23385470888f89c2b386470a88e49c33329465188d09c2f3834709890c9c1b384470688f69c23385470888e29c2b328c65088ce9c27383470788f49c1b384470688e09c23328464f88cc9c1f383470588de9c1b327c64e88ca9c17327464d88c89c0f381c6344e0998ce381e4038c649bf737ec5aa4e059bf62d4a701cdfb16a138066fd8b4e9bff37ec5a64dfd969637ee3ff8b489bf3002443f800a9bef002443e800a9beb002443d800a9be7001443a80069be3001443980069bdf001443880069bdb002442b800a9bd7001442180069bd3000441e80029bcf000441d80029bcb000441c80029bc7000441b80029bc3000441980029bbf000441680029bbb2024400881a9bb7201c3ff88189bb3200440488169baf1ffc40388149bab1cc40054dd38e5e002a6e8c72d0015373e395800a9b9b1ca40054dcb8e4e002a6e4c7250015371e391800a9b8b1c840054dc38df2002a6e0c6f7001536fe37a800a9b7b1bcc0054dbb8de2002a6dcc6ef001536de376800a9b6b1bac0054db38dce002a6d8c6e5001536be371800a9b5b1b840054dab8dbe002a6d4c6dd0015369e00586db0011369600586d90011368e00586d70011368600586d50011367e00586d30011367600586d10011366e36180069b331b040034d978d7e001a6cac6bd000d364e35d80069b231ae40034d8f8d52001a6c6c6a7000d362e35280069b131a8c0034d878d42001a6c2c69d000d360e34d80069b031a640034d7f800e1a5c0024d7d800e1a540024d7b800e1a4c0024d79800e1a440024d77800e1a3c0024d75800e1a340024d738cf6000a6b8c679000535be2b180029adb15840014d6b8abe000a6b4c55d0005359e2ad80029acb13d40054d6389e6002a6b0c4f10015357e277800a9abb13b40054d5b89d6002a6acc4e90015355e273800a9aab13440014d53899e000a6a8c457000d353e22a80069a9b114c0034d4b88a2001a6a4c44d0005351e22580029a8b10d40014d438866000a6a0c431000534fe20980029a7b10440014d3b881e000a69cc40d000534de20580029a6b0d340044d3386960022698c349001134be19b80089a5b0cd40044d2b86660022694c3310011349e19780089a4b0cac0044d2386520022690c3270011347e19280089a3b0c8c0044d1b80120c840054d1980120c7c0054d17858a001268ac2c30009344e16080049a230afc0024d0f857a0012686c2bb0009342e15c80049a130adc0024d07856a0012682c2910009340e14780049a030a340024cff8516001267ec289000933ee143800499f30a140024cf78506001267ac281000933ce13e800499e309ec0024cef84f20012676c277000933ae0028275000d33a60028273000d339e0028271000d3396002826f000d338e002826d000d3386130800099bf097c0004cdd82b2000266dc0ff0011336607e800899af03ec0044cd581f20022669c0f70011334607a8008999f03640004ccd80ca0012665c063000933260308004998f017c0024cc580ba0012661c05b0009330602c8004997f015c0024cbd80aa001265dc00100a6000a65cc043000132de0208000996b00fc0004cb3807a0002658c03b000132be0138000995b00940004cab8046) (q (ReplayFast.packedGroup 6 0x3c8466c8d2f1bb53f8e3ba88b70ee13f862eb8fdf855a202a7eec12f1bb53f6e26687f29fb3202c048808d1bae0a9c1c84fd780fa375a7eacfd50752203a7eac7cf101a0e9c3fd4fd390161c5c76387c49f9b3f344118e429fa31f144054fcf9d8e0dcc4054fcd8fe232fc66480189f9703543f94fc990161adc7cf4fc78f7a202a7e0c2f306263f047e2c68710093f0e0558821015d3f0613283129f7f06bc3fc4fbd89fa1fd27ddc7f9198232f40d74fb989fa153a7dbc1c50ff53ed61db880c9f6715b43fb4fb1900a089c12b4faf9c3e013c7d6cf7110093eae20d852a9f5315b43214fa7901e1f9c3c286070fc13e960ec82df076d3e8e40282630436095a7d0c80f03c60da47514f9f90161c543de4f9d81961fca7cdc07700ce375a7ccc7f90aee184c2dc4f97805e02a27cac24310053e4e3f984cb112213327c8c7470e8637727c7c1ad0ff13e3624d84a110253e2e0ef82109da714447694f89886e10ec4094f87901a075c1de4f858ada18da7c1c7f1088219242004f81901a0f6c0e6839d1eff0efc43783bc9efb07341ed8f7b83be083a7bcc74b0e8a37727bbc7f903d63daa7bac1e703be3cdc2bb87fa9ee7052c3fa4f718fee1cf47b7c56d0a9d3b563fc8ed50b713db635b82b310053dae0d587f89e231c5c78887f49ed31fd428a85650a653d9e3f888291ec53d961e0880c9ec7006c3f84f5b9eb62fba7accf5918713d867ad8bf09ebf3d6c5f94f5d9eb230ea7adcbeb1be22fb27accc351bee30da7abc80d074a07341de4eed8a823bb27aac80d05960ef468883169ea70bbc16583169ea3078c3fc81e303be079c3fd85770b6d3bf677e8c029e9f3bf46024f4d9dfa301a7a5cc1305fa30527a4c2d704fd3d1e40682cb07b20e6c1e04e3787b60fa471b880e9e8b37d41964f43901a09fc1de8f419a2e375a79fc7fd0fde0f6440785731e7b180c31f4f3b87b2203a79cc5730ed93cde2fa87fa9e6b06cc3fc4f338d92203417588049e6337bc13f4f2f8fee153c2ac8dc91dd93cb60a687f49e57129406087fa9e531ff426d86369e4f0edc4064f258fce1fbc406880f1e470e741dd4f218492200a78fc4af1bb13c763fb854f0ab237243a08ddc9e37091c4014f19854a0a646eb4f178bfa18fa78ac73d0eda1a0c789c2ab10053c4638b871902993c3e74987bd1b6e1c246ee4f0d85420a5c6eb4f0b8ffa1f9c784c6070c7d3c1e1de880c9e0b0ee44064f038aa61fda780c7f70a86154a724c7fb0ff2161c7244eff8a3604b43fc4efd97fe37cc6004efb8ffa03b41044ef9868e1c743fa4ef78f86202a77ac76f0eda36ec6e28ddc9de71b143638dd89de31fd408281191c753bbe3ef880e9ddb14ec6ee4eeb8f8223043de4ee9809201144084cf1997a3b8c67883109b2b203c3ed8d950fc13b9e35886ab1bb13b9601784230fe13b8e18983111a02341c6eb4ee1806a052276dc0a91db602aa76fc0e709ba1fca76ec31710da0c4a6c5cd8b1bb13b6e65e8e269db315e46ae85b89daf1fe42bc851f0b713b567508ed38a323772768c0750fe53b3e38287111bb93b362eb85c50ffa07743fc4ecb83ba07a47234ec98416217c1044ec78f1e1e1c3fc8379101d3b161ce83bc9d8701d40c44ec1885614aa75fc3111d7b0b7c16d87f31d77111c4024eb98a1213e46ee4eb780563ad603d80a89d67140427b8ddc9d630b7418a4eaf873e1f3c4074ead8a161fda755c3d7101d3aa66fb8dda9d4f0a7c14a8dd69d4b1d1c37e87749d470f544074ea18ff214442bc85b89d3f0d1c1c74e9d8e7e1fda74dc7fd01c618da74cc0e501d23a5e31b87fc9d2b1fac07287fc9d27202c3e188bd0f813a4612588029d1f32646544de99bd22f2a746cde917913a2e6f48bc69d1337a45e24de79bce2a62743cde7152d3a166f38a949d07379c5494e819bce2a4273fcde7151d387670e8a269c2b38545094e7d9c2a284273dce15141d39e670a8a0c9cef38545054de59bca27b273acde513d539ce6f289e89ce337944f34e6f9bca279270dce1b13b539b670d89d89c2f385c4df4e6b9c2e26f2709ce13131139a670989869c5738ac4b64e679c5625aa706ce0d12b93996706895a996f32dc4a64e63996e252a707ce0f12793896712892a9cc338944944de19bc2246272fcde1122d377e6ef88ee9cbb377c4764e0b9c16237272dce0b11b5396664d88c69caf20242c44e5590020fda729c80107e9394640383aa9c9f201c1be4e4d8ffe08ea725c7ff045d3926403817a9c8f18fc3fe4e458b5606c2721c0210fe139062bb85831c7f06c43fc4e3d83ba06c271dc1510fe938e638887c49c6f202c2e88e358f0a1efa719c7fd03aa083a67ac31119ea0c52718c5130a3a3772717c8030436098c1214e2d9bea0d441964cad80ea063a6f4cbc11bd22f0a6f3ca8b1bce2a3270dce171386386c6564e27812602543fc8dd708f637bc6ec4e179c26385c7134e1b9c2e386c4c84e139c56384c4b74e179c26385c4b94e2b92ce25a4714c0790fe611b403f87f09c4f26344d189a51a72261a709ce131c1a257a709ce13196e253a709ce0f1c2624fa707ce251c1e24b2712c925124e387e70f87f308921fda70fc0510fe211143fb4e1d9c2a387450a4e15940e37b45044e1d9c3a386c70b8a0313e2388c70a89a7131e26444be89710136259a70acde51c3a) (ReplayFast.packedGroup 6 0x43346434e159c2a28928a6cc6b18dd452e8498c769c3b387451f51498fd64202760c7f50bb23b028a3c5450a7a37728a2c1030216376a8a1cd0519f202ba763c36b1d8e202a8a0c35d06be376a89fc64d0e761ba289ece1f1d3a3dbe7b787f6a2770fc41f68812a2731fd404f819f02a144de3f982d30176034289ac68b220144ce2b6876ca26338a423480a9225f00ac3f8512d810e063a895c5050fe144a61c8880aa24f01cc0545125871a202a79cc7171e71448e3fa8717224315cc295511f8f0a3f4288ec0871bad43f63fb8e1b0aa6356487e511b84ce1fdc3b690410dfa4042819c7f31c3e110c819511982121fc288bcf912101443e714910ea22b109420b8812a2271e1440751118ad21db2887c59f022a0622886cdbf1bb9442e0408dd69c7b38f43fc4d4f9a9e3762884c1dd0421441e0ee81e1101e1fe43c287dea20b14ac29a8705220735746ee510181da0c4287fcf1d100943f66e78ddca1f7203c1ce87faa1f3013c7d150f78fee13fc21f8e1aa1eb01d40544cd38312334c0c750f39c3e386a878c06f1bad3f3e1e4880f1f9e439c3ef50ef84362012876c49d09463762875c4050fe143a670f843f088e3e8c3f850e783ca185c3fc50e590160d141c650e38a0613f40c450e19a16345c06950df87360f5286ec80b071a0e4477c83690eda1dcc45f880e9cdb1fc400b881d0039386e2a787f69cb71fdc29d85569c1702f46eb4e238836108c210880300ea03846f2c2ab015137860b281710ff2173c3c28e259da616e2710c189032201ac8149025101d3846708899e9c3b387470ace151c42384c7158e0d196e383c7128de11bbe240c47e8de513fe27c4734809f12f938867108e171bca27fc711899e9c4337945008e7513fe38844ea4e119c2234e473489a09c2338446ef89031bc238947078cb71c1a38ac69c89829bbf377c7058e59118a230c72d88d5103e235a6f2cde51c3639ac4d889af1cda272442989caa1b71fdc54e85711535436686c87fb21b61ff459281e11645436686c880f164a185459150db964a402459150d9964a401459150d797c237bc5f150d5a1aa1fcc60582e1181143566058f331811434e6168df5185d434661f8ef91879433e6228df9188d433686687fb101a320c7578c80a19b320c7ea8c80a12731c4639909321433f3c4075093a126428440550cb82ca063a816c7f50e3e40b2864cd411a7a204a863c7f3019e032c4208311062a33d467790c59a26375a861c01d104e006a860cec70f0a3a8a85fc5e3022a042485ec7f50ace407285dcb570c962d6285ccb6916d6197c32c88129b1b13f4295509983a24262773c80b1006376477387bf1b1a199a85bc06900fa409285ac7f91a0233fc0d450b38b6e1fe2858c7fb0956160479b50a9a1521fda857c4fd0a9e159c2b5820d0ff942b63f98e1f08863e74855c0730fe142a62b38fb8a14f0b5c03e8f30a12b1fec2fe9094a14b37cc6ec50a38afa05dc3fc50a198e20dac639509f896612d481b509d9922324a84dc3690725425e05c80bd1d4d423e8478dcf1b923f143b890970ffa20340e690998ff615043fb50978ada1fda84ac5771e6d424e6388ec718e5423e6e78dc91f8a1dc4078908f0fed42460e387faa0d301d4834508f9b9e374c2a085710ada1fec3fe908d1016418c109508d8ffa0fac104508b8236045c408508990160f8c1c6508784722042842c11d0256376a7e2c2651f89420e03780d11996062a829c3e320a5420638b8774a0c34184407507f879e203a83ec3eb101541ee044827ea0f328a428d8a2aa0ef3be43ba5075904e033a839c2db101941c64028677116a19d2837c2cd05b2375a836c2f5209141ae1559069806a02a2833c4010fe141963f9903b06160342831c1df03ba078440787f920c31e1482a505f901e3f3c82a505d8552202a82dc24510463a4277cc7191df2202a82ccde11c49415e40582ad072141563f0880ea0a70aa4188505196ae19545ac504f85ea0a4c18c504d8fe640646eb806f01a1412e82382cb05ae40946eb904985260c4a823c31506220a748125041a0821dc2822c06f010e4092821c7f31f3a033c0439018a083099c7f18802a07f11bc23a8dd8a07b013c0418f9ca0770a4c14e9018a0731f8c40750378cee201281ac7dd101d40ce7ce903181061fc2801c7f300de02e40685009a012400a817c80d05960eda816c7f509fe10842954f978fea40747cb852aa057201412c882904b940a630186070ff605943fc50278ae215b4108502585de0bcc6eb50238ff216e444c85b29ea70f647a95021a0023c347eb80910155407e035818ea03b1fd4215871f0a55406e07182df01a1406605b80bb1bad405e34186ff0ef140563fd81c31996071a809c1250232376a808c5530a9e373c75c500f8e7e40361dd880c9faf3f0c054883f1fad402e0b28190a01307a430287faa00f136c16f8f9ca00b079c0f587fd200718243fc5001811a01a40584fff90161f943c187c69ffb1ff407281d504113fee16482ef06353fe605f8f2b1bad3fde30786070ff204640ba8f34996b201412b8cb504b93fd63f980cd108a033a7f9c7f1081222142014ff1805601a40564fcf9f9e1e543fc4fef8eee22943b74fed8fe6013c0664feb8ff205dc0d84fe99f221dbc3b886fd1fcf1cd46ee4fe584ae201266cc7f1003a))) (q (q (ReplayFast.packedGroup 6 0x41644cd4e0f9c1e266a8a6ce0f2299399e6478c929cbb235472e4e2b91ae39728a5c8d52295462646b914aa1a7434c6285161a2c2462273fd161183d462e8b08c18a1af435c60b5189a1ae306a707ce0f1305384e7078e12a0b3383c82c514f98fe453a866cc7d2199381e6318e06a2eb31847034e0998be38228accc2722b1457e5ec915ea2e72f5c8af4de9977e37a28a9cbbd1bd13a365dd8e8ca2fb2ee47464e8b976e3a2a86ccbb51d153a265d98e88a2f72ec47445165a2ca2dba731ce6316bd45967318b5a9bf72d1c6fd5163968a37ea702cb431c09380e5a08e029bff2cfc7014e01967a38028a8d1511bfd37f659c8dfe9cc7398c6fe51519cc62cea8b3cb1322cd3d6e5889166a2d32c3c8b44f61961a45a28b5cb0b22d53d7e584916aa2ff2c1c8bf5181960a45fa77ecefd230145e658091809cc7398c8bc4efd9cc62c0a8b6caeb22d93d3e574916ca2df2b9c8b74f4d95ca45ba8b8cae322e1461e5709170a30b2b7c8c250d5a1aa461a8c1cadb230d398e7319182a1ab2b74731ce63157d45765618e639cc62aba8adce631565379e5448de69d0f2a1c7434f59950a3a1a742ca831d093a065408e849d0729fc7414f5d9eba3a0286dca7b1d01398e73190da9ebb29f4731ce6314bd43465318e639cc629128abca491cc7398c51650cf9462398e7318a1a9cf3398c50f4e7d93fa39f273dc9fb1cf545568aa8e789cef27dc73c4e639cc639da8aace6313f139d64eb8e749ce3275473a4e7393a639ca8bbd1771ce139be4e78e709cc7398c737517793a2398e73189b29c23398c4db4e139c263842734ce691c21398e7318998a29b2674731ce631301416673189849bbf377c82c4e8f992a3a3a849cc971d1d39764618e5ca297231472e4e079c0e452a704ce092125381e703914c9c1338248bb5159a2b24552869d0d3219d45668ac9156a1a7434c8685159a2b23d72869d0d31eb145666159158a1a730a4869515fa2be456a8b0d16122b9435e86b90d4a2bf457c7a65161a2c23d3a86bd0d71df9457e8af8bfca2c345845fd50d7a1ae2fe28afd15f1ebd45868b08f60a1af435c7ad515f97be457a8b0cbdd22c1435e5ed90d69bfb2cdc6fe5167a2ce45428b4d16922c545ae8b59164a2ff45fc8bd5181a30243628bcd17915fe45f28c1cad92305379e6f391529d0f3a1c8b94e859d0a45d2741ce8323113a06740918aa1b7436c53c8e7e9cef27d473b4e6f939a39ba707ce0f1c55398e7318e669c1f383c7064e639cc63992707ce0f196d398e731893b1cc2240472f4e5d9cba396446c50afa15e1fda882d1050fe944fe286913ea00f1394803501ba0361fca832c30f20c9404680887f69e7f0f9c79f4f0f9e1e202a8cbc42b232d42b622390aca0f737bc83d5033888e40ca884c1cb2211429e14f90a6a2631184898510783be441a7d2cfa5101948d678b87fc9e9337bc7a44e3787ca38da74fce9f101534de69b87f4a187430c3f850c99ace4322919c38d1015438687087f2a46318fc3fe4f7d9efa1ff27b3cf671c8548be6f982c6a45b07243fd522b9bda0402914c1a90ff1489e1e9880ea44b17e43fd52238c7a1ff2910c5570fed487e2aa87f6a43b15443fb521b8aa61fda90cc6410ff9485e31d87fca42b18e43fe52138be21fea908c5f30ff5483e1228802a41b0e34405520b8fb6203a904c7d9101d481e26587f2a40b00743f8520380321fc2900c14f0fe947fe0a487f4a3fb16d43fc51fb8f7e202a8fcc7c7101547de2fb87faa3eb16cc3fc51f38b761fe28f8c5b90ff147be26387f29c9f3b1c72751ed8cea2012713c08f1c4d47ae6fb86faa3d319a440151e78cd6200a8f2cdf50dd1478e20187f0a3c3084c3fe51df84221ff28eec5330fe9476e1ca880aa3b30e4c4054eeb9dd6202a8ebc7c11015475610487fca3a7083c3fe51d1877e20328e7c52d0fe9473629a87f4a39714ac3fa51c98a5e1fd28e3c5590fed471626487f2a38713143f951c188121fc28dfc4070fe146f606787f2a37714c43fa51b981a21fca8dbc0d30fe546d66f7827ea367096c40251b1819a1fca8d7c01f0fe146b600b87f09bc7378c22751ab8cce200a8d4c6651005353e6e78d4ea34f0994131876d0e16200a8d2c16b0b0e1fe28d1c7fb1aba357c2fb51a18ffa1fdc2b687eb0c7d467e16d83c29feb1fcc1748ff4a33b202c3be87091fa135ae6b587491025466e33988049a7b01ec757c02d01513f567ea8eaf0ff534de69b8d3d0a61466638987071bb9465e772842120021fc28cac08d0122375a8c9cdef0d3d46463a6874f1025463e40583df231b0da48944d4f9b7e440a850c7f50b823b4c2994ec79d8e42826c0c4c51fb636046c98d4e9bbf377c48150dba1b62a7a8c5d0db1541462686d8aa2a30f2bb4578518595da2bca8c1caed15dd460658a8b18a2ff2c5458d517d962a2c5a86cd0d9165145ee86c8b2aa2f3436459350d7a1ae2f9286ad0d51819434e8698c30a1a3434462050cfa19e31228bbcc6b18d9424e8498c74a19b43346425175a1b62a928b9d0db154d45c65768af4a2df2bb457b516d95da2be28b5cb15163945a658a8b1ea2cf2c545905165a1b22cb28b1d0d9165d458686b8be6a2bf435c5f4515da1aa303a8add0d5182145668698c32a2af43446215155a19e312a8a9d0db1551454686c8b30a29f) (ReplayFast.packedGroup 6 0x2dc67e8ea7010a3cc2944cf910c06417c8ec509ba3b6425c84a909b0ff1476e18b83c723b53ab693a87f524520d0475684e509b61fdc28384f90fe241d4944880506a208a47a252898fe615b43f587f51bea1cf49448fc51e86200c38a876c9e87345c3f883e31bea0b7c154803104424a547f490c3101e33241798e7922aa37bc7a152898fd60f8c9448d1705be3f548298311062a200c1c390971d4e1c5434190951986332c3bc8fbf1f2241fa67ec0b720323a9c18b8cff23b548a693a8df50fea3ab426d87f305be226c272880b0fd648a43fb850709f215b43f890751a2e33f470f804f100a1cf49448f030ff6150475c925f100600c41a182212236430c7ca8cf519920a746eb525fa4be202a944c2df073a203c7c892892076406a67ec56d19f94a5618b8867062948a640587eb24ea37d43fa84db0fe6226c1ec880f0fee141c27c856d1fd21fc465892731f8a41d43fd8803207600c41a190b184423e5267ed0751a2e202c3f584db0fe60b7c44d84e5200e431c65f808522aa3f1467e88030e2a1ad477a91fa99630f641f39035101d4a463418804a0374104188527390161ad4939507589b61fcc16f84e520ea406a81ac603251549d63fa84db0fe60b7c272927523723e7481a87f71c3e15b426d87f30a0e1fc402788050e7a3c0c28484f907c6345c75682df09c6139426b8fd525223f14949880f07320e743fd927d1e023ae46fb8ddb196242c49148ea71996332491552298ff20da41f18d17062e0f3c17992291bae3cc486e80130fd63c443b650b1873a1fec1f18d1709b61fcc16f889b09ca3f5493190950aee42c484b84af017239e46f78f31207e376410f8797100616f437f8ce19a9e1dca658ccb1202633843fc8317212e4252949c7e91f221dc2948c73d1e060f8c16f9053062233d440182af053e1a0c80c87fb24fa14fc75c86ff0ee636f46b5928f883246aa946c39924ba203c80bc7e91c8d422e6a79022996332c48459013016a42543fc528b8fce391a91cd23903dd40d627284db0fe60b7c93a8f9d1c3e46e43fa889b101640d43f587f70a0e15b43f8804f100a1cf4781928b0622446c84788031d72497e38a86b524be405a945c73d10160abc94592611d714a2e39e8f0324fa373c3fd903b2513200c38a86830ef14a1e79e87faa50b404c91452839dea3f42914cccb198648a2845c0492116376c09481211dd14a063c0870323f549fe32d8657102549f639b85411e0549ee38192798f16475a832c5411bb940d681a856d0fed40d61ec880f0fd20f9c40584db0fe60b7c27291b91a2e3e7444d8e471e16497430187f920261fec0f481bf016e40d402787f7100a13e42848fe90e7a3e447e2868320ee200c832803106323e5485a9277843e375a81ac7f10a0e1fda938c6cb1bb149d63fb856d09b61fcc3fb85070fe20b7c2728827237a345c8aa808500da142427c87f511363f5493a83e31d4e39e418b880f05ea1fa47c89271206949d626d87f30fee141c3f882df09ca209c8de8d1722aa0214036850909f21fd444d880b19fa200c35a87eb0e2a47ec93990c71f8a3bd2939c80b0e2a47ec1ec880f24ae1e047f35271a4ba498c30187f90ff6404c76581bf216a0c5c67c8cfb245133f63f982df00620a4c3f5926b101e3e447f48fc506220c641d88cfd1f461cf43419077241d49ae440926aa4af202c1f392571c8d49be6888dd6a4db33bc6eb526780520be417f88109cbf2dec5bb8e5f24cd49ae8128316a4d31bf43c08fd0a4cf2e3c5c58ba5174245f4932d0d917aa2f4c72c918b184a4562931c5fd0c0e43ea930c6fd0eea497e6dd91faa4bb0e641d1925b901e496630187faa4af1c547f187d723f549566798dd6a4a7182c2ff90faa4a30e744078f9120a9493e01887f0a49b1e1487d4e0f873a203a8aac06d010a375a8bbc371225139e68128ea7062d433e21e8812a2af2e145cf50d1970a2e6a8c1cb5d16d9398e7318b729bfb2d745b94efd9dfa37f28bcd1791bf945768ae91829ebb2b048c150dba1b62ac28adca4714c143565238a66a2a328745174e77943a28d2737ce6f1ced45968b28e639cc6454477ecefd21aa45768ae915b1eba43448ab90cf1cf245dc8aa513f8e1644fa80dc4db203545de7089176a21344243fe4ddf9bbe383a734cddf1cd1384e6ef8e12a46f377c91b51659bbe4592731cddf1cc545466ef91509dfb377c77e50d59bbe43528aecddf22b9456e6ef915a9ebb377c7ae50d19bbe43428abcddf22ad433e6ef90ce9cf3377c73c51559bbe45528bbcddf22ed41666ef9058a29b377c8a64e119bbe3842925c6cf07f549263e8858aa48f1f441fc524583e60d6a921c301013149061b1823ca47f0d8c099523d87020dfa91dc381046148e61d783ac9c2f0ebc1ab4e139c26385a91bce13137139a67349236a0b341644da514da29a26d2707ce0f136948de70789ba9c23383c708514fa29e323273fd14f1915381e62d8e06a2eb316c8ba5159a2b2314a8afd15f1cfd45ce8b98e7e9cb3457c60e4de9975637a28a9cbab22a5397e5d491529cc32dfc5c94cb796fa2e4a8b3cb7f172937ee6fd8b66a2c7458c5b3516da2da459a7add16d1eb53d3e7a78f5a9ccb2aec5684e0d95762b4a6f3ca711bcd39c65398de69c3b387452c4e759c3a295a735ce6b1ce9385e70b8e70a0b3)) (q (ReplayFast.packedGroup 6 0x4c1e3c190eca60b1e0c3c090ed1dda4842981ced30f1647c2980c78123f14bfe38f8802a1cf439c40752f18a464bc2979d2371ce639ec51092f2a5fb344c18c52fb80ea3e7297ccb99049a2e5a97bc45d08d637626c5ccff1f7d3ad64078f372422358481a52e38fea4b8c8e787f11dca3ad2842ca2b210a28a26cbcd971b154bd66098c1505e20bd46eb52f3946639dc5158e6f0b4e25fc6ef52f18a3e3772977c80b0d563ffa976c16b02ca3cda975cc5722823152974c0af25ca3f2440152e783be1fea972c0af105e02c2971c7f523ba220c8e752e19d062ad296fc263063147868f0886323a94b768ba8e7ea5b72d5c10e8b58a5b31ff480283e123a54b5e03d87f09fd7145428b8f8c9c8339047f587faa5ab180c81487fb03d238fa969c2191e894b4610b91b4a0b7416c40152cf8fe610fc22f91c299ef3c8467b8f94a59b200c21f84470fe220140188e2ea44f203c8029226a59729748a38a5aa593402c3fc52c5997a34146eb5295840a3a5a7d3c7f321da3f6a935c7f321da3e4a87cc8fd006e23fa7bccc571ef2315287dc6010c1a43ea919ca2b024e28a2843c233210d4956401920f1f2a08d492a52c7979e3f145e650839f8a1db27a0c7f50bc613fc94452a59dfe3f72697c7f5025e34a469791cf085a483a946d1c3221e386a93ac0a11f7d41969108e5b20c94b0e405877d0e223f1a94ecfbf1a5a3cd27b7c4db0fe63dbc94e807503114a7627284db0fe60b7c94e83e31ede4b0c93a904f1f8a1fdc2b6810d251a4afc40292a71c364a9470f82951e814b0e3fa929d11364b0c84192c72466106c87c87f0a1071fdc7b784db0fe613fc3f8808303114b0e3fa87f7253a226c28192c72466106c87c87f0a58f4a343fb52338fea15cc1f191cb1df21c6c40182a924654a767b7929d258e04343fb856d2586202c3f584db0fe60b7c44d84e51faa420c0c48083010e1fc427d850d24d6203c7c88fa70ff2402c3fd81910c06469482a91f70f024192935c80b204a49ac18a9295055e3f14401871525894b1e3fb929d1ede136c3f987f509fe140c3f8808303114b1677a91faa5874a7440587eb1ede136c3f9889b07b20f9c40787f70ada32c47238f0b0ff640a43fc92c30fea043480552c389fe140c3f880830315356e6ad8d5923ed4b0627d850d1f21445e28084f7222d39466ad8d5723e13ab675687749b1735346c55239a472394294ec80b0fee4a3687c87f109ca136c3f982df257e20142b6928d254e386c70f929d218d4a9e1a98f26a1f3136c3f98faf0106401a946c7eb1ede136c3f982df113613941ec83b107ce32c44078e471e164a343fd90290ff20e9476590f9254e402c043810b228a4134809837b1c7d4afe8198f70a1f32014944901d0fe243e440152bd9f8a098c95dc76d0e2a200a95ccd5f23f94ade8098f6aa56b1fc4875888923814ace3c290b2a5633b4c8e75083a1061fca957d03f0f1a42ca956c7f70e6e150490d52ab9ab2150494f4f4189b61fcc16f84e5200e46f403780871e814aa6401841d0c9246a2953d1b9037e063a827c311062a3444753529f8e064a7a94bc70523ba370c8eb529f8e1e377293ac7f300de46e4665818e9e4b059c0c84f6f9ede3c9493a929f1c3e09547b88804a53f4a7c79292970762136c3f982df09ca401c8de8cbf1a2e3a9c8278316a54b0c5c9068ef90eda44a4951c7e9078e203a950d2631c8d4a7e93a84db0fe64a7c3f88faf0106401a94fcf251ede3a7493a929d8fd63f143fb856d24be1db4402929b8e2a098c4014f6f9e4a3a741d8927509b61fcc16f84e5218e387c7b75297a52e15b43fb4dc19006202c38191fb1b8246aa940d28110154a6633e8812a52f202c79283b124ea136c3f982df09ca1fdc74e87eb1c36387c8638fc50eda1c5440182632066201280dc65523c53c9679283e309b61fcc16f8f26a4af3be4919504f810e44a467f8dd6a0731fd438d8ec0a4e71ccc6ee5075a0261fe2933cddd0afe14ec8fb4f2589b61fcc16f8f271e4a1fec405889b196215b43fb50359bba3e4481a4f2589b61fcc16f8f251e4d42d640586b51f3d40d63c090549e4b136c3f992751e4a1fc47d78083200d3c961f3889b10161fdc2b6839d101e3c2c3fc84db0fe60b7c7928e4703d2494c81a83a324ea13947ea846502ca4a2492f8805216a387c027804d008e386c8e3873b24ce48b4063907510063fcc6b19272a0eb1cd439d880f10160b7c81d826320ea3fa47c88ddd0ec61e048fd9039091e413c8339019043a3d2283acded1ac6426c83a821d23c5499e407880b02aa451c0a9853d1bee1bf43c087471fd249cc6ed91fb20723f14401834304320abc7ca9267063142d644d880b25120f9c2b68f0b0ff2136c3f982df1e4a391c0f484e309ca135c80391bd216a200c35a841d0e2a495c7cf91fb1b5a1f5c9398fef1f8a1a047f2913b002a193c875525f88863dc2938c6cd24e142d681d87f9100a098c18c8fe519e6086480c901321693d0e6828f34a5131fd420d9122a1370d0c19e8dda99fb478c32a90749a47315c3a88c549e3700dc20e8f1aa0eb3fcc8e080371f293ab645d876ea453414c4015275a4ea13f43fb527589b61fcc16f84e51faa1fd493a8df524520f8c1a08ead0fee141c27c87f120ea345c7938d2319fa1fec84d880f0fd24a2267ec3e305be) (ReplayFast.packedGroup 6 0x50be16e90c6a85b4094189542b9d7a40caa14c2dd1f39509e8cc8536a6b338a49ac859f03115096405871f0d6a3f1aa11d3730fe150863fd941f8bfa180c3fc8369101d35368e18d4d1fb5507677991c4a837375c8128cff101e181c8148fbea83300b48ca80b2a82f1ff42f08e96a82b1fd42f28faa9b37201434190712336366c3228dd8a82701ec0594e7da00a078c9114de7901a0e641a78f64a5e71a2c188526585de0c5a9f0cfc506214dde0548ee522454dc69b89376a1f343e49f092649cbf43e49f08e5e9cb34f8487c8e58a7bf4f7c9b892f2a2c34f848b05165a7be4dc48b24e759cea379a738ce751ce1377e9b88dde9cd34dc47345059a6e241628a6d371229938469b88e109cef4f7c73b4e139c2639f291bd371246d45ce9f091729cc74f7c9b88e62a2bf4f848af5151a7be45428acd0f922b1434e87c90d2a3174f848c550d7a7c2435a8aed3df26e2457277ed37127be3bf2a08d3df1441503e9ef8a229c2b385451e532b8712039440681d9265647547d282df1e0e3a741c58ef920fe0c44841856d0fed4cae40681d907120b7c7838fa51d3a03941c58ef920fe4cac3fa857521060c42995c0e507160e2477c834502be200c995876ca0ff1fac3f2831720fe474aa06cd011a223e6aa05c5e122454cae345868326560c426a6cd4d1b263762a04c1090fea159c3fb54079c5211a40c44ee59dca00dc3fa5405a00a203c30386030ff23b2c3fd5403911a4b5aa00d1a5036e4ed29ffceed0ff54ff60d080ae9c7b3b4c7188e3ca7f709948d38d4f0ee14fe63fb857124414fde7ea8f069eab20341f38f549d43176c3fc87851d414fd616b8dd6a7e71fcc8769206a7e3202c35785d10f1a3a4a91ccccf1a2248e40f653ef8a7e14e440953ed809e0ba47ce53ab9c3e110c9d58f9ca7d7469479b53e987360f0a9f3c5730c854f96407878524154f8e3fd92111152484a735c4470fed386681f8dd90f1a3d428c9c645232543469bc90d09c3b072c80551a582e246943fd4e759c2a39d45218a411c3a28a442c8a2a9c274dc470989cb139238647355379975a4de45d753e197ea0abc5fb50f9989e3a746264e159c2a4f7e9ef87f121f21fd450c8111142d4f7e3fb8a190a1e285a87cca1726b228629b8c8ff26e2200c87c87f5085e23f29b8c8ff007223f270eca3b1c3939ae91b8e6aa5b74b6c9b88802a7bb1fd420d84ff23954f6e3c28e92a7b31e0c8fd53d790d247629eac1671bb54f1e0b493c6a01b20347ea82e920194f4e01a82ab01654f464068fd523a14f3e0838194a79b13fc81890e2a7972d5c1118b58a64b16c49928e3ea79320341748f26a78f02347df502b82aa1fea69acd3520554f162fe8642a78702a40588cfb198e375a969c10b06864b4a9e0d15b21b54efe6618fbea77b1fc410d91ac9a9746fc6a59066a777098c16e8310a06b40d440753b98e8e41529dbd1a50aee064a9dac7fb1dda47da9d9d2f123e14ec67b680a8a75f3f4445c8ef6a6871c6c9a19380a75b05ac2cb818ea54f075440687f70e7a201417483e7254d4eae1748804a1cf401487353a98e8e4b0479753a7843a200a9d2cef923954e8e1b78e3ea743041c9cfc16703194e763fb921d113e486a9cdc2b121c93b5621f85071c3534b669691449b1348fc098536f86824dba9b0c7f526c247726c1cd831b1243b2755d1411d554d8e9b18ed49cb32dec5c78ba522fa454c5ea8e591cbe45645b08c251c02462c8c08bd3230a43645628ba1156a2e2c7418b7514ca2dac5b4865d25954e6677c871f22494e5e67880aaa72b350c8c852e79f324b9a9c9cb6b10ca2da29c8cb5704562d629c7c86d062d4e360358193198e02ba9c5cf5d22f14b5e772842125ae02a29c4c7fd07be4e1e0f191d2a70b07748e95377a46e26c44d784a726ed4e0e4d884a5135d4b868c08a65230a4b8456253819df21c5c8925257a39a46ec3dc9256a6bf1fd40c4920d26b24d7a9bfcdc31bb94df64be809312fd4dee323919aa6ef265c734937712f94de65cc886b172d4dde4cb8e69246e25fc4d78f2b1c4d4dd62a0853b0dfe1c2c6ee514ba2960fcc72e5373821206229b8cb570c9e2d62725c8050fe21954725536f8676376a99ec0352679499e93387faa6db1c043868ddca6d728ac7188a28a6d34d4479b53679b763e629b2cb6b046e2da29b1c5c10ff14d8644791cca6bf3be49ab4e2788f2389a9aecd3d0fe14d6e80c934ea6b3140c3fb53578fea46ec45091caa6ab19148cd53539d52451a9a8cf9d10a6035a9a7cfcb106a46e29a6d0f31f394d2e3fa91cd23961c3476953499f221dd29a3cdd7268b05bc0c753438562200a9a0c4fd0fed4cfe2108ee510064cf615880a8a6770664058533985a20b946eb510d83be203a8d1d1a322194cde341932aa2571fd4772802d2256472a99acb99049e2e5a999d195015d4cc63c291f0a65f25f423c897ea65b17bc90d532b85ba2012994c169203d4c9e3c285cf1fa14c967188df9254949966fe8b8d174e45f48c18b8917464992991d313009e4c8628387f0a61f0434084930f1c3544fe6fa913ea63f1bf498ec78b1fa14c6e7e388af23f14c6601a8f19015141a678c9068a62f13fc96b90e2a62b34cc8d953139c3e386a988d1dd1a9e4882987c43f0fe14c3638291faa6173bb42c291f6a6133db415592ff23f5)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c71e81d701de1fdc78c857104113c662cd85970b42203471e82db03ae37841f393f71e0e3c640778e1b2442474c87394cb285e4a6c84154cb9c7a20340eb80ef0efa165c79b839d101e474c88381dd20c61f548454f198fee0f9c0eb80ef1df6474c989857121ce386c9928f191f3a1fc425992ff1e6e3df41d294cb101d3e9640683e71f49531e38a876ca99702a405882a11e1a4654a654e3d901a075ca6286230c6603bc2d085970b361fdc71e8e1b1c3e4c94a638fd51e321fc497f80a9016233ec87084470966201479b82a11f020e948ca880f1bae532e04792b2a1c31fcc7ce8fcb21c20b9ca304f199e321fda992c07500f61fcc76a87f0a98f18cc2d0880d03ae38f470d87f701de531c3f88f199daa4eaaa63c6330b4220340eb94c51c7a386c70f87f701de166ca6391d11e0e21bc40284470fe63f2c17382d325fe4cc60588cfb28c14bfe015802d29824bfc3fa54c787ce2032a62c80d1ede531271ece9d0fee20340eb8e3d112637844024e3d9c7a1fc474e87f70c6620340eb85a1238e531c1f393d0a98f3a7440681d7298e0f6c79382db0e7a2012a63cdc900f6188c3be880f298e369481a54c78c4620340eb877d0b2e166c6ee92671aba531c084819502ca4cc271ec5a11c7a497c4024e3d9d3a20340eb8de1901a0f9c16d8f26a98f188c3198635101a075c07785a1298e3f547b7839d074a0e8c03d8ecb20aa37846e28dcf244137862cd85a100f6532440681d71d961fd43be85971bc24d8c0ca81070226376c71e91fb0e3e200c69e802d20023c6271ec7f50f560dbc71e54c78b3616840778633101a075ca62807b299218d4a639324a9933db43d494c10151531e3fb807b101a075c2d0859b07ca3e1c3d591d1298221bc0548f151009531640684db0fe60f9ca61c2df1e0d4c963fa86330c6a20340eb859b00f63b2c38b91faa1e743cca2c4ecb8fea1df42d0859b0f361e148ee87f902ca3b2c0ca81132649530601594bf9dca472aa5ec7f31e664fca72cd0bb1cb1385670a8a54a81f38545294e139c26503a713c97d12fe4df471387f8a977143c08a87f0a9730bb440654b781c61fcc27080ef0ff93b7e2728edf0ff94ea69d487f69a5f049469752bfa57e1fda67eccfd0fe14c967639324a4730f3c91c5117913e445aa27c41b289d4eae9d587f2a64715c499152d58c0e4b52930d2611015419683287f69b0336043f954a580565292a4ed49d0fe53dee7bd87fca8d751ac4054f859f0a1ff29f6d3ed0fe552d61f58fa4a5af10ac96b512b806a44aa99fc41b267d3b5676a87f6a7374e6c40550839d3a420a93ed27d0fed497e92f87f6a17b178c85e52898bc64a22a44c08129115176a2e880aa5a70d4496953138ae24c4a9a7d34f0fe552ce1d083c2a9630dbc6ed54af8ee622fc3b64e3d9c7a4772939c73924e537960768de4a90b2e1c5c49485170552b663c8c891cfd52ae16582d7232952a6301948ea94f1ff42b987eb2461529677280351f073e0c401518d90160ab48c654a390160faca314d879b0e3f42a50c34505524832a4fc7fd0ae6174c74b50bba72242ec402549d89b611848e1549b8fea00d4a4cc125067a3cb2a4bcbaf0ce22eb2a4ac7fd0bfa488aa49c80b0e3e17847e354918c06203aa47c80f200a3a8aa46c2a91005522e55591a515594d6e3f981cf26b533ee0548cfb016151563fc816528a9522615391b4a56f4adc3fc51cfa39e1fd2a37d46f0fe5521e76383871ded52165c093932305520e17b8810a77f332c9df54819c3e386aa3fc37b1f1d4ae63fc878525724aca998d3310ff151f605c8e0aa8f73a348af8bd328f343647459379173951de1b48396a8eb05a40c65473821204548ee54718442376aa37d1b710a23e72a36c31910f20c429e0c155278151ae3c186af1ded51a617a9468a5674acc3fc546985e249c46f58dd6a0871fcc0e79042a8cf1fc44018e91241e087420f9066a07b40f43f9504d8fe64a1c7238f0b280a180c814904d0ff54a1e0ea81cf250d40663f88109009e00c410d8083235941366c5904d203234447db4d8b9a02362a7c2c7eb1f0951963f984db259d518e40582ad24194cde3b6933725e551866618dd6a8bf0aac18851f394962934520923322a1355e6d88d571bb9363e8f88d8f23e551768fc88ab23f53b6e01a82ab1ea63b6a81ac80f0fca40d275aceb50fca203aa2dd1951e3202aaa2cc7f31f3a3f2c1739018a8af3b940554cf9a41a33e48ec5411853e0b54113907a9ff326c44d793831ff21fea9e0d2cb287a3aa28bfd18122fe2bf47ae94412781434e61190d318b139ee73d9410a6174c2c3fd5455a32a3efaa29cafd036a2beaa17ce1f1dbe12cc3f981d5285d514611587f0a88329742a18a5a9ef7072c7bd515f97aa457c8c59440a89b51345b5543188c63762a23d44b288e3c34a18544f9dca108440182ab23934e5c05451cfa39e227c8e4530ba6163772a26c65d16d1512e164944985de0c52a23cdd71e1a0b541885445a0264b6e0b38e3ea7234e4496d87f0a88701c46eb5441984a4562a1fcec721654bc651592f1145144be2858507225e47fa893c02b224d4c860159320a87b297452d943b8a86055c3fd531ba636202aa1cc36f23b150de1e78f06a86b15a43fb54338ff215dc8f950e585524392a13cd632192509aa18c2f30625) (ReplayFast.packedGroup 6 0x1a043b952bfa57e1ff26d6d18d0ff14afe2cd85a109b652dc0c28f1910160ab405494631df253043f88ee52396415ca248805101a4afc16d87f71daa0c5c7b2843f1b5a3f541e38f2f101e1d1c30187e920bd32f640681d70ffa33b62b687f6a893512467687fd03ae2032676d4490b421fdc7b884470fe6076c406513d9a1a530489e8ced01513e0e405829522ed4e963fa920d25ae4e92a02c80f0ff242cc76b903f1f223652685c6550fe1512678c880b101a0f8c78c85a30b42166ca24880d296e342c3fb873d2511342e793880d05be1fcc8e88d0b101652dca6691d5280a415ca3182ad1df2506c89183451d6e3e0aa0dcee528ae506c65e80a8a89352dc2d09448a8870224a2152898fee50ac70d53259d8e3be43fe94b723a6439c8ea94cd08fe124485991cb033604f49928194a8933a7440687f72856386ca66856d23a9448e3fa91cb234353342b991d4a8373b94a2b80a91a0a442a89ed4c126613c662cd85a10b461df478c913d283646843fe94b7101a188430f912305963c1c7b281d11d3a1fec3019065101e1bf48419448a2471ff430f9405296e20348918f071eca076c0e88e9d0fe61fec76a85fd0fe24a243fc51238ffa187ca0294b7101a0b7c16d87f3100a448c406904d0ff217f43fd81d123a23a7470d880d1d7a1fda891cee5294a448aa0dd41b101a0b7c3f982db100a3c643fe85a11cd63dc2a0dc80d1e321ff489e94050b42165c2cd941b03a21fdc3fd8e0f28a615b43fe85a10b36471c2f487eb2461514e2cd85970b42203478c87fd227a5014a0d8e0f291629d43fb81d10ff65104a5b89f11c26076c4e487f3270648dc7398e7b147238545368f591572137c26a94531faa30844cb8e8f16661df42d191ef1e8a425479b92130ff22b5c310861f24a6180c84c8eed0a7614fc9be904d1c36203c84e8ddf1dca4bfc7a58e6f20ce47048828e7723e619bca4b9233006a29445358a65100a200c5c08e811d064e4485c929f156e2ad45678acb1e9a461c7b08f5f1c0a37fc5b28b6316f22dd45c78f79258e2e0440190b91cea27c470992371ce639ec51c8e1514da3d6455c8e0d1e9e458c65b91531bbe39bc8a887f118ba43aca1388131486196c1f7915b1cba436c8ae8ac722f246148c08e0116c243e48ba94ad0f5a0ab497991aaa1d71d24340876e9c1f1fdc0ed87f303a23f54a5b84b3087e3d1484a8f370fe21fe430f9289a5fe4132a0dcf190ffa44f4a0294b7101a16842cb859b1e4e506c94484b31e8a383c30f91a09c1f1ff470787f9209a3b9495f91229e8b3f541d28edf1e6d383e7ea87fd1e16383c84a52bf9d3a00ac76a87f0a09b38f4040806b232a3c340554edf87360e9492d52899e321ff489e8f270b42166c944861f23414bf66948cd71bb54a2674e8e1aa83752dc3f980751f3a3a743fe91a10c3e520271ec0a9016202347865405901a136c3f982df03b63dbc783513d9e321ff489e856d0fed44f689e807b227a20342cd8f190ffa32c43fd81d11e76391ca028e3d101e40a478587f910ee16843f8941b0fea3b2c9448717100644aca5b82ab010201aca2d83a51e0a3edc84192fca8371fc489e880d0b363c643fe8cb10ff6074471e880f1e161fe443b941b10063b7ca5b8075010201ac01a87f328b60e947828e9d1da93b7e89e880d0b363c643fe8cb10ff6074479d8e47280a38f4407902910ee168476f8f6f09b63edc3f9903b010e413418c8263257e2012a0dc80d0fe244f40c3859b1e321ff465887fb1e76391c6a98e3d101e3c2c43b94b700ea020403587f309b6137ca0d8e9d1da9506e38a87f1101a0744305859b280a40a43fc877d0b461684782925d074a4654786941b1e6a02aca2b8319026e404c7e28f450ede193c3a68f91227643aa89ec80d0b363c643fe8cb10ff6074471e880f1e76391c814887707c61df42d185a1032a44f49bb8803296e1c54a6487f11d961fdc9d58e1b238e3fcc74e87351ac63782765c7f50842448aa64c80d03a216842cd810929923b2c8fd5377901a166c78c87fd19621fec0e88e3d101e3c2c3fc88770b4244f4a5b82ab26ee4d7289ec80d1dbe3dbc26d8f05227a51ba9bbc80d296e0aac9bb93d320d602447b784db28b244f47825377a5124dda6f0cddd1e0a37dc92e91449c7b0f64406506980ea4b9466390689e771f9c79d4f19901a3c6471e83db0fca203a71ece3d101a075c07785a11bc237549fb8dd3213d53362b887f69bab378471e880d03ae03bc2d08dd51ba6427e3fb8ebd1c35374e8ea85710fed37566ea8de11e321e643d18e3d101a075c077877d0b363c1c0eb87e5101e0e743fd91d323aa4b649c387f7079e3e648d18571062a3f143b94dd59c7a20340eb80ef23a6378478c880d03ae16842cb8dd51ba64fdc87387e5101e0b7c0ef87f3244a12cc90e4dd5a1ce368c78c880d03ae1df42cb8dd50fca203ca1787f69bab378478c8799101a165c2cd90e70fca203c16f82db03be078c7a887f3100a1fec8fb8f3723e234fc6b38dd5213e352433f8f8c9bc33a7440681d70fee1cf46f08804a5a30a9404082e325a13c6640681d71e323a743fb873d1bc220129d5c43f27554386776921ca70f0f6c9c3529b89823e7278ccf19100a20341f38e3d03ae03bc2d087f72856386c2b891d4a85f20349fb8f0729970e749da4f19901a)) (q (ReplayFast.packedGroup 6 0x412272ec7f71e5e224c9104e259c4a1fe2708ce111bbe39744d889af1ff2332470587f2aa331dd4a07cd591f214146776865b27dd39c670a8a751ce138567098e15146e41443fc940f2a2f48cc52050519c26385451b940f272341e452150bba176200c9c89051100937363f8841d0c9a419a791c80d07b23c8a709ce13279727cca5b89f0a4ef49dc8d65051a0a24f2c3f851a99f8a46a278fc7fb1c52116c23391b91e3e3cda6e8cdd11b9a4152869c7fb0aee43b479b4e2b9c56003c8c450d796f62e3c5c88b8127262dd28c5d18b21ae3094869551586ce3a8aa61d4c310193b063fa871b0ad213f4760549d9d7a5272a80ce292a014a4674e834f25221db2755ceab101d51463279450aa2751a418a5511887e543e2868e1a9ab3386c6ac921aa4db2f3c7e28bcc9f773eec936544586821fe4a22936eaa1b1ff41b4941f0ff2172490c4ee3998a3b8aa85c77d23c954260768e1f088e110c75e94e90fe1541e23b80b2aa0b4b5c9ab5503901a075ca29550188c20622a7fc34f1bb553f60838ddaa9f73a749e854e3a32a5184a7154f98b8e1fd29bbc80b0b964ddaa7bc7f9232a4ada98ad3151fc953d690d8e1b1b623bb2a5dd4bb0fed427e3f991c3213e3e4a979c68325e60b6c40254f3997a190aa78c7150e2e200c01a87f4a9df53342b691d49da3387c21f8ed11f3953b603d9372a1b32dc486c8b8d174153ae77c87ab241953a63f9807303b23e729c2d3850ff94b9e0f192e6a9cf15b432152c581524b1405552e18ff62beca2092e0a9cb19b44024e1983c638643fc54e3874a3edaa70c2af0d6a200c1f382db26b9537e7f7876d0fa61cec9da54dd8fa61dd2a6dc71510063ae42838df90fe2404c0188f10a77b3f541ce8f36a49f387c21f924f2779532e7ea94caa9b351448d654d78fca1c5c756511f8fca447a889c1dd03be444c3fc53b1a96e123c77293b0a9ab1dcc6e7cdcf1b9647da8c9c7f323de464c8764f8f8ff23cd442e8f8ea4f749ec40554d3852e5322a68ccc31f6d533e1558d3ca13f1b1c87652a58ff238fc80992a523b9372670d8dc9238d374e70f93ab088e1fc487791ac9bab52dc0768e96a75f4ebc405549d9e660b7ca4e54619a263404a3054879fa216b48ee5295a96e533494a4f6d815e3efc7b69486a6bb098c18854558c86488ca668214a287450ca2a4de19a4e376aa64c3d905e60c5a9bbc80b0f0a1f9c77b54ad83d240143fc8617101d3ef60158fbd25fd48a67e28683245143e61569126a2bb00ac05454a581be3a6a990d4bb09fa064a65bc2df05b61fcc4028cb72642529287fcd9d1b421fdc75e82db21fd509e406839b05963c1a65bc46900561fc273ad259242d51de1569476a58f172c91a5299854246d26a3c31506220a8481251e9900619248f491e71a8e105494c54978ace178472351f390b6063291ec5d7031149ce3a38f9124e61c243b650f1806a02b296ec80f1cce348c96e512da25a43c2667c3d1199e393c0f6923d03e1433e21c90cea9731fdc39d9220a413203c77788bf24113cce79994b90fe535ae37f8d6a9cd733fc937533988e611c47c4532582064dba67dcef323854d3e3fb84471ee140e693191d1223b07443fd53b3a7661fe2801c7fb03a23c1a8decf3326b73af416f91c299f33a7439e945310093d168488d1724594f265c193931701520638d8802a20b1db46da8770997b32f478c880b07c62032a24d0131e6932f665e87f32892201488287fd03aa520474e93c8a90344143fe8cbd0fe60754a5b91d5299a1684a4094b72892201465e8f19220a1ff47a28cf926b61fcc0ea905f0b2e203470793c910de3cdc7ce91bd200602f488e4f45997a1fcc88287fd03aa52dc78c880b23aa53347a29449100a16842cb859b207204f40a187f70fe61ff40ea94b710164754a6691c1290201d49a78195199633ec9928f9d22520a6c99c4cfba69e1fcc0548cfb054e4ce46eb8f9d1a2e403ca4050398fe607543fa91cb207201d49a7933f0fe244f481e50398fe640e4401886927754416a248805197a16848828e6b0ada1fda735c7f31cd64704a4051058fe6076c4064f45997a1fcc7a281db1019470674e93c89cd71fcca5b880d279221bc97d4f459e8a32f43f99449100a52dc2d087f70ada20349e4886f1d3a01d49d2d4811f394d6e3f9904326720b94037935a9e8b3be478c880b23b23b1c9068cf91b5232f43f99449100a52dc2d085970b361ff4719905f0fee3d148f881dd274a383c9da53a58dfe0aa44014f458fee4754a6687f31b723d1498990650ff6410c174880c9e8b3a749e44cbd997a3d140e8880c9e8b52dc3fb8f45299a15b48ea4f459e8a3a7478c880b296e16842cb859b1daa1fc49d28e6b055a3ada735c4db1cd54e9678c9449100a16842cd93a49e8b5124a2988049cd7415c9929462a74b518c77c94b7239612449d24cbda96e32f473594cd23aa15b43fb4e6b997a512440294b71e32202c2d0859b1cd61ff426d82ad28c63be49d28eb70fe2514c74e8ed4a6871fd49a190a09cd732f47358e9d28922014a29d453101939ae65e9449100a16842cb8e0f1cd5514e16d8f269c1f20349fb886f27a139ae82f8f370966386a82fd4b70c464afe87391d2a74b202c15693a52396200c772945704c633c40544cbd8ff632f495f81d7101935ae29f93ef1ad6) (ReplayFast.packedGroup 6 0x89c798522b8fea13f485e5007a96e401aa14c0e52851401e16e8f9caa1b543423287f12a5a201402784611c52203417481d901ca3e72a8ac80f073a54529f1c54927c554363fb950d101a11943f8952d100a225c71481db0ffa15b402782e907c6401c90c92631e0d49661138f48aa1b54b44068465112e1184714880505d21fc402787f72a565434407552b8ffa15b43f4952b1c8e51bc92c550d8fe220143fc836907c60ba43fe804f0ada54343fd922b296e3a6c90c87e91fda4efc8618ea722513fb640287f103b63fb28d8cbaf100a346c99a92eb236148ae3fc836907c61ff48db93bf24560e6c6898ea32952405a915c3e31d4e0e42a86c3e305d2074c1ce8f069e03409418d50af845246b272eceed1cb954a66a18f029f434ef47d0508ba116415281dd03b244146c68af91749bb337f45c690bb27ff2e9c9ff4e2b9c561fc2957c7f9255e37629ffcde928f53a7e4599218a077224c8e350d9a1b21fe2846d17b2a7550ce8598dc3286549b67af951d24d954fe7af951d9bfe54ca85cc803170242e45c5951ca9070beca414e839d0654fa7a8cddf1cdd4f0652e93c114b5430e6898d17291d3666700953c9bc7109c6f154fd822653f27bad15b21b554b6a9681db10193c7e77c876ca9b71fdc3fa8d8d09fa1c343809064a1cb43944054ced8ff240fc3cb90b2a773203c9da8791277154b623287f1112e1184233845b1c5254b467680e5101a0b7c1f393ed1f3a46e43fb8e1f0e7a3ee43fa94db03be078c3fd87f91e3e202c70c84af1eea36446cc8109206e41c48f68fc51006088c83780311992430a78fc1e30ff2077c3fd87f70e7a38a42308f9d1c3e11943f893ed21ce225c91494ef1c3649f478f8eb90f2e11d47a854db99da20343fb873d1c52118407282df1f3a387c7dc87f508ca1fc49f683e72a5a439c44b880f29b61fa43f288bf101648a484694ef0ee64c4c7818ef92976142481d87fb1e3e3bb43c886ff1b72200c7cc803105523cb40d28e9ea077039416f91b907ce06ec78354db901e33b440687f71c52118407282df1f3a387ca6d87fb207614243fb873d07ce53bc7818eed27fe3a9440553ff8fee1cf49149522a07733b440687f70e7a38a423080e505be3e741f384650fe23ebc98991d4aa5f4fdc81a54db99da2034714846101ca0b7c8dc952d03760f9c16f8f069d2b386c93e8eb8a1b3376481f90d899db54b444b87fd201233b4453848b24313c7e2c6846108ce116c6ec8f1f1b32364481b4ced8ffa402444b8ced1c8d3ee67dc87f6a1b31e4c859552daa5a202c86c87e51d2a1fac40787fd07c2474a86cc8970fee54ac86c87fd29b6474a86cce2908c2203416f88970fee54ac7ce8e1f23721cf4a96880b21b211943f88f6f1f5e15b47c2859d0a12486ca6d90b5100654bc9f082af207649849ff4fb98ad23ee2a96d52d2362387c3fb873d101a0b7c1f190d908ca1fc444b9529215e039474a87fd1f5e1fa445390a92976203c90c87f507320e741cd92630ff61fe4780950d1e4e44a48ec8d1d1d4e48ac9b750afa1b254b48d88e1f0fee1cf44068fd505be0f8c23287f1112e118471492292372474c85794ef1f5e1fac3f487f50b1a203c1ce92e10c4a3cdc84b8317078e0e42970c80d101e0e743fd83991a2e0f8ca9492192a1a498c3fc90dd1e4e47647538d1d2509522ea4592e0a17742eca4253cba79639ea8bfd48b22fd49b6a45926d1cb14f7e9e593dea2cb522c9e590bb22c939be9e58e6e9bf742ec6fd5183a176460a8b9d26d22e5398ea4593cb1cc537f685d8dfc9dfb522c9e58efca2c742ec8b150dba916436a738ce7129163992706d48b1ce23832a9fd48b156954f685d8b60aa7749b45e84e159c2a29b2709ce13147154e670a8a6eaa6f522c55b5535a9162ae2a99d0bb16c554c685d8b64a56f49b45e94cc3a4da2f52952ce13146d46c67148461101a0b7c7ce80e50ffa4364a9688a7296e225c3f4880f073a1fec90c92632a1a0e648d88d171d2a0f8c3fb873d254a1fd4793912923b2347466152a58fee0f8c27e92211cb615049b68f272252476468e8ea719964a92661cea719864adaa96c8972a5a1fdc39e952b101a0f8c16f92292a5f1fdc70f94ef2a4554b644b84611c52203416f8f9d2a561fda96ecc5d25b954ae07287fd0ada3a62a8dcb8b16e22e9ca8d5529a96e3dbc8e94fb385463ecaa93d3ef24414f5e9eb91289c2f385c135552598ba45d2a6dc3e710193f363f88cc91f993ece10f8f30a1630f8c40650d9901a436416f83e71e0d33866dc8ce0aa471dc4a91876ca1b3203416f90d91e0d48ae809800d02f248aa86cc80d21b242c41ec880f0fd2225c7d98e98a1630f6440787e907c6202c16f84650fe2225c2308e291f3a46e470f8faf0fee52ec27e850909f2167439e856d0fea4a4ca8c90b519623c2c7528fc51df2200c3fd87f9006240ec85894daaa4736d480855219a06416a86cd0d90ffa0f9c40650d98ffa037c8e94d8d9b1a1fd27f6c2e91fd94a8695087fca21701ac8854e5f8a1a13ec6ee515fa4da2dec5bb8b91174a45f46f4915f1cbe2f4c9e490d89e87404c7a15121a2421fd2a8fcd951bb144b6896818e9c7f05946564fe78e763f9a7a1cf431c7d54765b8951b970e51ee936947a9c173f147998310a8f72e8ca3d506fa09241bc823504985e6))) (q (q (ReplayFast.packedGroup 6 0x4adca9d918aa64320340ed8075101642e46a487fd0fee4c843fa8f190bae172c65687f9242e52dc835880329b620147f287fb02ca064ca5d930f27493f9603a82df07b2175c6568fe49e33352485c880b26421fd40ed80750ffa1fdc74b8e9b1e16391c3fc90090c0632b481487fb1e323db40ca809129764c3c879532183b601d43fe87f70bc2525ca0b8e9b1e16402430190290ff64c8470d8e1f098251bc89b945905ce450a85cd0b907c6203285ccd4921721ff440585e3250e203474e8e971ede0b7c7824f098b8e3c2271fc7fd0b7e3c22821ce1f0982410a85cc80d07c6203474e8d490ffa1fdc40587350e7a1cec40290b9195a48c42e587f91c7e1ff440587f71d3a203439a873b0e7a201485c8d491aa632b403a80e105be0f647f287fa9aa7202c3fe87f50bc232c43fd8e3f1e161fe285cc80d01c20b7c405807503b635243fe87f72172175c6e08d531e323c147858cb120523b7c3fc87fb209a50a477294f1032a3634a5d90170b4932b60ed90291959405e3f8880b0fee4eac9728e3d238e200c7728d6120ce3fa46ee8663250150a6039804f1f7a035c05480b701763c32a9ec7f72436221c9105151855234f289dce5f1e5d352640783d9101944ae9758ded1ef13cee3fb84fb1cb533267e2876ca7b3202c35793d8a17342e41f3880c9d473d8470250b9a17254b440681db1d46484c66487fd0bbe15cc79d87fc9d47203c1ec880c9eeb377c7ba50b9a172202c1f1880ca447485c4519222a17320341f383e321723a8c66487fd0ff217842b98f0aa17342e471f80e12426332489584bd293d44ae3fe8ea3242633242f087f70ace391c305860d282e42e471487170fee13f42b381d3226e178416f91b91f3a02dc70f8faf1e1a471c70d8dc90fe202a439d8ee5225614dc4018d4f1aba3fbc6ee8d490d0244ec9404e019cde38048a8953d22b62ddca1450b98ff620341f190b907ce1ff285cccc910161fdc2b485e1196134265d68d09217138fe0e78e3e9d47203c1ec880ca78f4f1c3fc4cc999921ff41f3880ca50b391c44d9216999333241f1880ca797485ca5b80ae999333244064e739ce64f2a8f5d1e7110a46aa9f6d2f922bd48d640585cb24694cc60159330a1732e5c8af5429a85237626ffc80315f64a9452795390ff651045348e872a6a2b347a68f611c0a54c47348e73279628cc5258a651d0a54dc56491871ebe37fca9990d71ce23d3c8b18b811cc2522c700953d16ee37645c59179174e3d746f490db22b645447378ddf136226bc25684a921713cee714818f2052391a664c80b19921fd471483d905be203c79d85cb0ff203849f691eb205205947f287faa9b71cf434194da9fcb076c0c4937329761fdc3f893ab1c36471c6e48e9d0e7614ec7828fd5206947ae66481db1c52063a9f6c56d0fed3cee40583d9101e0f9c66481db1e7638a40c790291c8e15b43fb4ee791023c12a4ac5cb292933269098cc89ea33d448a85213901a1fb41f1880a999320341f180e1101633244068e290fee1cf4452880524261fc477381db27d93b9e25e83e71aa71ff42eb8e96a42720340ed9212a85350a48bc5213901a484c1f387fca42720341f387f52a5a203466492130fee1cec39a873d100a222c40585d7114a38a49d591c71ad211a49f68e971aa60f64658906b101e1fec4018607226e1c543fc8e3d1dca3b9c3ad86810d1244ec2d18f9ea277198c33091bf227643246ee878123d53b9e40588030e2a3b9c7f75213901a0f8c4068cc90fee229440583e71b831ff42eb8e46999354b43fa8cc91c5203848354cc9901a33241f387fc999333243fb4ee79006203c40585d70fae168c9d74cc9901a15b466483e707c6391c2eb880a999315b4401880d1c5203841f383d907c6536c7f1880f10161a0c3a187470c06175c7c288051d721fec25e81d32749536e1f1876d0e2a202a972d2e5011a4c627d8c0df0ff946de0aa8dda9fef3fdc6ed52358f0a4eba73cc7fd03b247529d2c2e927494efe8ae802b054e4cc27bace6f1ee933366668dd6a00f3a7479350c382d23e3aa95c2cd24c950a686d8f5c9eeb45e48a88f751eb9397672e87f6aa1b39bc8a8552d88ca1fc4a968805009e1184714950d101a075ca14550d88ca1fc4a968805009e225c2308e292a1a203c40682e92a561fdaa86d50d101611943f8952d100a013c44b84611c52430c80393bea187430c3fe950d101611943f8952d100a013c44b84611c5220341748e7903a61fdc3fd8f850ada52dc2448487246a32c48db8fb104363e8c1318e9d20de536c6648031235d3ec62308e29236e225c40587fb0fee15b4658880508ca1fc4233845b100642d438a922b0b3a164c3be945d1bce3b1c7f68f651faa3ec47e28ee71b8212bc77692129f631fe44028fb11fca0c54812822925093fb674e926120c9430e3fe950d0fd6202aa86c4650fe254b4402804f08c238a4a8690c328513cc62b494daa18754340ec880caa1b543444b90c31cf31ff48048e470ada1fda861c7fd114e5434804889709164862a93c6810eca549aa86c4650fe254b4402804f08c238a4406950d03ae50a2a86d52d100a2034a8684650fe2013c44b84611c52430c80393bf9f0a1fda861c7fd0fd60ba402781d30fee1fec7c2856d296e391c91a91b707c654aca0f90c3101e4efc1f18e791d4e) (ReplayFast.packedGroup 6 0x4be45d78e831596461c8b48e051cc22b148c28f5f22fe54746cc90d727da2ddc5d28e0722fa436c9c55033a7da4b728f5d1eb100552a6a0f94a8a67b1c5438b8803267a1fd293bd3bf0fe9428e85187fa997f32fc93b4ffd806a02a2a61d4c303b62032a61c07529853eae3fa85df1f553b0e3fa871b2241530ea618ec31a92203416f8f271a62202c0c48cd31a4a376c15693bba41a349c89454a1a942202a790c71b291a3c82a61cd4929853a6689f917aa7630c4418b8fc5204a4a4c4074ec39a9220340ed82df1d860abc9d887b11172200c74c87fd01ca0c449dd8fc5100a1bf438492a71ffa53343fb8771206643f2945c7710fee4d347f44e999d3215b43fb4e99a7623b0c3d887b71d3220340ed93b10e121bf476188b910061ec415782df1a920c449dd88050fee33e481990fd20814d36a338e51243d4ec69d894cd1a923ff49d8856d0fed4ec607093b1269a3b0c157880d05be35241888fc503b641fc953876ca763203416f8d4903b63c1a91ac7e724694d3603a934ca0634694712534d9d861ff43fb934d0fea178481894bb23964ec47c24f398fd63ce2818c7fd1d860abc6a4880d05be0c5c0ed90310326203c814928aa69b01d43fb880d05be076c6a4818919f252ec7ac934ca79b0f3c18a4ec380ea3b0c3fa87f70ad2203476187f50fee076c9e68d49101a076c3fb91c11c463f5482287fd01ca0b7c70d8e1f01ae4d44719818f21ce06ec9f54e23901a0b7c0ed8d491e0d41163f58ec30fea352440681db0fee470479c8fc50ace452438b85e105be3a641889045101e445ca0582ad1f8e47ec9fb87850fae1fe471187f101063ebc9d690cb26d141166a4880d05be1fac76187f503b61fdc8e08f391f8a159c2f08e9919ea0c54188904505de40f41ce87fb297e3d047b787f12a661fe40c4912d217e41baa5fc7f50e2e159c2f082a1297d40f66a4880d03b60b7c7834ec38fee203416f81db1a923b0c81e87fd1ffa03948e094cd02121fc4a5d8ed11c3540f63f580e10fee15b476187f702121fc4a5d880d05be076c6a491c124be386c98788051c3e3f3695e90c69d8720340ed8ec29c2f4c8470b8fcca28f1fac7cf536985be076c9b44cbf997e035a818c1db208a0622821cec7283e47ea747c7f92186413409a9474a5bb4b74747509da13a3a3a733ce671d1d49e638292789d3751a4189506fa0de200aa3cd13d1f954e2e9c59478a927524c40150939f8a0c42731d1651cc62e245d191569d1f3a3c9099092a39f29a4a9c4e139466384a8ccc2b11a793b4e1698e8b87363c1a8abd1571d154c0e3fc8da3260542e621585cd2172140427b8ed32332473a85cd3571cb64662a9dc42b0e364d5a866d179219a45f4a9d54b3869e52ca942d41f25093ec6a77856d1f6147068e0873d1009519e7c88d4f1ac2408a8d8c7f7088e42129c3d3870ff954de6808d05291d3826a3c8e09219a453aa5fc189031e4f0ca5d94beaa6b3a747935087a136421aa99c56d27893d6698787f69a2b34548d94e878fee4eac744d4ef1c3543462218e5f243d52963fb8e1b294a4eaa94ed29d22894236a7891fea10b42143fb516187320e6ca7b51739dda54f2861c7f9011a430a85dc567282d37f66fe90baa73f040c9cf50859c36486c6d58eeca0a3414432b8eeca5b7046496d512d99d605a4896543da27a466440152b1a5621fd286aca6521aa50f4842950c9e433be438b920ca5634db49585087a10e3c82745ce8b22e630948b0908d21a23a22a9dd4791c1145660ef8214a3b33be43d591d8a2e745cc8ac4e899d1254eaa9cd5391d0d385670a8f58a56f54e47ac4e139c262942952d2a514a1330e7098a4e9cef4a945274e6f9cde39da746ce8d19853a2e74592b69c07380ca994e879d0e54d27accf592a693a1674295369d033a04a9b547d8fe651f48dc55278d12549a68ccd192361538ea7187faa8ab51548e9505ba0b6519a70cc5dd1c3141fe909907e99db35ec67654f5a9ea1fda667ccff199d4b2643092c8a58f4b1c3fe4ff5887e3fd2a4ad4950ff94546a5b9150a9e7166ca795497a92e1ff2875c6ff21d54a1e9c387fca6433a741aa5379a99a05827e6cfc504d1502ea0587f4a447488c3fe5285a50a1ff29ebd3d7101532fe65f8fcc9bd33ccc1db545b9e1a4cca69cc7090e721db2a8dd0131e214d964018b8326ca546aa98cb8f21ae2e0a8afd15f23f14856a5b80df24294c363c0930ca2fb45f46614e059c0a54c28afc7d50eed4ffe5c393fea297452c3f85335a66a457a95ac7f10fee4ad42218d38a7471fe480993a31bb545367e28f94a9bb53748fc4f2582063c9269ccd63243d416682c8d392299418640787cb101e18448304ea39d4654c2972d0ad10094c0640586fd2601352640683e71a914c6698c803525ca019ca2d4d498fee484c3fe856d1a91454e8a98de926f22e929f6c805175e4fb27face1f08863fd4402531999c6339403b93189a1f457c6878b969a9320341f1880b1a921ff499085e3250e42e43fb92851d2e203474d8f0b1e52402430190291ede1fec8488ea5208652ec818819301061fc4a9e850d228d40c6a5d850720620652821c2df0ff21fdc9108e1b2512451c0ab9043100a37d4384903d0fe23d0ca0a5321a6420f8c4064f099e121ff28bdcf911fc551e66fe90bb171a2e8c5ce947922f6)) (q (ReplayFast.packedGroup 6 0x1fe41b4939f072e4dbc1a2839910064a447b282db100a337e39e94c6a0df20346848ffb1a6606240e887fb03ae06343fb856d055a415c8c68367283e4a143fc92170b8e52dc3fa8f53015e528466388031bae4bcc16b8e07062e3a748374d338bae16fc6d6522f8ba6175476a87f51d6e1fc2795c1d103293fee1f1880c9a1334241f1880c9a1334243fb80750fe601ec3f8843f00d6020471482ad20ae518c7fd87e90c56203c4068fdb237a46341b390250ff2442c18b831b0b8e3d1c1cd8f2b01d61fd468e922f294209446998cdf1c2d3fee3fb8ffb1d3a1cf439d8805101a3f3416d910b1eca341c76f936a9ff71fdc2b680750fe601ec3f8843f2a1e43dc3fa8d0928c61fdc03a87f300f61fc421f8fcd22163fec74e8cf9101a3d1c0e8880f1a0e1fec301936a9a0f34446838f649ff752844018ef90fee15b41568e072a3241143418ffb101d4dae156936a9f9b3424a318ef920ae1fdc2b680750fe601ec3f8843f055a3e0c67f83670ff2203c456951926d71cf467c880526d63b72684c7f71a1201d43f9807b0fe210fc03580811c520ab43d788b10bc2172c3d087bb0f721fd43fc8fcd221637c41b89193101a1fdc2b687f3087e0ab41f18fb7072e1fec1a28803227e47aca4894b70621524618d9101204a524490b51eb8fee3f148228fef23d637146de913aa3273ccc40683e31f6e0b6c1cb87fb100a0d148c988029f9b3f34165880c9f9b1fdc2b687f3087e20341f18fb70ff63f34a548fc521063fbc3b68f470e764ea44074fcd85e24094688880f1eca180c74e920b2a1e3a9487e54a987c60ab418e94b701da485c76f94a8a6d752dc101856d242d34263fb80750fe601ec3f8843f0b320614858c7f70ada386c8588cf899c7338c67592f5059234229fed3fd031935f6156836f20ae0e5c2f0833b0fe93ede0e8900a9bc71a2421d8de2a25f13f489750c587d603b410a4d8ba012409440786072052180c6c590c51f6d543ea8787f69c7f461c8b88ad7158a38fc55e5397a0d600d49cb54819f8a098ca40876e9af31fcc6bc8d7d08b24fca978d2f126d61fe491987f49dff047477f87f4a6a710fc22f8fdaa87750ec9a950ad85f60c5a815c543205554c65bd9530a7171fdc2b6921a9da7072c98b4f5785963d5a9a5c7f50ae6171c9a587f725631fd427b850125614d2e3fa85730b8e4d2a9c7c2ad204a0f749c794469ff73fec402547d8ffa13543069216a80b3b443fe551faa3e50127dfd271062d4bf697e8fbea24f14ec4019051253e47aa768ced10fd6352476891270fee530c2eb8f850ada51f474e880d05be0384769938b1c3642b42608fcd10093b4e3fb94c31da6203c2b6947d1d3a203416f80e10a1213e42838f910fe201cc85d831105563f8c401547da24e203416f8d491e4d524e15782ad0556524a769c7f71da63be440683d9224e0b7c0708f2728fa3a741888fc5226542ee74e8fc52986449c76885d7101a0b7c0708f850ada4a6ca914ed38fee203416f80e129a60f648938ed11e0e3c9c769839d1f361feca3e8311217644b42b692c6a25b20341ec912d05be3c1c1cc8ed31e4e0384a6191db0ff144b640682df1e4e3a742b692bca3b73a742eb8805215a476c8968e1aa1773a748938ed1101a0b7c07094c3217613f42b3929b1c3551f640682df224e0f64783839d0ff60384a698ed31f360e647ea8f2729863b442eb82af05420aac786947d10061fe48ca91970fea410ca5f901306ea3e3c7b58f771996160c73e8f37096e46e2821c56d2085465e2b39197292d51f640682df01c2534c8938ed129863f541ce90950ff651f425b9494a24f076c40654bf8ff202343fc8ddb202652fa8edc56d0fed44b63fa94bb0a0e1fc47de80b31e5a4654809822d25313d0e77284910151410e74e8351298e20128cbc7f90bae1c7c27e9197208614dc8e581271eed3b4640682df01c2202c1f182ad062e3b447a1912d1e0e1fa440783c722513d0e405880d07c6530c2df87f90fd24634407512d901a1fdc2b681d30ff644b47a192189da344b4070880d05be202c15683e306223f143fb8ed10ada485c78f8f430ff6074c8e04f4390160ab440683e3283e44a2768c80d10160f8c156920ca25b038440682df10160ab41f183111f8a530c8968e9d1da218c43fb8f431df21dcc45f880f29a654ac7cd91db253642a470d90110fea141c6de83450fe2449c24a849123554a6e70f929aa3b7076c4064f439da23d0c8ed87e9101d476e40582ad101a0b7c07091da9e87076c40651db901a202c1f191db1e0d3b4689680e1101a0b7c40582ad07c60c4474e8ed1208a15b43fb4ed1901a202c1f19462a0df3d9485fc3c7225144b640682df10160f8c79381db101954ce406880b07c646347b2880f1faa1d1c933540d815650340544f6f883600cc3f853cf82e64f3aa8fc80f0af215ec7c8951e9e8315dc65e85a4a75b41dc9d6909aa97f05e47c74e9f9d3e3a5a7a8cf5122b5414e1319052a98f1a0ca63503ba0761fda857c7f1021e42ba8dbd43b236d40f69c58f9ca31341c48c491eca25f44bc3fa4eaf85623aba9b4d3c71bad462611188029cab39548c453ad9bda3e427d7cf9b01514d461a28802a08b3be47e2876ca4d349a44054e23a01207fc723531fa63e202a9c5ce1f1c354926924861a9c0f3c7ca3150d7900a) (ReplayFast.packedGroup 6 0x39cc6618a691d0228cc5258a651d062b2c8c3917115aa2b1c86d937d1ea1473e57d92371ce6330c8e78a691d022b3c5198a4b14ca3a0c565916f1ec238147068f5b22c62b148b88f5f2a3a2dec8b395310ff22b5c9be948b1bbe3802a5ac4ff00f61fc278ed4b700d636b272ed2ad0fee3acc72e8da11e39488e18d884d06294c26984880a9b5b3c34a164fe1901a0b5c7624ee7901a3b9c7934e9b85ae3a6a731ce691ce6330c5348e811592461c7af951d1466292c5328e83158a46148c08d9916ee2e2c70a8acd1e9a3d847028e711e9e458c5bd91672a62454c8a5849f1362398aa18c4592861479e2b98f391ae24202762c80d03a23b12801c80d24c617f4801543b843e0a7483d502ba05650eaa0ed41d0fe53dd68d2857703194d967348e73198629a47408ac9230e3d7ca8e8a33149629947418ac5230a46046cc8b771c2a2b347a68f611c0a39c47ad916316f6459ca98915326ca37647fc8f74a83b43b4a0e4d73901a074466a4db3900635ac2a493ef210a3bb43408db30ee635cc8f34cd5901a0e748de8f06a3e747cc0c4551585ae0b2c40790252a2a375a890c7f51e4244827fdc7e9101e41ce8398de69afb0fac9064d099a1252ec6be8ffb0306530c3f9934f100a0b6c4064ffb855a3fec66a8fe10fea177c2e385d30bc236b43fc880f244644a41f1880c9fc33424a5d81090fe23f846a494b50fe53f8668481090fe252ec7f094b50fe5335640680750fe635f468494bb05b64d3c40254b5a96a1fda911c18f2052068405794b701da488a6d6c3dd1b5935f66be880ca2af30848ab54b5887e42c2668c82b031d35f63fb8ffb1a1252ec1f18fe10fe635f44078cd10ada4d3c40294b51cea42c421f90e90fe2041c1a78cd4a96b52dc8294d7d9a120f8c7f087f3297635f49a788049afb0f8c6be87f51b5b171c2f08dac9afb34240818de719ab342466a8ddb1afa1fe42e385cb0fea4c94a314fe1a98601d40708fe10ba617542eb80a90fea0504a314cd19a1252ec66887f31da2076c03a94b501c218a474e903c99a31fdc2b6880f10060f8c3fb8ffb1a1252ec66894b709b60ab41888fc52806042498787f10e7610fc8e395350302074405487fb028214ec7f49088a8070f8c4078cd1296e0ab4188861d0fee3fec68494bb0fea1784a01905724ae3b1c9fd8e9d0e763714402903b1eca353c7ea90549b8b0f8c188873b1d3a52047b28f271b8a21847ea91a2a7f71fdc70d9221088e4fec4024cd19a120f8c66a87f71ff6334473a8f071e4e3a74698930f22f61fd46f685c71bb635f43fc4d4b855a440266acd2102161fd42f094629ceb07440eb8e7499a334246688df507c63fec66a87f102121fd42e387130ff235f46ed92911eca3c9c92e81d7244533566ce8da107c61fdc7fd8d09297610fca878f1d1d3a20147b28f272a06218473a4cd19b3a36843fb94bb020e040c6688cd50fe21fd421f84210c9a171c38991c7237646fc6a58d671a6e35047298525248e149a7fdc62f1da21fcc9098d0929761fa4407880d1ff64d3c40282db1bcd3fee6848ffb06d20d943fc914529f13fee458921320ad342615687f714ea34247fd8d33116218bc3138c7b20ae518c5998ed11a4e1fcc4e4923d0ff22b542e385bf0b924dc43fa8a43157a06240c689971ce652841a08e7110b6330c62e880317021fec57d92b70fd24e0ca208f4f159a203c84e8c8918424f7c53491631e9a3d2c1b38e7f14963a047b0948b159238146cc91871cc23d7ca8e953116ee454c5c58ba71a3204dc66b80ad01524bac6558cc701b645d4724947b02fa05fc5c3923f2482490c5b8809716d2169c7268cbb026134665998a7514864dc47398cc30fee51045348e811592461c7af951d16ee4adc5668f4d1ec23814a988e711e9e458c73087e9101e3d2c6108c5d0fea0d044cb82ad1452346468d8cdb22e645d462b8c5522561d643b083c506c254443f8802b22ba3d9c71d8e431ec603ac4028e1f0c964de48cd81631e6649149908f64aa2354443fb51739bda2e2c5d391530fee51049c18a751bb251ec8bc8b871eba2dc486d944d22b63f9ca8690591c5610fca8791729a3328a4a988b7717162e9c7388f4f22c639848a9880f0fee51049c18c5d06823be453a936f25d637e468c9175088e1cf49a786831bb251ec9c58d590ee645e45c3853f0a7245047ae8b7121b62dac5b4944d22b635cc32f8e5f0ea654343aa8ddf20b2492c9978e54a47b34cc4588ffb231a1fa44074d339ff634243fb82ad0ada2034699880f247a415ca318ef91e564a143fc85c70b7e17243fa94c3031252843f981d703a2200c90b87fb296e3adc97987f11fde381c21f873b27514a16684880d1a66203c7fd923d20ae3cac3fb856d055a4a142ea85d30fea5284401922f01da075c05781a1032948be2e987f50baa20343fb856d245e485c65b82cb296e38f2795d41f20523cac3fd522f9da21fcca318ef9101a1fdc2b69217296e48bc9798e9d19f21cec39a8fef03a254ca942c189031a3edc0eb902903421fec94293caa47b34cc407880d0fee15b47fd8d09055a1ebc2f085cb0f761ee42eb85e3247a1fd43fc94c3031a075c0e887f320521fec90b94b7015e3ff475b93fd2956200c3f88397062210fc89f91ea9a6720343fb856d1ff634241568d3320de17842e587b90fea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a6a9b1d4c30efa1c242e2880d0aee1ff40ec87f723821694a1e8e291f6247547438e1b26261fc4261947929d142863be87f50ff242843cd9362a48b491489e8ecf101550f62e1952d0b494916922943c997f530c65f84fd0fed32fe6a48cbe9d631fe43fd85771b9e4d9c75c4cbf8ff21fec65f8eb1247e401440681d9257e4854a6191d31cf21fdca668509217e202c2e288bd0fca203c16f880d29861fe42bb91c11e0e1dcc9b394caa17f1fd4a618eb1247e32fc3fc87fb0fee141c3f8802b00e620340ec92bf0aee42fc2e2879f21660ab4a8390f8a17f1fd4a61923f197e1fe43fd87f70a0e1fc440681d9257e15dca1fc02b00e61fe4a6182ad21f202cc89485c308ee50fa802c80d03b21fac3f4880f200a0b7c18b90bf1e0d3ac63fd87f929863ac43fe8f170ada1fda758c80d03b232fc90a94c30ff21fec2bb92bf1d623e94a7787f69f4b530c3fb84f91d723f9c6e787709d631fe43fd880d03b232fc95f94c30aee3ac474e87f70e7a152c402900d23ed3ac640681d9242a4414a7787f6997f037c768515594523bfc51554c99b3a368c9784cab96ee32aa95fc5fd257d41864078f9120c154ae3f8952b05be53248aa8cbea42b501440680e505be35247e29215055e0c4290acd491aae485440286830556200a90ac7f703b235246ab9215200a474c87394c309fa1fd48ea815b1f8a3ac47d28f07069e3f5491c50058fd63f7a90ac1d91a9248543fd87f92986401467687f5225e53343fb85070fe243e46e591d3298a4f126e5d0e70a121fec3fc85770b8654d43ba93671d72372c9da512fa9861fdc6a0912e99db530c27e87f6a00b15dc405931b28ba1df43c58785101e1fdca1790050bfa474a6d9c54b1b6542e685c87f6aa4f549c3fb4f1d81023c727a8d2ad1ea1378e2b78de2a25715b48954f3d9e7a1ff29e2d019278948c63fe85fd246152b63fd94ad0c31395e3fc87fb02ee395a9a6d34d1f2145868b087f8a24f150489350b9a1721fd2a93c76b2a4d4256a3d90949ea33d443fb551587c65452825c3d92095434686887f6a2b3072c8ac4de389b2378a984c2ad261135f66be880a9ff7484c7fd50dfa1be203a8a5d14b0fe148f691e880ca23f447c4055147a28e202a79ec56d1e7949e693c880aa9670b3ca5953039b3a4c0aa9dd53b0fe94c36986880a9aeb35d467653c58ada4f12a73d47b29cd3d0ea5b8f42a53752dc94d4e9f9d3e1ff291ad2351015388e9098e229da33b443fe50198b96491a6dcc8b1248d41a62f092469c670abc6abc2df27c136fe6df8d56a42b352490a4f178ffa51ec78b4ee19df23b8266cccd91e594e0640582b12249485645b8803242a1fd438b880b05624e0290ac75d0ece1d8c3b488b710061fec3fc92150ffa03947195215a9861664a5d8e4d0bfa485403a880d1c8e190c9cd94c50fee065437e8eb920d241841698e8a9c67530c2cc87fb1c6636e480c87f50a5236dc7638f98a0331ff40ea94c30ff61fdc842850720322014a15880c9b6f1c5c9eb4db99b7236dc7cc53679b7e4d9a9c8ccc32722384a855cff521553956873860323bd41ee83d831aa65f50448124f318fea3cc43fb5323a99a1fcca6192bd218e4c8c3fb524b8fee10fc72f8e1aa11b3be48465141a96e0abc24a80a8a927524c054538b9f8a0c4aa96c4612a5a1fca922c0731d5d41ee83d9024a09341246eb51bb8fea46ec44691dca6f31acc77b4f6383ae0642895d2411e5142b606d90aca2e7484c78354d1998e53427ebcf531fad32ee7e48f12999b2034773819505c63332a24d195289150b6051942c9c9b20340ec8ed0a487040c0b3818ca483178c923526d95fa49b267dc7f3088e33ea7a0c2ef05960c52a16c08100d6029ca164ed99db21fe284acfd5073a42543fd84b11e8148fe76887fca8f7175c9234e49aa1e43f28b2d1f11a7e4aca96fc2ab25bd438687087f6a66b20145d79334a677042403d802b2676064a77ec7fd01da0f847bd53ffa7fe45d2731c07b021202c40cf818ca297089c03e91aca7ff2de45b88b8f27fd54e673b8e691ce628cc5258a6b2a722b347a68a651d0a2b248c391691c0a3a0c562918522d65474a988b7719562e9c8be8e7122da458c73091532296398c4d78efd22ca37f45d1915699572e345c593c916e1335ea5b83169fe302347f84d198c061fa490b54a1844e429a91ec2db28a621847b24d2799124b72a1cc80b26de50e46ed4e1da4ba404a923cd091015394e72987f50bc23424405517790160a6c8bb4e539ca6075c4064e539ca6491c3fb94c30fe610fca7687f0a48f18bc314862d1ca6530c3f98d091016172c92387f9101a530c70e818926521fec71491c31e660f9c7838f2729f23a7484186fd210934ce7998fd51e0d53e60769101062a344478652478fee4c3c40681d707ce33e2745c80d07b63a2aa7fc35129fd394e2eb8d09101535061a28803055a4bca69bc34510061cf43418f1ea2c3078c8b04fa59f4a50126b3c2ab04c64e5a6e2c7fb270651048e74e8f99d601ac747545b85ae0b2ca2d519b888e466a86fc2ef21bd40ee3fc903b1b89468e1678f64a077484c3fc87eb0ffa078c406903b03ae474a81dc7eb01da1ff26e2d21323193d4672f8f50a4af46940c85403a96e03b490c503d9f8a36b2700ce5f1d7253b43f84f519c361d047975171a46e) (ReplayFast.packedGroup 6 0x5314a2b94c30fe644d4155912310063b2c3f8807b031e02c46638fad27f653e47835457a98a0abca2b94cd25ca394c94987f5267e1fac9619148a98b4a4c989880d040a0804a6287f305be4beaa62ce53040a4a4c9728ec310061fd4a6691351a7a43dc3f851359ca60804102820725264b944069135299a1fd499f871723ba34ec3f581fd298a51546b68fad0fd62034a668f0721f6479c7c48e1aa8af4b943fa933f0e2e1fac7298201040a081c949880d262644d40fe94cd055a515c7d590bd0fe2200ca7484db28aa01ec24691bd1f663e1c8018edf28321fe2a2bd2e52526394c156933f2626203410382050402515c3f994e926561fc49ee8396a8af4b9415682050fea515c40194cd1a7a43dc3f85457a5ca4a4c72982ad040a3b0a99fce53040a4a4c972880b055a4cfc7618802a7bb1fd44069135055a3c84a6693dd2246515c6828e1b21ee3eb47fa87f31e0e345c7d7533f9ca60814103929325ca1fd4100913510160ab479094cd241a448c19f8339267e01d403d87f321ee1fc299fd2932626203497287f5040e081410094cd267e3d0c05487f1091a53a48de8f871e4e34c470d8ddb020e374aa74c7f305be53a289ad40b2242202a761c7f525ae3b0a92fcfc906214b969498207040a0804a66880d1f5a4b9492f8805101a202c829880310160ab418b913510160ab467c8f0722524a8c703525fa4be3dc49a787f11c3e53a27d6c2db1d7a3eb2972ce53040208140fe820725264b929aec2ab26b94b963f5880d299a33e470d8ebd1e4e3c1c972934f087e20143f892bd062a0c446888f9ea6e7510c9b94f9f855e0d4469894ed05420aac15688030e2a3e7ca2e877d1d8e3fb492694f6a5cb4c8c97254d1a9a2375a7bfcf7f10194a4e10382050402533494994b5276232dc3fb84fd0fea13e4284850710161fac40694bb1ca6527470f90ef1f8a0c4486382af088e0a841559261100a200c7e4871522f6163c79391fb101e3c1ca1783511d8e498c8b050ef9c3e1fc43f587f70eda3fa438a880f100600c487792bb10ce54ac3f950ef9c3e1fc4863904b088e43bc736549d90161faca918fc51fc60c4265bc7f7276213f43fa85092526202c3f594b5101a081c1028e53299a3af465b949d2a463f147f191c8a7634a4c40587eb296a20343fb8207040a0804a6693b10fea33bca328fc50eda1dc48828dab1d7a43f2a32d4c3101653343f587f705b62014a63880305563ccc3f9939709b651948de910f0fe133be40587eb1ca633bc6d08d9f1b6236ac787876d055e424a677d4c30fe6202c3f587f719de2014223926f06224f84a849040a4df202c3f58fe299df202c3f594bb257a33d418a8311031206447838cef198249ba9d8d3170fed52d63fb8207040233e2949c7f7040e080467c9292a5771fac75d92baa52720343fb8207040a08049498fc5055a4bcc4019101062652d427e949d272e1fd2a5ac2cb297606249b194b519fe1fd46a08396a5270ab440687f72976081c1028201299a4a4ca618191031202043f98cc11c5201ec3f8843f09f654449d887712a13441487e53b18c6a4ec2949c80d0fee52ec10381fd040a080472994cd09fa141c28484f90fea1fc4949815d02b6203ca8495230c4a18d48ae8e2900e601f403487f3276346f49d8515d901a1fc401590b7100a3d4c90d87f722ba02cca96949d062e42b4a3682f7214e4ec4a3091951bd6331c662808b1c86520c7748cb31fb633ec91685ed1aea3bb2853c80d214e3ecc7da9173045a34c470b50b79ea61fc476e82f3216e02cc7b38cc52942375aa84c50909f24a4c40784fd0fea141c3f8802b101a52ec70f8ebd2a120c5c40290b722964e3c0598cc51c85446e75b87f09d771fdc95e8ebb2235512ea2590489fc70abc1559261100643f47f15363a21606228a4c7f50e2e4c448a451239dca05148914d5783c6077c65f4e398efa38e2768c3e7101932fe65f80df1da132fe4068cbf298635246ab947b0ffa39e40ec94cd0fee4d8c8e08e1aa6c7530c4068d5728f61ff49b1880b0ff217043fa87f71a9207642e1807527561fc47e593bf1a2e0b4c7c34fcb9c3e035c7e582e91d75355ea6187f90ff615dc65f87f71aae4e6c4018ec11a9220349b18ed103b2202c8e092bf00ea3a1ca1f87f09aaf35243fb880d26c6530c3fd8ed103b232fc40587f90aee4704a778e1b1c3e355c2a0853b00ea3a1c3f88f9d098636a42d24f9d9f963e74686924524ed36a6a6187f90ff61fdc65f8d49101a4d8c76881d91016470403a8e870fe253bc6ab85411b5243e49a14da99b52530415690f4a73735243fb880d26c63b440ec8cbf101647049cd80751d0e3abc3f8539b8ff61fdc3fc880d1a924d8ca6185771da207648e092bf27ae3b1c8598483273533866708ddca7374e6c79853639a92203465f93631aaf1fdc6ab87fd03b24704a7792209aaf1fdc726856d23824882789c6831e26355a9b1c80d2986076c9b187f90b8a352465f87fb0fee4704776878b0dfa53bc9b387eb29e601d4a5287f0a6cf1bf440694c303b61fe42e28d490ff6474c9b387750ee61f947e282df101e50dc18a54f38106530c2e285fd0fd63ef4a7993c522821f229b1c7f9298617146a4880d197e1fec2bb87090efa4d8c72687eb0fee1694a1e8075278a47042b684bd294a386c3f88e1f28f2)) (q (ReplayFast.packedGroup 6 0x3a74a8155299d3250143fb84372a523f6a81bce99206e44ac3fb50379d32136c3fb94e721ce075c8624e4d9d3253349728f28a22b353c88a85369ed70b5c793526ba4d6201297ed25d1dbe498c3fc919525fa3daa953c3e701da433a7d9c0ed219d355e15690c506e2069c0578f5522154f9e3f593e6a26b0ab465d4d49901a0e741ec91d0a38350144e44e998fe650163fb94051d3247046a4913521ce355c407880d1f66202c95387e51c9a40dc7d89337100600d406f90a929be530c88c87f90f0a467465f93ad1e5a3b5c7f48fc528bd32fe65f880d1c9a0e8c7834e99a66e3a6440153379aae203c4068fb3101644643fc87851a921f94a6f92a71c9a1c548fd82af01be3ec499b4e99901a52ec6a4913521ce037c8e08e991f8a517a74cd4df101a3ecc40591191aae203c3f294c30ff21e148ce8d491c9a3ec49538fe91db248828e0c2df101942a640682df215144d689a880ca233037ca61880d1f66202c88c877d1a92355c40787e5254e393471c90cf29de439c75282df238144666a48d57101e20347d9880b0fca537c9538e4d2986531406f8e39219e53bc3fd8e5b223201d474c92e90152068c1578da126914466a61880d1c9a3524a7792a71cb63ecca6f8d57101e531440587e5223253942848eed1fd23c0c7e282df1c66395c70f84c1218d53966ab880f101a3ecc40587e52986386c83287091b42542ca5794e129c944666a49037101a3934a6194bb030e3a1c88c545f87ce517aa6fcd49101a537c7d9880aa9bf394c95390371aae203c4068e4d298617742e287f901be44d471c91d521ce53347d987e51d4a537c401931905a63e42a6fcd57101e1f94a6692a70e2a4cdc1578d57101e40dc4068e4d29bd3a6695390371aae203c01a802b10063a643f85349a6924192953d2a7280940dea02880d07ce1fd440682df215141c683890369aaf2034a0283db1aae44d2a9bc6072a6d4b0e3fe856d1c8d4a5e40592970fe93a86a3d856d1f7942a64068e4d2152202c7d994049c9b076472687fca15342a4a028ea11e4e3a74a6187f709fa039498991d4a1533a8470f8f271d3a42a4a614ea1a80a037c4068fb30e2e3c1c7ea8f271d3a530c2ed90cf2342439c6ab880f1d4252bc8c487e50ff63f143a18311218e0abc9618eeb23f63ad43bf93069c7307748674ea1a1ce530c7d9880b0bb61f940ec81dd0ff23a843c28e3924a23c1a72bce571da250d4a618fb3101607642ed87171dd61f9416f945d261a4b0c6a487e51e4e3a748e087d721013b467d9880b29861f9472b871728ba1e143fc81dd03b20f9c07290ce9caf1fd472b8ed09b43202c6d08d9f0efa3c3a8e0c7f70ff63524a6193f723824ed42c790649caf35249728fb310161f9416f81d92986037c89a90e71cae4e1476687f90f0a4674a2e94f11e223c1c76b92509caf07647d982df1a924b9406f8e57226a439ca9794df1f22200aa97c80b1b4a368c6ce952e9f23352489a90e70fee07647c8873d201a20127c8c7fb01be3524a668fb310161f94a618e5b1f22201478992730ee13e466a480df26b9537e3fd8d490fee533440587e505be530c38a8cdf28ba20143c094df1f8a4bcc911900d0eea396c8088f912156344c991877d24bd4c8ea6687f71016337c4028d492986177415093231daa1fc40649330a01b35243fb94c31d3a403439d873524cd537e3fd94af29be15fc7f34ed19da2037c7d9880b0fca530c73c913521ce539c3fb4e5b8fee13e472d4f21a0ca1df42d24fcba95e3f141884fb39f661fda855d0ab1f953ece7d983e503b23ec489a8d57101e439c06f82df055a0c5c1888fc5295e3be47aa94a31e0e0e5c79087e50e1253c438a87b919fe1fd47f4940d10063e6c9e981a710964ae27d9c3e503b24702687d2f51a1e375a8a6c2db20a546263f29080a06f40dc8c4914caa270a7ca8954e98ff2173c98153058396402c41590caa6a74d4c3f9512ba2561ff285ec7fb0fee42f49829054a17b1fec3fb8f910e8614ec6ad8eb50976487290bd2171ca6190a7d5c7fd03be0f6c8ef4f8983ae0f9c77d52af8ff217449574e859d023a1453b944114c94ffe62e8da5289a3de49ff5455a72e200a97dc80305520d14966544b815a21340584fbf81da3efa823c263208e0b54a254f579eae2032a7cc80d02de06dc7c382d70596375a6f0d1291bc24832663d00b03223b2e8d291f09a5347fc6948e3aa68f442c9a3501f82de407aa11d52d29861fcc714845f284544d60ec80df219d515e40681cd218933ae3fb84f71cb533966728ceb00d64cca996c4b32659531640587e524d14d263f294bb09f23c449a4533f9d3a1cf4773880d05b62012867d0cf04294a4e23487f12a5a38a489880a90fea15a47de4d879b0e3f1a881d46d101d395e0ec8d5723a5492683f8f069ee71c5c790880a9a5b1fd48ff8d2d1ee543161f590c501da433e97291d2a6b73ccc9ad4f938fe63e347c991ef09a6433a972d2e50fed428e2c190a2a4a33f5492854ada95a492472b51cd8fea445440991cd1a7e12626e4d1c71b92440a795c29b06ce0e5a771d2d7239546be3f8807b055646bc77180b2a913089c1719488a5cb4b94103820119f153f693187f906de0dc4a0f87fb073a203c92e8edf288653f479552e5a99a4b9472992930fea4cfc38b91dd0fd6203410382050402) (ReplayFast.packedGroup 6 0x20343fb81d724264d4c87d880528a6484c0eb935321f620147078d8f2142165c76d8f3721ce43144054edb9db64d4c87d880510de3a7490981d71c1e363ca7390a11016165c2d08e5523ee151c07682ad29d63f2a72ace550bd24fe29a9cedb29ce075c9098cbd0b4616849158fdb1bd23a749a98e550bd24fe29a9d3531d8e168c65e90a11016075c76d922b1b0a484ca738fdb206e3ccc7838ccd1a660ab47df9208a6a742844059213055a44a2666c80b24260f2c15691289db7075c850880b242632f42d185a1101e1fdc76d836506ce33349158f331bd23c1c74e83c91c3653349a94ccd9c3e43eca4e88050fe23dfc1cc839b288633346ed93cf2912375a666c7f12886044c1a88229199a480a76dd0a11016484c15691289b1f363c3fb4d978bd6365c0768e392165363e850880b2426168c65e81d729ce4d6c78381bd2189539e9098cbd0b46539c4078d8f2142202c90994cd1db653ac3fb81d70b4234fc74e8e1b295e3f140768ebe9a7f484c65e85a326b63c9a76dd0a1055a202a6c7c80f0fd23e22a73c7fb03ae33543fb50a18fee203485081d70efa1e9c9098cbd0b461f944078cf926b6539c0eb90e7254d539e40681d727ee168c65e8cd50ff6165c8fb8f3729ce50ba850c7eb0ff9539e405877f21da1e2481b926b1c9a14ec2a0877d0dfa40d4a7380ed0fd620343c4853b0a821df42cd85970b4254e49c390a1216635d46c78edb1a7e3384a938802a9cf20342cd8cbd0b2e539c8fd80ed1b064e1c859548787b6078c86751498322063c41590f70fe13dbe88a90f70fe146eea4e87f09c831524a12c5ef23dd44562cb9257234a3342a9cc80d07ce53ba946c80d07ce53ba74cd0371c9a4aba6e6c7f11dea36c46e64f8b83963e2a85ed0bd1d314cb69968e98a80b50149465293a5263a6297dd2fb1d313e4ea028f929d773aec74c524ba4963a6284ad0951d3150c6a188e98a8fb51f474c4d79a80a35e26f1cde31d31335666a8e989ae735cc74c53fba7f63a62a88d5111d3147068e095391d315076a02941ca2e347048b84dc5a382371474c53659d3247049b251cfa382473a7accf591d3143568e090d4a36346c474c550da3825432737d1c11cdd39ce8e08e729bff47046ff50d3a1a63a62a80d5011d31493e9278e98a13f501484f5339a6723a62a5ed40529794d3e9a78e989a9b50146a64ff99ff23a62a03d4071d314fcea0293f2a38750148e14d839b063a629b8d3711d314e0e9c18e98a61f4c3c74c4ed59daa3a629efd1c127bd4bde97b8e98a59f50149674feb9fd63a62966d2cd1d313606a028d80a1ef43dc74c50e9a1d23a62898d1311d3143b68768e989f1b3e3474c51e788763a62a94c4371d31494e3638e98a40f50149034ef39de63a628f7d40523dd43ee2238e98a93b10fc74c507589b23a62a41c4d31d3132d62318e98a15f12fc74c4fbb89be3a626f3c4d51d3146f626d8e989a53225474c4ef588be3a62935c49b1d313e9e2598e989bf312e474c4ef189763a629e2c4b51d3139362518e98a06f127474c4fdba80a3f6a8e2d405238948aea0291c2a1b31fe42e690d8a6830d04906519b9d32201439e919aa8173a643fb873d088e386a958d2b123954d4e2b691dea2b303b497285fd0c0e1fec40783e122b13ca60b4818ea2573a64895924109b620342b98f290c8640247e9512b9d321fdc26d92410ada190c895880d03ae4d4c80480ed219d4d4e74c935328161fdc895880d03ae136c920856d0c860f6c407902903214d4ea028e990fee52ec3fa924109b604243f8934f100a4d4c2b68643087e471c2f487fb261e3a74895880d07ce48f27e9c1d7254d502e40687f71d32502c1f3912aa8173a64a058fd3268248ac3fd81cd22561fda915c7f71d3250143fa922b1fa6502ca5d903710164904726952d09b644ac28393c504061fc43fc802b1de247fc77c909b1bf23ae47d394e10d661abc9354fa79d3250142b6880b2a5a490426d8fc723f649843bf87890a9a3e9a915ce991fa6502ca5d903710164904726952d09b6200c85a87150d6a1df48fd8ec70fee15b489594e709fa141c27c922b19be3bd410181cd03ee1fc44028fc525e61fec01585fd0c0638ec8ff8d29237a437c3fc880f023e048c08c8cf5062a379c6ed8fbb06a2347c8578cb50096520a7e9ce991fa6502c81b92410fee15b4895850920ea201439e844701da527283ace9909b61fdca73907524ba0d3c8e850759d32490426d940b0a0e1fc427e87f5005652ec7268e3b29ce3f4c7bf8f2724c60d4483a4fd39d3254b426d935b0fed502ea05856d0fed502e74c92411e524d3c402940b1d3a540aa05ce9928161fd49208f2909b6190c7268ed50fe200ac74c87f5269e20143fb81d7261e3dfc71d925d24c61fe480983512a05502e74c90371016490479484db0c861fdca058fd30efa4d3c40281d71efe43ec9298cf91d321c5ca96924109b654a4910877523ce44527e9d4051d32202c38b90e72a5a490426d8fd3284a3f1c7e885a51b0e0abc2d48d811c8204e4966540ba80a3a6481b880b0e2e4904794934f100a1fdc26d864321ce54b480e9415281646ec40187f11ede086c8a48fd31f8e16946c39487055e428c6c087f91c8a46f41318e2f1c3e43a46978eff262a34746ed51499d324904794934f100a40dc405877d2292))) (q (q (ReplayFast.packedGroup 6 0x1fdca4e90b0a93f500c8048fd307c651dc1568d0900f6527c0c48cd32812044c3fb9121269e3d0c4028e971f0a3fec6f0549f80f6500c8048fd307c651dc3fa82ad1a1244847a1949f0fee3eb478387eb29fa415aa01d4770fea15cc3fb8d09280651dc3fa82ad28c64f9ca0c9219237a414c76394bb09fa13fc98b85010a961fc40e8807b031a4ff48d291f71b8e3892829d477055a3424761934f1f5a200c8298804a8330f8c0eb8cf8a7cf518c1f193e703ae33e29f3c3e320ae3424a3b94a70fe9518e684940307c651dc3fa946320ae43dc9f387f0a8c73424a0194770fea43dc3f8946327cf0f8ca3b87f5055a342479c87eb25e64f9c89591511005518ea3b87f521ee1fc403d8ec71a12500c1f182ad28c63f149798ebf0622200c70d82cb05b60b5ca5d8805283240c2a31c3e328c63be415693bb1d8e348485b918d295e203a690cef928ee1fd487b87f1297634840838e1b1bb61db487d8ffb100942de77c94af101e1fe4a3b87f521ee1fc403d8d0928060f8c15687732062201416d90b71d8a3b943fd934b1eea373a818d0f70fe201ec9a790fb09fa4c5c280921b031a42648185477855a34243fb856d28ee484c3f5946320ae203477c8ec70fd2203c1b383692682500c6a08f53221640e49878ecb0fe200ac75b9413216e46f44258805243242cc9a781d70b22495a81cc80d1d3a1cf440282db1dba0f1c7b24ecb8fee527490d87731daa543c6a78ecb03194d06a3b92130fd61fa4407903b101a0ab49a093bb20ae1fdc2b690092072507c80192631d3a1fec75e9515076a40548db921aa8ef1fdc2b68d091baa20341f1947728c6415c69b8d41100a3c7c74e923d2a061feca0f92c2a8ef51dc40683e30fee15b46848dd51a6e0e146a088051e3e0b6c74e8f652a064b0c950900924ba5112a3bc80d07c61fdc156912b0ada34246ea8eb70fe252741cb8ec728ee1fe479592e522b2075c7d490b11eaa33e4a5d850709fe1434a9e936324ae480467f93b3211e0c4a795c80d07c60ab489587f70ada34246ea8eb70fe24b0c78590392006203c74e82cb076a3cac9878ed526c551de15683e3072e1fdca4e856d1a12375489594771aae203c9618f3d20521fec0e890b12976141c0c84d5783ae355a771c7f50e3e3b8aa82c71f2a0936363fa856d1b1a375496b4fd59faa20329a9c74729ad32f665e859b26a61fdc8508d3b101620340eb877d0b46165c2d083e726b63f4c0768e0f1e0e3c9c8738e9d251a401c71b9261276a07748898ed924a138de15787a90eda52f67e29100a00f20349ad90072441493ea4e87f100f6042492750d3997a166c9a987f721a64284873880d1fa64282869d353197a166c3fb90a1101a0f9c65e859b26a61fdc85085a31a76202c40681d721a61feca5e879d0f3638dc3fc8ec71b2a05948959275270938de40687851c6e335440754bda1a61fec6ca9353225632f42cd87f7214234ec405880d03ae1df42d185a1297a3bbc66a880f20aa548c15786b50f524d6c7838f270746477c74e8803299a4c44a8c93ad2599548ea5e93530b4632f43fb90d30ff6166c8508d3b101620340eb8eef19aa41546ca877d0b2e16848fd935b1e0e3c9c1d18e9d204e1d749109523211643ec40287170e2a1d5c3fa880325a600d4987951a9ddf32f42cd93530fee42841f3880ca97b32f42cd93530fee428440681d70b460f9c707ce0f1019434e65e859b26a61fdc8508d3b101620340eb877f0efa168c2cb90d3297a3bbc707ce0f1a66201487d922a9ddf20341f390a0a97b203485083e7214220340eb880b297a47ec77786fd27693bbe8508cd51dde41546da8eed1b2e17eaa5ec80d0d5e52f48768f271e0e3f6c79b85fb1d3a0e742a38eed1d4a203a869d0a1101a075c40590d31c320f9c66a880f0f021e0c77690ed0bf53866850880d03ae0f9c70c50d3901642848698f37276a1e248764e19a6b64fda6caccbd0b364d4c3fb90a11a76202c40681d70efe1df42d185970b4236543ce90d31016428470c87fb03be441c83187d5101d386640590a11c32481c7ed8f370bf63ccc2a381bd1fda3c1270cce4d206e43b470c8783101d365665e859b26a61fdc8508d3b101620340eb877f0efa168c2cb8d950ff640fc0f1880f21a63cdc9da905521da36d49ec50d3901a3f54869922b21f60f9c7bf8804a1a720341f38d32a07f1fec3fc90b3207e11d48698d9127e5365665e859b26a61fdc8508d3b10161dfc2d1859703be077440787f921664594238903f08ea36546a6952923ce46428ecc7f9267242ca69dcd3b23b23a7c65e859b26a61fdc85085970b420ab4a7593ef1fa620329f7d49d0fe201ec15680ed21ce355401594c10ad21fd26aacec7015202cc0d3884b216534ee74f8cbd0b364d4c3fb85a30b42203491590a103ae37a474e8e1b299a15b477d51d99d3e32f42cd93530fee42842d185a123b248ac40681d71bd23a7470d94cd0ada3bea8ecc7f721f6201474f8cbd0b364d4c85095030b46476469d9083101a4d6c6a54d3b901a075ca66856d1df547763fd91cb23ba34ec6aa93ef23ed345640282cf1a293a7e65e859b26a61fdc1f590a18ffa15b474b4d6d8fea03b496b4d559aaa35b440953538fee4d4c3fe90a11016484c2cd8cbd0b4615b490c8e9f101e35cca109056a07320342fe9038a6a7) (ReplayFast.packedGroup 6 0x51dc3f5880aa273203489587f70ada44e43fa90f70fe201eca3b8f410ff64bfca5d818d262e40046ea880b24c63cfc0eb87f91e7a05a4407945b1a8e3f1479c52ff8fee15b43fa90f70fe240048958dd528ee533c401880b1c364bfc9b090fb27f62014406926305b63cfc3fc8315209a34441778f7f101e075c79e4f418fee15b489c87f521ee1fc403d880d24c6074486587f8a92744ac6ea9492a2731fdc2b691390ff2498c40651398fee15b4987912b28ee202c800913921ee1fc4015807b1e823adc74b949720124c248108ec723e606343fd9029101a3cfc86f4e979e821fdc2b6913921ee1fc4895880d03ae4cec7e94f418fee15b48008dd4a2731fdc2b6930f200244e47a094b7014a3a5c10181889e8344e43fb856d261e44aca3b880b200220349318f41250252743f8802b00f6398c0c68e3b20524b949615281855e0aac401947720024a043fb856d261e486c70d8fb70ff63cf42a081d71c013d061558803101e0f647478f0d1e824af4a638804a2731fdc2b6913924c6203289cc7f70ada51dc4059139100a4a5401a94c710054a563fb856d22722014521930f2256400494a8dd5209a43f4599900122561fdc2b68dd515ae51dc63c880b157a531c4068c891ea64b2c40750fd8fee15b498792e521fa47fa89cc7f70ada4c3c80091392206391c97291ff1baa43f603d87f128ee202c3fb856d101a075ca43880f1d4a43f2723c7f70ada44ac03d87f12a7a02049879477101640047238e97296e413495e82c928da0c644078e211d4a203484c924aa2071fdc2b6807b0fe252746ac951128ee202c01a80a310064af4881880ca2731fdc2b6930f2256400494a91391baa02ba89cc7f70ada00ac3f8949d1ab2544401a880328ee202c04f92bd101a440e16d917b22054a5689580a9015a52dc94a8e972272080c0c95001901a400440783d920894006800880d20d21fd46dc924728f64564a0150458fee15b4a3d9241248e36e483490190ff21fd4987880d200241143f8949d1ab254446448e5316662af49198a4328ee31e47db8a75132e1fdc84e8e7f101e30847a58dc51ef231748ba5045901e1fd4015807b1d6e3fc40c680ad296e06640cf81a1242e3cb482290771a3e52ac83d5077a0ee01ec9218eab24ba4bf40c4909b0766200c8da94c7293d400680092469c5b08a47165001855e2034a3d947718f21fdc2b690690fea4c3c9208e53166636e480c8a7505420aac426880320021fc4a4e953d26ee3eec70d92ab242e500c2f4880f238a3f6c74783d91e660ffc1fe91a91a8d40066108c89101a1fd43fc92331486265c55e802b00f6398c8109001031a3cb497a81651b8a411496e83d91e813eee7dd8de724820aac401884d055e203483487f5203251ec3fb856d293a5444a9e8d591c364ddc29f85392556414489391e91f8a201491a880f1d1e0f64a2352358556200c2b68db922f54dde3fb856d20d21fd4a3d930f20321fe47db87faa8071fdc2b6930f242e39d48148190a2b33224406947b28ee31e43fb856d20d2290c80c8ad70ff22af43f38e53166644aca5b8eb70fe25274a888d5922f64b2e75b87f12a221fdca4e8ce5184248cc9be899714ea200c01a906b209a02047a992f51d4a546496e908525962bf49b2531da96e359a9a7cfd51ec943f63fb949d2a2243f483b54d185b64d72931d26329a21fdca3b9019269e0f9c98e8fd322b2500c9bb9235101e077c3fd85771d2a4254974c50929953a563fb8f071efe474475e88051d3a3a52931d159269e181c2fe926325d14dde8ac90191baa51dc9a7940329a20f9c7e987f726ee48d440781df0ff64c7478e8e9d29f63b9ca818ebd100a4ab43a0930a9e3b1fdc78e92891c3641944028ebd234e4f347bf4f1d8fee52ec98b81890fea01ec78e8e010fe2423ca9e531d90161bf498e52358fee51dc972901922563754405934f280648d43c288031fa2533c37e87f1293a392416d88050e7a386c87b94bb1dc21fd2724c7f7293a0f9c793945f1d3a39248205377a84e3d5440782af26ed48c692b8191033a47c29a7d0191baa51dc4058cbd28064d3ca6892311e16523c3fd880f07b2509c7f08dad19d24d1a9a7d0191baa51dc405940307ce3f4c3fb8cf9269e201416d92bd26ba3dfc18a8e3710060f3c38a8e35101d4d3e3fb8cf925ca44ac6ea947710164d3c87d94c7297636c498b8fe310061fd47708cc9272d456680c921722b23a5aa47c5fd0c0e203c931947710164064a018dd507b23c1c40783d90ff644ac181830905960b5ca4792c529e2420c6a452e9901e0f64a5b9009225651dc405901928064ba489a8f532a6e0c0c16b948f21824b14a788fd0aa6f44ac89a8f5307b251dc40594d3221602a4a78908307854ba640783d9296e51dc80c94031e823c741ec8f41225644d4974946d05ae54daa01c1d103ae1fdc3fd87fd0bfa15b4a68c7fd2032391a6c5cce51b15468e76f91a2aa6f40248ca87f924c654dca68549f844e2012a3bc80d28ee1fd42b987f7293e500c8048fd307c651dc3fa82ad1a1213fc98b87f103a201ec3fd8603283e17f482b90df0ff23e143f594b7237a454499988032822337c402549fa80640247e983e328ee0ab4684949f03a21fdc3fd856d0c06507c2fe839720ae437c3fc8ef923963b947c294b7237a4132a4fd49f0fe2)) (q (ReplayFast.packedGroup 6 0x444c4078dd11c463fa48208e0b1f2a47b48388d0a9c4722f43ae92729fbb44e43fe5155945628a48aa8fdc9e130ab40574d7d9df21c14383880310160aa46be545f9faa439ca00546da5262032658d29310193756a5b8f7aa5271c5c40591390ffa0f9477c82ad24194d166eb94432689434e2bb90d328793e2e7c587fca0d30b6c78050e9982a0bc46095263a886062296dd2db0ff151ee1f08fb2a04300ac8105139a2721fe43fb880d0ada51ec3f59262a8f751dc4055139a2721fdc406947b28ee202c87487f520d215b4949873d100a0b6c6ea935d19621fec13182ab28da203ca2f8f091c46529c38b92df22561cec39a92d125c640a40e88e3129c63cd2a3dc7eb28ee202a895d12b0fd651dc40550e9a1d251ec949803505561fdc89c873d100a203416d8e9d0ada51dc9688f41101644ac6ea8dc920d6413496f8dc1030a34446c550e9a5260aac9be87f722721cf4402880d05b63a74874826318421cec39a92f1191215b453a8abd28ee4b447a092d31ce2202c63c912b24c6265c56b8e691ce6384c51992b7159a3d348b690f125ea3c0440792dd263a0f9c59991631a7a0c64a5b9217282e346473a90092052290c3fd8afd14964f04a248f6126ca29ac53290911c0a4e4c7408e8320562de45648ac51c7e471c8b391851ebe52ec8c0951d2936064c6cc9195266a3fda69ecabd14ea1fdc89c873b0e6a4bc49be8f412256265c7348e731c264adc5668e71101a15b49318ad71e9a45b494982ab0e7a201496890f1263a0f9c5999163191251dc63c82db04c63c0496e880f1466202c969803518422ebc1838d3d209a339c6888e112a1a29345358e811592461c8b48e05223a525c52190d51d062b148c2916b22fe54746cc8b7b22ce343a88ec80d0c0644746c5531da2721fdc406873d100a0b6c94982631e02203c7a0912b25a63a742b68f6506364c7473592171c3a4b52780c3d91e01465697a880504c6308404d9195209640ca878c06b011a43c2949c7f722721cf4402880d05b62ebc39d873525e2322474e856d14ea200c5c092930fea290c73b92b71c1a3cf4729947b203249045998abd15ae265ca3b8acd26fa39a463c8f4d1ce645b45199163149629ac7408ac9230e45a47028e611e0a1fec57d948b270651047af8e031b32377ca988cab2a1a454c5d3915b22fa436c7ae91791bfa2e8c923806b011a51d4a2594bb021204d43f890c3293a4b7492d9157289a460a923d1391d3a1fdc39e8805101a0b6c94987f51e7a51ec80c92411e0a1fec923947718f24df44018715132e2af47298b331b72290c5c08c21175e1cec39a92f1191215b453a8dc525ba0f647a390731e1a3d248128dd72446335c1bb8fc5242e34647f892270ede1fc43a592709e931fdc0408f49248608941138ddb0fe237dc938d49d1cbe496a6e2ce691ce628cc5258ad7291636643fd944115f637146098c151e964bd44078def01020a847a49271044e4702782c80d02ca07448658fb71e0a0204085810307460e946ed9013268e4654a3f4ff19e7a4904a3d8db925261fd43fb91390e7a20144068e9d0ada00ac7f8807b29da02b473a8091101e3d1c92c8dd69e7b4a4c3fa88030fee44e439e8805101a1cec39a8e9d0ada51dc7a0880b2256498c6ea87151e7a451c6c38fc91d6e1fc4a4e93af2262141c6e485a51b023fcc8e392c31bce35446b28d690bce52b49348ddca75f1fdc3f8949d0ada51dc89c880d0e761cd49d7880f24d2397c92d53af8fee1fc4a4e8fc9275e202c38a8dd507b24bcc3b792831b7613ec92d4f3d8fee1fd47a0912b132e15b46ea9139101a498ca3b8c7914861cf440282db18421cec39a92f11912317474e8a75197a372455e8b3325863cf4407909d07b23d2c7a390731d1e39fc91e8f0d1b8a3b748ba8edf18a93cf63fb8f4122723a7439e88051b924b0c8048cbd101a15b493182db1e7a40a43fd81d121963edc782808102165122949c8030e3641a43fb91390e7a2014406873b0e6a3a742b6937d28ee202c3f5912b1baa4a4c6e492c31bf63b0ca5d84ff1f6e1fc43fd807b1d6e3cfc8168ce49bf751dc40587eb0fee41a489c8e9d0e7a20142b687350e76200c8958dd51b924b0c8048b3314ea4bc44cb8e691ce6384c95b9293157a2b34706880d24c62b5c7a6916d146631e45c08c21175e322414b82a126123fe47638ddf2a1a29345358e811592461c8b48dfb1c0a39849e38f0d25ea4be47a391a325ba3cfc9364dc9901a0f9ca814ec3a8ee202c3f5912b0e3641a43fb91390e7a201440682db0e7615b496b8ec30a6e3adc3f8949d238e37246a790eb1b863fbca4091fb25e61a24331946d07ce46fc407947d21914a4e405871b197a13f49d78fc925ae4a4c29b85a51abe4dfa92dd1c71bba3cbc6b187fb1fe605940e88e29031d51263fc83a3074a512276fcf651dbe0f3492d4edf83a21fe40b290091dbe3d947b592c9232a4a7276fc2cb1dbd4cce15782ab24f6200a672c80d19ca4ccca2d8edf9dbe3d92816c7f70ada1fd48349477101640b43f8807b1baa203493187f922723a7416b82a125323d946c68ee3045a49749d08ea91d6544e689c94770fee15b476a87f11d421fd47a0912b197a40046ea8cbb1d6d3a86a3b880b227232f43fb856d1daa1fc48008f4100f63a84a495139a8ee202c3f591389e83) (ReplayFast.packedGroup 6 0x1f347ca8e4d0b2a3cda7cad41d03c6203c3e690e7101a39346bd8d7f1de6075c9768f9523de38a40c74f95a1f61fdaa0ec80d1fa644e43fe4d779c9a35da7ecc1a71fb13e0e89c87fd07ce3e0a871d1d3204e52dc91590e328461fd2871d0e3245546665258a4d148248cca864d77a1f635ec6bf8ef31aee4664a0e4cb187ca202a8cccd2923dd44362a0910ca37b52dc8de91d4a21b439c2fd92250f9644327d5c7fd039a3eaa9c4ccbd1579504687381f503be445479b552d83ae508a989d313226a0fac3fb91392a5a3beca6694110fe233e476a5411a26a5044989913901da4e243fc83eb1df653341568eb7233232c4401552da8224c4c89a83eb0fee44e465e952d296e520c83a905f23aa4e248678f7b299a1fe43fd8f950b8650f42bb90d319f23ac428492e7055e0aa47818db31dda11cca194f039e063e9c91252e78fea44e4a5b8f7b0ff64b9c1cb8ef9068a1dcc40192f310194b9e3fb8ec707a24b9c76e8313100a3f1487d927d19c23c0aa96d52d0fee53649ad880ca9b344d4a6c9313218a44d4a08931307d60f2478354d98fee44d498983eb19f20ab407694bd20ae0e5ca7792491e3d3e3623993391f1a3f6aa08d135055a5042a1ec57909f250f2a08d3130fee44d41f5880f101a33e4a0894d901da4314a7790e71daa35b43f8880325f63adc03d802b068a386c2e183970b2235526b6d2f3295e3be438a908899631fd42e087f709fa4de46588d6d2395504640787f70fea15a4a6c85c109fa4de4989913507d633e47b98ed51c3652bc8e587f11c3e43ec6b688051006086ca0880331f8a03b48d754d9a8261fe2a85cef9295d3f0e7ea8f069f2b17647ca5413a26a0fac98991391df653340769385218a0ab440694130fea3e542ed85d91f06415c0d38fc3015e1fc48858ed505963a747935413a2723beca6682ad0fee33e476a930f0fe201ec01581950332504a86ecd4121b94c4e0eb880ca26b44d40eb880ca26b202c89a80ed0b8a1fe42ed87f50b321fdc89c880d07ce3e2494393a7299a203c3fd87e519f23d64a058ea51daa488498988051dda1fc4384950b00f600aca6c513590161fdc89c880d07ce075c89a903b01da3e24a6687e519f2203c76a94271f721fc43fa8eb7021201ec01582a12786065281dd52d226a20340eb83e710161fdc89c8cbd0fca203c81d93f11cb60abc35993e31baa33529f1d52d101a1fec86990ed27c63ccc75e91eea7c73c1c9248fd5296e4f8a72dd13510161f94407880d207654b40eb83e70fee44e465e8e931cb61e2c88d94cd2a723e2ca5b87fb26b6434c2bb92e91e0d3ee640683e71f2a3ee47624e5b901e20340eb83e70fee40ec3c5911b1cb6077c3fd8e9521a615dc7ea90a49cb73f4c40650a58a124ed288dd0e71fa544d640691351fa54f8e9f18fdaa26b32f489a911b214a42d440187f7299a20340eb83e719f23b543f88031261e202c8738e5b03be444c0ee880f1fa23bdc8ce87f928d63c44359951e9cb7439c40681d70fee0f9c8528cf9299a44d44058cbd0ff6396c75d87f921a615dc98f85091d723a54a6590609d771fec85281f9197a44d488d90b510061fdca66880d03ae0f9c67c8ed50fe2202c75d930f03c6203ca628e951a220b6c75e8805210a40447564d1183ae0c5467a83111a22510c15781951b42517a852c80d22723e2288dc80d197a1fd47ca880b22363f4a89ac80d03ae0f9c4059139197a03b47e98f89299a44d43fa8f9522371c5c8898fd0a26b1fdc65e8cf9226a3b5488d52bd94d23a02a60cec70f3e44a27cac80d0fee13f43fd856926f20f9c0eb8cf9244233ac76a85410fe24db47ca912901da3f4c03d94c1282602a40d390d30ff13e563fd87f70ad20f9c0eb8cf919d613f4910854126da3b543f88fb9281620149bc8f951f8a4af4a57880f214a03b47de94d31fad4296869903a9f2b44049bcc7f709fa4de440683e70ad23e54a05950310093e56156880b1f2a1f9440787f70ad213f440682af214a4de48f18e9d1c3643ec402834f06a2437c6fb8ddb1e421fe40f18cbd23ae4a5c76392da9e43437c15691e3055e32f493c50df8fee13f42b48e9d1c3643ec40282ad10163e543f2880f26f2437c7908f810ff53c863fb84fd0ad2386c156880b1f2a1f94407880d1f724de41f3913923c615dc79081d71bf23c1c07692d92779437e40687f709fa15a474e8e1b21f62014156880b1f2a1f94407937907ce42948f182af0ff2078c7c087fb20ca1df48eb8ec721be0ab415791e3214a475c763829705424da27cad0a5055a478c1578cbd1f8d3ee63fb82db1d7a201439e8fb8a6f344e43fe50a5855a202c38f82ab1005478e2ed8fde99e303b47e28cf0a79353342b68ec89cc320340eb8f26a43b229490e5167a2ce39849e48b78a3eb173c3fc8d5d83c63eca6b0cd9d27fd397e8dd8fdaa74f1ff40e59384a1c738a48718e1aa8a351449d3541da1f6507272ec7f721f639726d3cda70fee43ec39e94cd21ce07e40ee81df22261fe4407934d01563adc05487f11c52397c8688d611aba358c8fa91e3012a194423d8479214a442a9a6c7f90ba24d327eecfdd0fee1cf497294cd0ee23f147e98efd01da0c4c9cb90e703ba444c407920b0ff251a42e893789ba3201487d873d0e2a1bf445e8fdd0e123be497294cd1bba3f4c77e80ed21ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4624a4e81d705b64b4ca0a905b03123d8c660816d1bae376c6798d2b1d21416ea5d905b2289462689c8f570ff95456a3987f5101a51dc89c87fd03ae53b2a90c803068a54841cb5473aa5a20341f191390ffa075c67c85690e2e0ab49ad9473297a52baa39c80d07c644e43fe81d728e61fe46ae880ea8e7203489c87fd03ae4c5c40683e322721ff40eb8cf92a5a4d6c15694732a2a03b492455158e2e15a48408d71222151ce40683e328ee44e43fe81d719f254b4a39935b0ad243dc3f88f95234a54548c492210a72386c8f3940b100a0ab438b8f8d1fd64764a6094bd22213fae89c87fd21ce3f4a8ecc80f23ce469489c87fd07c647642de81691fd64cbc7d051898ad2488429c8e1b23ce4624308874d0f0a3f0c7c68f371fd616f2a8ad477101a51cc2b483e322721ff40eb8cf921ee1fc47ca952d26b607047c354738e2e15a4a96880d07c651dc89c87fd03ae33e43fd947303123edc7b1925719821fe4a8a94570fca445ca57874d0e9e1e146b790e7036e42cc8b291d908e23e1c7438f33100a481c3429395243d35be40691391fa61ff2a2bd1391dfa203aa8ac569101a0f8c89c87fd03ae33e48c4880f1d8a077ca8a54738ff615a440683e322721ff40eb8cf928e6462440781df28ad51ce38b8569297620341f191390ffa075c67c9473261e472aa39d4772a5a20341f191390ffa075c67c841b0fe23e549828fd30ad21c5c20d87f128e61fe46b791a502121094a5d90e703be06dc889880f21661d3424084712672473490f8d431f0e3ccc903552d901a44e43fe952d0fea075c2b495010bca52ec38b848d23953e5689c87fd03ae33440c85477a62651dc3fe52b18fea15a495852e5855a4b9293cc1cd22721ff2a13c2ad25c94ffe4018b8127fd4b9689c87fd25ca1fd41ec81d726262134a9c8cf9284e3d640c8818919823c327e3c80b0fca4c02972d13925ca3bf43fd52e5a2721ff40eb83d925ca35743fc52e590160abc89c87fd03ae0f648fa871725ca3f1c93c91390ffa075c8058d6b1f2949e64058569055e4b9489c87fd03ae0f648fa92791cba201416d91e520ca3bb474e900f1fce3c8c7ea858523ee439c7e951e590164b9489c87fd03ae0f648fa880b0ad20abc93c8e5d100a1c5c39d91e528a2386c70f950f0fe237d489c87fd03ae2134805912300f6447c8d652e5a6f244e43fe81d707b2202c8fa85690e2e33e4a1392e5109a3df48f090cf25b21fec8a48f6f260653d4a1790f71d7a36c43bd87f127ee504481b8e4d255e01ec1509123278550be1ec8cf929ea3af4a1752e587b244e43fe81d71ab94fa61ec82cb27d135ae6b5880d25ca03b43f2880f1efa1fec90982ab10060ab415794cd0ff2075c9898ff924f63d44a7687f09ff34b9459a8a75101a03b43f2880f1efa1feca208e151c1a2bec56a8f4f22c60a8414b8ff9246e39cc3fc939114d23a045678f4d1ec238148b39313157a2b248c38f5f2a3a075c1568c79213a322473f8f4b1842484c1558803170253348fa85d11486265c9ef8a4b291636646558d611ea253b43f84d6b901a4b9407687e5101e075c943504ba99a1c2439d876ca2f73f9c8bd5231839a444c8675511aa2201ec3f85511901a1fc4084931303ae0622a87d49d0e76543a797d49d1e5d4cfe3fc85d1293a4cfc987953d2a2235640c89257031215047768cc10f1648c48598ce10a4211c47e2904b1006378c6b54e87a2721ff40eb83e51efd447e9898abd2976202ca05880505b603b40eb83e722724a9c53a8c79166a30849ae88030e2a447c407909d03c6077c7a58ad51d0e1fc40849473020e1fd452091cb2a763b8c7b492eb20f210a44cb82af1d2616bc644897f1cfe37fca924e879016502c40282db1ea23a1c98f933320fe403a66ec1f503f6533466e931300f63d8c3f88cf92976527470d4cdda1ce07e40fa81fb19ba53340dc819d0b0e531403d82ad0fe233e47a890f72a7a3ceca888da31bee1e2c3fa91f119c23f146a08313199e0e5aa62c19d1982439c0fc81f503f6533403d80810fe233e47a8953d1e7654446d1878b298a4ccc8f8880f1eaa40f46704f51a93a3d4440282db26ba200c89f8f2f9e5e13ec84f50af83ea53b27cad3170fe9427e7768fe7243550c66bb9431213d402e89c8f890ff9432e3f29116a49f43ec9278804a13f43ec84f543da87a44e43fe543da6262034a1e91390ffa075c1f290cb0ff6393480587cd2a6a4bb48738f94aa6b1fdca0e8f332a6a42ba7cad1390ffa50f41f281d71f29402e40791390ffa075c0f1947aa19750f489c87fd07ca075c3fb93051c72432c3f894b71c5252748058d932455402e3fb91390ffa075ca1e83e52016432c71c94b71cbd50f689c87fd287a1fec0ee81cb254e2032a0ac34f07463d9282dcd2b20b54a4e3fa84ff25265052a1ed43d101950760c781911c5220ac8dd91eea87b50f440787cd0fee393440591390ffa50744028df303ae0f9c16d93291df63ecc07693851e1a5334873935d242252f4401853b0a824a7c67c94aea15f1fdc0c781912976397ca5b90af1d1150f640691390ffa075c1ed8d5c9f2b44e47d987fc9cbf38a44158e5e9e1339348f74fd990163f64784541da83a3e540ee91390ff93e567ca91390ff93e563fd8e4d1af635fc7798f9523de43ec3fb4f95a83a439c3fd81e3101e) (ReplayFast.packedGroup 6 0x4b12713d4cd201620326ecd33d218a54c47a58c210ff651049c18afb213e03b44cb8a331496522c6cc8b771bb245e47ae90db22b654346ef8e2719c64992663d33d0fea202c15680ed1d6d398699e880b07d61fdc74e873d101a201416d8e60a1bb4cf440582ad01da0f943fa900b2112533486e509fa67a4c4c55e53979cde4662862d13916694cf689c87fca38f075c8d292572a6a52ec8e3537b9f8a3ccc87d82530e824dea8e3c5ed243b1fdc90e91c6a49f493c4015249a6e61fc2a0ed1a50bda5072a39d4730fed51de402876f05b652f2a39c80d22721ff4a398f89299a03b415681d707c633e4a3b8e1b1d7a527492494bd0fe21db403d933ca8ef20341f1947722721ff40eb8cf928e63e24a6680ed055a52ec98b81890fea01ec3f890c50ff63bf440787e51ada4b044019041272d4316a3b9473101a44e43fe81d72976062403d87f109f61434a4e80ed262e1fd404082ad271a0f8c67c8f89299a431484f86fd29d2203c9c387f920d21ed43d38cdca0d303b4834910510063f149cb54e98fca5462a39d477101a44e43fe81d707c651cc8de905f299a53a44078cf90fca3a9466387fb21fe52ec92b8f63276a3bb499692249ec72034a3b91390ffa0f8ca3981d7237a5334a74880f19f21f947528cc721fe52ec7b181891982432c3fa850d20961fc47e2922905b60b2c4028ea726e6337ca9052299f8a52dc914904f1efe201287fc7fb22721ff40eb905f20ca386c87f8fa71f864faca9a4cc7a9d2203c3f2880d07c644e43fe81d719f251cc8de94cd296e474c82f93a724621fe42e88cc725f652bc3ba8fc52906200c35a8cdf25e61f2440293f905b6519c9fb877b2a26441aa41d4e9101e20341f1947722721ff40eb8cf90fca51cc8de94cd25f61dd43a694af1f8a331ca5b93a70ff21744918905f20ea520c69482a9229a382c75f88051a8a4acc8fe91a51f2a1fc49fc929321920d1467e4d458e9e1d343fc85d10fca533483a948308fa11cc3e4881327f24d346a28daf23d94bee663880d07c651cc89c87fd03ae46f4a668cf90e2e1c543fa92fb1c35331e40683e328e652dca3b9139274e1fe42e887fd2462075c67c94e9101e46f4a66905f2976495c66392b308fa36fc728871529193946a3b880d22721ff40eb83e328e646f4a6694e9101e33e4a5b9231274e1fe42e8905f2976331c92b92b308fa36fc7b18e510fca474c6b68803229a201471193e5208241b4a7c4dbf8fca1dd43e487431b7d53a6a74880d07c644e43fe81d719f251cca5b8f7b0ff6509c8de94cd27f2386c2a08ebd24923f02a74c80d07c651dc89c87fd03ae33e4a3994b71ef61fec8de94cd23a6417ca5d925729d23f046cf8da3221a4cb49da54e9901a51dc89c87fd2976075c0c483e328e652dc7bd87fb270e1fe42e891bd23a61e9c66e4fc1901a51dc89c83e30ffa51cca5b8f7b0ff6075c9c387f9284e46f4a66905f19f23f043fa90b92292200c8d2914d29d239744024fc1a2721ff47bd87fb1ea6075c9c391d3267e1fc49b983671f823c7c1cb5473901a44e43fe81d707c651cc2f285d10f6a1ee43fa87f92a5a509c1b481e3072e409ca2283451a6e0e6440188052522467aa96c80d28ee44e43fe94730bca1fd42e887f90f5e54b41f181d719f252cc0c88f952976042c08187f1293a3e1c9929145274637dc1b781dd072e1fec15490e1227e200a7c3c80d22721ff40eb83e326b63e1aa59d4730ba21fe42f287f50f721ed4a96880d07c644e43fe816502ce1fec15694b31be20dc4a188397100a4dbc1a79502a9672034a3b935b02ce203c89c87fd07c6075c67c94b31bea3e1e7c38d311e4d37d69b7839703360dbc8138ddb1bea5462a59d1390ffa075ca4e90fb0fe22014084937329664dbc1cb8e2d296151ce15694730fea54b48c492fb2a2a3ccc8e15515a8e61fd48c49515101e20341f191390ffa200c1a2839706ce0d949b1914507323e1a9b1d477101a44e43fe81d71d164d8a8c4d52d101a0f8c89c87fd03ae03b48c450698e2a1db466f8fc520d220128c4c71519f254e4979935b24921db2a8ac80d07c644e43fe81d719f2545407695391ad95456a8a87f1293a1f94a3987f52a5a203489c87fd03ae0f8c4018345072e46243fd91c326b634cc6a58263100a50c47c38fcf01da0c5a7e7c7fd060a1b347e791d29a97203489c87fd07c654b49ad8d4aa31320341f194730fea200c1a283972312340c1b69273006a483a939c80d28ee44e43fe83e328e61fd41a283971d8e54543f8952d03ae33e413192732336409c7c381b7074645140c85189901a51dc89c87fd07c651cc3fa8803068a0e5c76395150fe254b40eb8cf92312098c8cd8f871d8a34ac93994cd201549ce13188051f8a1fc4a4e87e51d4a41043a192732582434495a8d6320363c6a695c3a31f8a1fd41a287e522721ff411f8d2b228a34b47b18fb725923cb4a66815b209605b47278caf1fd20e0c28f8d88a33720147e2949d0fca1ff4799830d233654e48e993a70ca6439c9455189aa5a54543f8949d23123ccc8e15189a3122034a3b91390ffa0f8ca3987f510060d141cb951503ae3e1c79383a325a606440c78d25228a4c8469583591d2248ec6798e4aa5a720341f191390ffa53e47e95189901a0f8ca3b952d22721ff4a3987f52a2a1fc44018345072e)) (q (ReplayFast.packedGroup 6 0x34a2797cf2f0fed458ea1e87f69ed73dac406550faa1e1fda8b6d0c522da458a7add0c51eb6458a91bd2371ce53a8e8628ea2aa7f4314a9f528f997a062293fc1d7267936ce29f8539100636cc93f92f3251d4c9ea399326a26b044c0c44d29820e059c0ca4fa3900a0b6c7d154e198f251cc63d4e61a67a20340eb933d1cc2538469487fb101a51cc7e99539226a521c40787e526023bac91990fb0e7a42147ff8493286148ce862933d1cc2538469487fb2a72203489a9487101e1f94a399301287a1fc43fa8fd31dd617740848a43270648dc73992331466292c9ed8ad714ea427ca458d9915f651046618a691d0229947418acb230e3d7ca8e8e151c1a2b3c7ad91631e9a3d84702916718f2201416d90cf0e761c248d391f90eea1f5460a8c8925ba308467a93ed24c5433e99e8e6129c234a43fd880d226a521c40787e528e64c0440282db2a7250f43f887f50212433c8738e2d10061c548bd94dd201e3f54a00807b0329537698087fb20ca53746ad4e2d900a0b6c3fa8109006238b46f68d1b02323f9c9d68f2c9dd74cf473094e11a523f4c4069135290e203c3fd87f52a721f94a399301287a1fc48678eeb216a200ca09810900623c440cb8190a26b44e499e8fd329c21fe47308d290ff651cc89a95390ba23a4c3c5943d0fe2475486790af0fe934a699e880d1fa649e46948e39101e4f6c3fc54e1a67a398440694731fa60abc359889d29c2201487d873d21da1fec93c95391a52203c3f292311c72433c7e887f921ce1c24945934d1f8a4f8474d93e49a5344e47be50eda67a3f4c730880d29c2201439e90fb0d5e1acc157943121da34a48f781d71e66382ca9c90cf062e356469c880f079e3c1a69cc7e51a723fa29edd4730ba24f6a716c8050fea04247168263006252646ed834f1a6a3d92874d0e927d938b699e81d71c5a3474a294e6181da4cf2a4cd4990fe93f4e89c933d218a3f4c730880d03ae348c1ed8a750fee38a4a398c790fea265c62e8a43184203b484f8f4b284e3bf46ae95391d6e39c43fd8afb0ff22b543f8938328823b249b88f4f293a543c6d294c91f8e39cc8b18f791cee28cc8b8909d256e292c7af8c891c0a522ca8e8e7f22ce36648ba8cab1bb24ffc6bf8d7b1e12359c77988049fa744e499e8e61101a075c69183db0fee38a4a3987f5055e03b477e91351fa654e475b8f530ff61fc4a4e8f8910061ac435590ed23de3ccc18b94d3079e442c807930f03113e2689c933d1cc220341578d2307b61fdc0768efd0ff63b240eb8d5d0ff254e43fa8fd31f12359c8358805010201ac66e873d0f6641a2691cd230fed503e38487570ebe503a691d33d1a460abc730880d01da4f243fd8cdf0dfa3b2266fd33d27921fec3fa8e61101a0f9c0768d23055e203c3f28cdf100600d483580ab19e23fbc3a38ec899bf4cf49e487fb1cc220341f380ed1a460abc40787e525e63fbc3a38ec9a67a1fd40eb8eb72a7250f43f853c9a67a398440683e701da348c157880f0fca49e49e492a71d92200c38a8cdf0d624bcc3b688051d3a0b6c76e8f6b269e51a48834ec9a2724cf43fa8e61101a49e495390e707ce03b49c28ec92792348c157880f0fca00d483580ab19e2412c7f48da525723fbc6d38d6710094ae699e87b725723d5c04a910a9a4744e499e8e61101e1f9440694730fea4c043fb80ed07ce348c3fd927924623b2495391f90e1253c438a88031ace41ac15588051ba202046d38fdc9a474cf48628e61101a0f9c84f80ed1842203c3f287f714ea348c733947318f21fd44cb8c5d14864e0ca2092371ce6330c5348e8115923bb487d949d1d7a20145d787f126ba200c38a931b23f21fe456b923124664df481092b7230e2bec5198ddf21d24be47028f5f149654348e7951d2916456c8ba95311b32436c8a78ba516ee3d748664eeda67a431484f8e61101e1f943fb8a75288238545668e7114864e0c91b8e73198629a47408ac922de45b48b1880d07ce03b461094732602348c7338c790fea265c62e8eed263647e43fc8ad7246248cc9be92b7230e2bec5198ddf1c0a3d7c525950d2a3a2994a45915b2a62366486d8cab16ee3d745d391791bfa2e8c746915f10062e046938805175e4874a1e87f1204243a497c90d71c11487640694cd2015349e3f2880d19be5334805515fa67a43143fa8e61101e1f94a39931b0ff248cc40683e701da47e491887f728824e0c84f8c2114ea31e44cb8a43006a359c83582ab100a02ac39e8cf122be30548e78d269ddb4cf407687f50e121c547768803243a359ca5d8805211a1cf4a6691b0a87b543c7974e29a67a44e4730880d03ae38a43fa80ed1f121fdca1e8d6b1d6e02a43f8813b280d50f689c933d287a1fe473087f51c5203b483588030e2a20348b48f89299a1fdc1f381d728e6337c40282db26360abc3559511015202bc76e910125ee04ec68090831be64e347b58dd6a87b4cf473087f51c5203b483588030e2a45a44068fd307ce075ca39943d267635743f8880f25de4bda8b4d33d1cc251cc89a52b7a56e2b347a68f6122d22bf48c39441257a2b22730d33d101603b41568e611c4e331c406933d10160fac3fa8d6d26a24222663d139267a203c71387f510161fdc66387f1293a398415683eb01da386c76a94bb101a3e240eb90890312050c89480811ea6) (ReplayFast.packedGroup 6 0x4d6c341927f25ca3a2c9068ef925524c4c92453759d3a33ac3fa948721ca200c402868321f64e143fd927f296e417ca9c91d324364dd4a578773101e4b948c7912926263b1c1e891c720460c5c189937b1a9d494e402925326a9515667587f528aa508a675c7f70ad249fc67590e7254d33aea4387f71d3a49fc67593171c3533ae67591090fee3a7487b87f11f021fe456b8a7528823854706927f270648dc87d8805069e0d448aa8e1314d23a045678f4d22da4c4c55e930515922bec8c38ea32a7e459c7c187e51aba203a7c1cc210fe24c1455e880506a20d3c93f8f83231e3224a7091992916431487492632886041c0c794ff02d239cc9dd5199a46e45545198a4b2332290482c8e2b287133ae7c087f924fe33ac699939d1de24bb49899534a73b3ccc88487f71d3a43dc3f88f810ff249fc9ce8e1b0a8252ec27e85011d66064492b93051bee059c97694ff278a2014a188df127723a2c9314ceba2121fdc74e90f70fe23e043fc927f19d64e7470d94050a82140475994b7270e35f4a8c880e99d744243fb8e9d21ee1fc46758f810ff249fc87d952923ce20146cf936d24421db43ba8ec71ae236ec6ee8eb329724c4c982941d1faa49ac2f78d991eb247742f290569b333a7487b87f124fe01ec0c44d9f8fee43dc3f88d9f1b46366483294bb09fa495c98293b4a4431fdc87d880506a20d3c8848e9d19d63e043fc927f26da4884a5d84fd1d6606446fb93d4a4433a743b687751ae21fdc87d8805221243dc3f88f810ff249fc9109313260a50747d98fd524d617bc82b91e72a521794a38924f23b93f5693f8fd51e6d3ece74e90f70fe249fc7d98cd103213ece7c087f924fe066c7d94fd59faa3dfa7d3d4b71f4e46948e94d999faa3dfa7edd05f0bd23f6a8d2d0e72a6a46940dc8f369f0344243fb8e9d1f0220142b490f70fe23664437927f262e434c91094ed0a8242e4401934d26b93e063fb927f0ad24c5ca054f739ee64684a575109a6261fec3fb9279262e44243fc85cd0ff61fdc89288050ad23e04658938524f254eca36880308361fc47d594ff20ba4eea884c7fb1f0232c493c8e9d221205948a487fb02ca3e04658910920821fdc892880506a20d3c2b492791d3a13f49bc93f921ee42147ff87f11bb646dc6948f4528853e063fb85e50ff61c5c7c0880f0fca4c4c9c28e9d0ad24a4c86587f128da4c143fc849719ed3e063fd87f7224a3e044025379a6f244a27bed34d1fbe02a2892d3850fea4494401873d0ad21a0c38d94af1efa203a9ccd4cd25ae4e649ab51258e7a4e143fa912524624f5c98991cb0ff249e47be880f1da615a482e8f73295e4d5c7e2944f0fe250ec7ab934519fe4d34189544fa69a513a7d5c16d020e0642769d3851da61fd27becf7d296e3eaca6693850fea449487d927919aa4d6470d5231a0164e1489291cb0ff249e49a68efd2462203c3fa934d0e2e53342e794d70e7a1f943a1911121964c24a3992b11f8a448c24b91c8a38f471c99e4cf199e24cf2918d231267935766ae933ca3eb47d499e54bda97a4cf289cd13921c64cf27d5d1391f554e9e89c93a6a6274c4c99e4d7d9afa4cf2a9cd539267937266e4933ca8f751ec99e4fb39f664cf2953d2a7267936661f3933c9eaf3d5c99e5305a60a4cf277ed1391df93a2e745933c9da73b4c99e5387a2724e1a862d0c51b315386a7092dca50f44e494354a3a9464cf282fd05f26793bee89c8efa9eab3d5499e545583ae4cf2873d0e726794b6689c92d89cff538473f5109a2724422880d1012679409e813933c9f033e0499e4f7da2723df26b6d1391df53c360ad933ca9e303cc99e506781ba4cf26d7c1cb26794b061f0933ca69b03b499e504183ba4cf280fc1e32679477e89c91dea64f0f6c99e51d3a272474aa43c3e7267950ee16b943aa24b0f9c99e51cba67a49e40ee8fb2a8db1fd4a3691caa4ab4cf4a5b95391c35463e99e92e5231d39ce7398dd6a70b4e147ef933d270a32c493c9255299a1fdc8928ef9290e200c993880f01da33e497994aea64f4cf493c81df254d44969c28cb1224949569c28cb124f24952a3bd33d1d5a51da9c2d139267a49e41f387f701da4a9ca9c8f7d270a48c4873880f0ff21f949938e61197a53b467c87f1293a407ca119041269a4b043848daf19ee125c833501fa2724cf43fb83e724f24a9c07692311efa203c9938e61197a53b467c901f0fca54e4a78876d1f8a3d5c7868d6d28a953c699e87f70fe252743f280ed0e2a53c44018de5055602ac678940f0ee14c9e99e91390fca03b49c287f921ce1fdca9c92550e2e173c0a2813f264e51cc9848cbd19f2495c3b692b31f8a12148e454718e2a1ad4a395255a2723bea67bc7850ba251ca840c5cf0f0a51ca80fd33d0396407a820d04119f24202820c80f0f0a1fd47308cbd19f21dd4a769040a6e7200c0189373052633dc92a9470a08344e499e87171cc233e438a8803208232f48fd94bb032205bc9ed91d321ce06dc9058f0720da20347ab93f4a7b703b499e51fb8fe2527467c8e1aa46748cc8945473a8e647ea7ffc36f101542161b8880aa4670d9c4054eeb852a202a980c3691015521e1a2880aa0fb41f499e4cb199624cf2739c29f10154ea6158880aa17b1f9485e5149a99a4522944d27f2511543ea8793a8a26b49fc89a4d29a4fe))) (q (q (ReplayFast.packedGroup 6 0xa8478a9081175e1fe49948d0e9b5f36bc3fb880f1df632c466194a3055e1f942b4934d101a4e1489292a7290e51dc40290410e861d1ca6887f91d6654144014cc39df61c5c65854a39b5e203c77d87e521021fe482092a71019420677d908119613a7674e876c9df732c477d871b29461fe44068cc320fa4d347ef92a71aba45dc8d092f3101e0b2ca578e9d1e4d528e6618cb129464c5c3fb54a39df6330c83e94a319624d347ef93991ad93bee3fb880d29463bec83e8803196215a49c08ef927ae33e440793010ff2330c98b935727524d347a9941a99f3200c3fb907d2752330c658934d19f2474c7b994bd101a0b2c83e8cb11df6330c9a691a126264e049eb93a92946506c8bb87f926be442c0408cff258a090418951779df64d3483e917722163f62661d27f10193bee6bc880ca947528c93f880ca947528c83e8d6ca94732c40a394a2996332c477d8cc30fea41f49a694a31fbe35b49198ef9028653347758f7d1eaa442a658ccb115aa1fd46618efb1fa632f4a7687f127123674a9c92130fca1e943cc880d19123084407909d270a402c8e38e7f269a48cc7a592d90ff653343fb8a751e5e369479d953d23e2509c6d1803520d6338467880aaaa731fdc77d934d0fea330c7e98cbd29da1fc4a9c950f1dfa4b043fd8cf9287a4c3c37e9105032206247e28cc1285a511c8e48f151009543e3fa880f2a1e1fec9c2880caa1f330c77d934d2a721fd47e98cbd29da1fc4a4e943d2a1e1bf47528ead1d3a37244024cb19962521c4064cb19df64d3465887f519863f4c65e94ed0fe236746ae8d6d274e203ca6692330ff61f947528f2e9963330c4068cb12466437277dcd791019367640693131b3a330c3fa9385290e1fec77d94cd29da458c3f84cc3a4fe20326d2cda51b46367457d87fb2882290c9c19237198629a47408ac9230e54fc5c088031c2a38345678f5b22de3a8c8b392f11bba28cca268a4b16ea522c5c590c527fd545e6619517254953469a694d09af3521c6bc87fb24f233ac7938d790ff60b6c40291250fed35e693f87f71af239842f2940b1006521c9898cf90ad243dc3f894ed262e4072730c7f5262635e4a4387f71cc23bd4a7687f0a81749fca0587f10fee521c6bc8cf921ee1fd477a8e60a1ef15a487b4ef5a70a521c67c949d26263bd46bc8ceb1bd24f449679139296e417c92a94ef2a7a356c6d885411c824cfc81a540ba62649fca43940b29da1fd2a05c7f724fe4c5c93f8ceb0fee15a4a058e1b1c3e3e8a720c5412272390480f90349af349fc9898cb11af248ce67c87f69dd73bac9199129101e33fc9c594ae9af332c46bc91bd19d64f44a29902f1ed63c9c79990e5100a5334a5b87f7262e4a22872d4cd296e474c3fa90e51eb2200c0c48191234a3e9c66090371bae37c46cd4d798fee32c46758d791e6649fc7934d79a59e1fc46bc918f101e32c4675927f26264dd4a0e8f2728a640bc7b58ebd26b620148e28cb5284650c46bb85e90fea37c479490d8a31f32c4675918f25ca1fe49dd92332a02434c93f93e921f64b3c3f89443031244d40838ddb0732474287dcf331e4d54066588ceb297649fca80935b1e4d386e3fb856919f2386a794d4431e52375a9bad37521f620146588ceb05b63c9a87dd0fb0e7a486a9bad4cd290e35b2675ce9d19d61fd49c287fb290e4dd43fb8e61197a49fca1191c7222a409c90291f7244a4fdc9ad94b72a724cb2902d48724fe4814a668d6ca40b33aca4393750fee398465e9115240a1fd493f9423204e471c9c287fb1d3a386ca7a8db10dfa53a4407928f100a35d480f947a9aeb150429c853b0ff217443c58d75216647c4a18846f08e6338483a8ef30cfe3e4a947cceb290e4dd43fb8e9d0fea4e143fd8e6129ea1bf470d8db129d2203c9728cbd24fe3d649478191198237dca119115204e200c8e3886f04c653fc9fb8f251e6e3a646f78f00a40b200c3fa927f1d3a387ca4e90fb0a8e1fc44028f590062086c1a7835104c606449028cdb21363362813c803197a49fc9c287fb0fee3a74873905f204e474c8ef935b1eb2419ca788f0d251e064466091b31fb6387ca4e90fb0fe22014018821b069e098c78392051a2a336c84d9372a367200c3fb8e9d243654f470f90fb0fe22014018821b069e098c90291b319b632e484394fea22b33ac3fa94870fee49fca1193850ff63a7488a8de321ce3f6c813921a9bc74454675948726ea1fdc7308cbd238e1fd493f9423270a3a746f1921b23ee533469991bd2385378e88a8ceb0fea521c93f9423270a1fec6f18d332849378e67587f5270a1feca4393750fee150429d91151bc61c5435a8e61197a471c93f8e9d1e6e49ac6c294b724aa54e4a5d8db129ea4a3c0c8903519824b9494392f31b663a6482392529b0b33ac3fa93850ff6521c9ba87f71cc232f48e38f37222a49fca118e9d2386361474c8d5d29da203c6e690bca22b33aca4393750fee398465e87f524fe5274a7687f0a38f1fd493f87f7270a1fec8e3911523754dd63fb94871d3a4dd44378f7f101e51547ef94a3297a542aa2ad48724fe53346b64f7fa6ea521c972912924fe3dfc1e492a6a6eb33ac3fa948721ca49fc74e880526ea515477c94a2a8ab203c4018683295e53346b6537599d61fd4a4390e510064e143fd880526ea50c43568df128aa) (ReplayFast.packedGroup 3 0x5352979c80d1af24d34a4e87f1299e200c9a9932725e64b943fb549d901a4d4c93f932719621fdca4e84ff1c354d4e3fb9353288236bc3fd53538fee36bc3fd880f1df632c438b87e50ad24d4c40294871d3a3722a43cdaf0ff6203c77d8cb10fca20349a9880505b635e44cb94870e2e29d470a909f159a4e0c91b8afb0fee3f1488082af21021fe456b937d1e9a377c73793971d46545c5358e852916322456494e1230e54fc8628e0ca6a71fdc6588569101e3bec9a98e5c9c1b36bc57d8a751c2a383484f8acd1eb6459c7e2880f1df632c43f2880d290e49fc9a687f70ad21c5c9898c2105b6440418a8cf5055e)) (q (ReplayFast.packedGroup 1 0x35e49a98efd0ff649fc9938d5d0ff24a9c873900b299a4d346588efb23ea330ca4e87f100f6533c40192f30fee509c75b92d71f2e4ac4a5d8735276e) (ReplayFast.packedGroup 0 0x101a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000100000000100000000000000000110002000000000120100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000100000000100000000000000000110002000000000120100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000100000000100000000000000000110002000000000120100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 97, 112, 116, 188, 224, 241, 252] 0x1002000100000000100000000000000000110002000000000120100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

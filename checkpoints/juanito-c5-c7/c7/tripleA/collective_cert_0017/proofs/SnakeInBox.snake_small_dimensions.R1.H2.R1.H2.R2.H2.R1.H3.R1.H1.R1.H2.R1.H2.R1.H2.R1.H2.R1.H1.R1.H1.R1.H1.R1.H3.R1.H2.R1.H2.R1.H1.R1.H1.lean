import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xd65a5246)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13d84a)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1025fd260)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1696cb29a)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xec5d1254)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1448d8)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x118e2a26c)) (leaf 0x1b23244c859)) (.fork (leaf 0x115197) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe05b9370)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x137e6827e)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x10d613266)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1a22444788d) (leaf 0x154878)) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf75e73cc)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x156ea6290)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x124e42274)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 10 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 59 0 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 20 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xdc5b124a)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x132e5e27c)) (leaf 0x2023c4768b1))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x108e0a412)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1736df2a0)) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xf1ddc3b6)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x14f69728c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x11ee36270)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x17627c4e89b) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe65c5250)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13f6774ec)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x13225442815) (leaf 0x18c711620)) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfbdf03de)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14b8e6)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x129e4c496)) (leaf 0x1e23a464869)) (.fork (leaf 0x17e27c4d88f) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 37 3 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 40 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(prev h 62 7 (by decide))⟩,(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xd9dac248)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1306594b0)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x105603404)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x15222443885) (leaf 0x14f8ee)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14b68f28a)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11c63126e)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22844c889) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xe35bf24e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13ae6e280)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10fe18268)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x184f022aa)) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x12e82c)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x15b6af55c)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x127e48276)) (leaf 0x1de39c718a7)) (.fork (leaf 0x17a2744a81d) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 24 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 44 3 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 60 6 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 34 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0xde5b524c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x134e6227c)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10ae0e41a)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x3285509a11822c4100a) (leaf 0x179eec2a4)) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x15369f28e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12163b272)) (leaf 0x1c237468861)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe8dca252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x105169) (leaf 0x143856)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11562326a)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x2bd)) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xfedf625e)) (leaf 0x38c3986b0ce18e30843046)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x164ec2298)) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x12c651278)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422744c821) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(inc h 13 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 16 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(start h 6 (by decide))⟩,(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 22 4 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd7da8248)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f6574ac)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x131832)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x16bed029c)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xeddd4254)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x14968b288)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x11a62d26e)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1422644b889) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x12789e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13966b280)) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x10e615266)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x181efc2a8)) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xf85e93d0)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x157ea854e)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x126645274)) (leaf 0x1ea394718a5)) (.fork (leaf 0x17a2844e895) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 36 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 39 2 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 59 7 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xdd5b324a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x133e6027c)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x109e0c416)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x1766e52a2)) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xf3de0258)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x105177) (leaf 0x14785e)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11fe38270)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x13a26c4981b) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xe7dc8250)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x14167b284)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11462126a)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x13225c49817) (leaf 0x2b5)) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12f82e)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x1626bd296)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x13c8c8)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1c22844f899) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(inc h 56 5 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 41 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 75 [76, 73, 11] (by decide)),(start h 2 (by decide))⟩,(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0xdb5af24a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13165b4b4)) (leaf 0x1161ef))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x107607262)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1706d929e)) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf0dda256)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14d69328a)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11de34270)) (leaf 0x1c23746689d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1288a0)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13d6734e4)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x111e1c268)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x188f0a2ac)) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xfadee3da)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x15deb4294)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x128e4a492)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 36 7 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 40 3 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(inc h 61 7 (by decide))⟩,(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 49 5 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xdf5b736c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xc217428821) (leaf 0x135e6427e)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x10c611266)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x19a24446885) (leaf 0x1538f6)) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12d82a)) (leaf 0x2023045f8bd)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1546a1540)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x12363f272)) (leaf 0x1ca38c51863)) (.fork (leaf 0x17626c4581b) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x145683286)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x116e2626c)) (leaf 0x1c236464899)) (.fork (leaf 0x16e2644b817) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x130830)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x14d8ea)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12d653278)) (leaf 0x1e23b46686d)) (.fork (leaf 0x1822844c821) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 38 2 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 58 1 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 5 (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 102, 54] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x124818)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12ee5627a)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1035ff260)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14e8ec)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xecdd23a2)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x148689288)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x1378be)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13225c4a889) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xe0dba372)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x140850)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10de14266)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x1816fb2a8)) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf7de83ce)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1576a754c)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x125643274)) (leaf 0x1da394718a5)) (.fork (leaf 0x17a2744d895) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 2 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 43 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 59 6 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 47 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xdcdb224a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13365f27c)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x10960b414)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x173ee05be)) (leaf 0x1822fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12c828)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x15069928c)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a26c4988b) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xe75c7250)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1428d4)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x113e2026a)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x13225c49887) (leaf 0x18ff182b0)) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfc5f13e0)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x1616bb296)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x12a64d498)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 75 [76, 73, 67] (by decide)),(inc h 63 7 (by decide))⟩,(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 50 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x12589a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x130e5a4b2)) (leaf 0x3dc3f8778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x106605262)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x15224444885) (leaf 0x16fed829e)) (leaf 0x1b23244c889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf05d9256)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14c69128a)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1388c0)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe45c124e)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13be70280)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x110e1a268)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x1568fc)) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xfa5ed25c)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14a8e4)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x128649490)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 36 6 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xdedb636a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x13f84e)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1338b6)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x17aeee2a4)) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf55e3258)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x153ea053e)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x12263d272)) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d81b) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x10c169) (leaf 0x144681286)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x13683c)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0x13225c43817) (leaf 0x63e)) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xffdf825e)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x165ec4298)) (leaf 0xfe1ec1f83b))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x12ce52278)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844c891) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 13 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 38 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 57 7 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 42 3 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(up h 75 [76, 67, 11] (by decide)),(finish h)⟩,(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xd8daa248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12fe584ae)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x104e02262)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x16ced229c)) (leaf 0x13225444885)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xeedd63aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x14585a)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11b62f26e)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1b22644b889) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe25bd24e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x139e6c4d6)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1348b8)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x15587a)) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf8dea3d2)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x104a07) (leaf 0x15a6ad558)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xc214424811) (leaf 0x13b846)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f45089d) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 24 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 39 3 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 60 0 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 48 5 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 8] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x12681c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13466127c)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10a60d418)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1776e72a2)) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf45e1258)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x15269d28e)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x139842)) (leaf 0x116a2b)) (.fork (leaf 0x1b62744d88b) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x129822)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14267d284)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x114e2226a)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x2b9)) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xfddf425e)) (leaf 0x1131c5)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x14c8e8)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x12be50278)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e899) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 46 3 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 32 0 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(start h 4 (by decide))⟩,(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 22 2 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0xdbdb024a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13e8cc)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x108609264)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x15226448889) (leaf 0x150870)) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xf15db256)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1468dc)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x11e635270)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe5dc4250)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13e6754e8)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1358ba)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x1578fe)) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xfb5ef3dc)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x15eeb6294)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12964b494)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 25 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xdfdb836e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xc216428821) (leaf 0x136e6627e)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x10ce12266)) (leaf 0x1a233464891)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x17def42a6)) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf6de625a)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x155ea4290)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x13a8c4)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744d895) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12a824)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x146685286)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x117e2826c)) (leaf 0x1f23846c859)) (.fork (leaf 0x16e27c4b817) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1015fb260)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0x18a29442883) (leaf 0x1686c929a)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12de54278)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c62ac528a3) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 58 6 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 47 3 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 23 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(up h 66 [65, 82, 98] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd65a5348)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13d8ca)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x102dfe260)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x14e86c)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xecdd2254)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x147e88288)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x13783e)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1422644b895) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe0dba24c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13866927e)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x10d613424)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x1548f8)) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf7de825a)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1576a7290)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124e42482)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 3 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 59 1 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 33 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xdc5b1360)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x132e5e4ba)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x15226444809) (leaf 0x173ee02a0)) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf25dd3b8)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14fe9828c)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11ee3646a)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x142854)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11361f43c)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x158880)) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfc5f125c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x160eba296)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12a64d276)) (leaf 0x1e23a454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 37 3 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 31 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 28 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 63 0 (by decide))⟩,(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 50 4 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x12581a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x130e5a27a)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x105e04262)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x15226444887) (leaf 0x16f6d75ac)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xefdd8256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14be9028a)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x138840)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xe3dc024e)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13b66f280)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110619268)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1857032aa)) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x12e8ac)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14a864)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x128649276)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17a2744681d) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(prev h 54 5 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 18 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 44 4 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 60 7 (by decide))⟩,(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xdedb624c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x134e624c2)) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x133836)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x17a6ed2a4)) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf4de23c2)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x153ea028e)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x121e3c272)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1762744d81b) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10a169) (leaf 0x1438d6)) (leaf 0x1fe3ec7787f))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x115623444)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x1ae2644b887) (leaf 0x2bf)) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xff5f725e)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1656c3298)) (leaf 0xf21dc1c837))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c6514a0)) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c23045089d) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 13 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 37 7 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 75 [76, 67, 107] (by decide)),(start h 7 (by decide))⟩,(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 22 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd85a9248)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12fe5827a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1318b2)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x16c6d129c)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xee5d5254)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x149e8c288)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x11ae2e26e)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1b22844c897) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xe1dbc24e)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x139e6c280)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x10e615428)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x181efc5f6)) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf8dea25a)) (leaf 0x2023045e841)) (.fork (.fork (leaf 0x10317b) (leaf 0x159eac556)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x126e46274)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2844e88d) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 14 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 39 3 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(prev h 59 7 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(prev h 48 4 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0xdd5b3364)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x133e604be)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10a60d264)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x176ee62a2)) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xf3de03be)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1478de)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x11fe3846e)) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xe7dc838e)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x141e7c284)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x114621440)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x2b7)) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12f8ae)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x14c868)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x12b64f278)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1422744c891) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 12 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(start h 3 (by decide))⟩,(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 35 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xdb5af35c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13e84c)) (leaf 0x2023c4778ed))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1328b4)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1706d95b0)) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf0dda3b2)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14685c)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11de34466)) (leaf 0x1ba3546689d)) (.fork (leaf 0x3605009912c25044018) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xe55c3250)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13de744e6)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13583a)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x15787e)) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xfb5ef25c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x15e6b5294)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12964b276)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 40 4 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 62 0 (by decide))⟩,(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xdfdb824c)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x13666527e)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x10c611420)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x17d6f32a6)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12d8aa)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1488e0)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x1921a424847) (leaf 0x13a844)) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xeb5cf252)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x145e84286)) (leaf 0x1fe3bc6f87f))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x11762726c)) (leaf 0x1f23846c899)) (.fork (leaf 0x1ae2644b817) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1308b0)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x12621441803) (leaf 0x167ec829a)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x12d6534a4)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1c629c528a3) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 38 3 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 58 5 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 100] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 52 4 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xd75a7248)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12f65727a)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x103e00260)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x16b6cf29c)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xed5d3254)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x119e2c26e)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1b22644b895) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x12781e)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x1408d0)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10de14426)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x1816fb5f4)) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf85e925a)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x157ea8290)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x125e44274)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2744d895) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 11 2 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 53 4 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(prev h 59 6 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xdcdb2362)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13365f4bc)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x109e0c264)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x151872)) (leaf 0x2023fc608bf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf35df258)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x150e9a28c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f63746c)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1762744d893) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe75c738c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x140e7a284)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x113e2043e)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x2b3)) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfcdf225c)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x161ebc296)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13c848)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14227c4e899) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 41 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(start h 1 (by decide))⟩,(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0xdadae24a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13165b27a)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x106e06262)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x15226444885) (leaf 0x16fed85ae)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xf05d93b0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14ce9228a)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11d633270)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x128820)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13be704de)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11161b268)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x13225449885) (leaf 0x1887092ac)) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xfadee25c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x15d6b3294)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x128e4a276)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(inc h 12 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(prev h 54 6 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(inc h 61 6 (by decide))⟩,(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 49 4 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xdf5b724c)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x13f8ce)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x10be10266)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x153876)) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf5de4258)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1546a128e)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xd214424847) (leaf 0x122e3e272)) (leaf 0x1d639471863)) (.fork (leaf 0x17626c4981b) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xea5cd252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x144e82286)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x11662526c)) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1005f925e)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14d86a)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12ce524a2)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c230450899) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 52] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 42 4 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 2 (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xd95ab248)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13065927a)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x105603262)) (leaf 0x1ba344668cb)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x14f86e)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12b826)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x1458da)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11be3026e)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1b22644a889) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xe2dbe24e)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13a66d280)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x10f617268)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x1558fa)) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xf95eb3d4)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x10617b) (leaf 0x15aeae55a)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x13b8c6)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17a2744a88d) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 27 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 60 1 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 20 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x12689c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1346614c0)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x10ae0e264)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x152874)) (leaf 0x2023c4708d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf45e13c0)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x152e9e28e)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x120e3a272)) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a26c4581b) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x142e7e284)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x114e22442)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x13e2644b817) (leaf 0x2bb)) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xfe5f525e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1646c1298)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x12be5049e)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 46 4 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 32 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 75 [76, 79, 11] (by decide)),(start h 5 (by decide))⟩,(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 51 4 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 35 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdbdb035e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13265d27c)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x108e0a264)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x172ede2a0)) (leaf 0x1822f45089d)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xf15db3b4)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14ee9628c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11e635468)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13e2744d893) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xe5dc4386)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13ee764ea)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x112e1e26a)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x1aa2644a885) (leaf 0x18c7112ae)) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfbdf025c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x14b866)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x129e4c276)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 37 2 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 45 3 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 31 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 40 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 28 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 74 [76, 66, 106] (by decide)),(inc h 62 7 (by decide))⟩,(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xe05b924c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13766727e)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x10ce12422)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x17e6f52a6)) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf75e725a)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1566a5290)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x124641274)) (leaf 0x1d638c51863)) (.fork (leaf 0x1422744d88d) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x12a8a4)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x144858)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x11862926c)) (leaf 0x1f236464899)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x101dfc260)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x18a29442805) (leaf 0x168eca29a)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12de544a6)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1c62cc528a3) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 58 7 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 47 4 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 66 [82, 98, 2] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x335c3ff4ccf99ce333c3f04cd3999e334c3f24ce78fb21f6c672cce50d3e0d7434e4ce580ca1a6c1b0869c99c71fec402880c999f333c66487d0999f333c5bd87c0999f332c66787b099973384665879e99c31e5c3cc8cdd99ba1a7c19f869b007e1a8266ec0430d41336666d8cd910f5336e4368ca710dd336666c8cd719a621a442c880519b6203c3fe87ff0fe21f8c3ed83830d39336e6688cd91996333c5bd8cd3199221a4402886b10a6337c41f882519b61e7c3d88cdd0f821f443f24cdf90b2215c41686eb105d33766658ccf16f6332442c8857104a209c4098815101a1fec66d879f0f621f043e887e10fb21f6c03c83bd0d3d336e40a881310b2215c3cb879900f60efc34f4cd999a2336442a4cd1908e327c4244cd999b2334c66b8843108a20b44178cd10fc61ffc5bc882519ab204c373881496f320144074cd1905e20b43ec86e50fb5335e6698cd70fd1334e6698cc90fa5334e6698b7b0f85334e6678cd30f6533666658cd8999f332c66787a09997332c666878c9997332c64c8cc70eee1de43b787710ec21d343a386cf0e91336666c8ccf19a6335c6648b7b105620144078829102a204c3d087b30f861f4c3f487ff0fc61f943ec87db0fa21f043d8879f0f2e1e6403e83c30d3d335e66b8cc90fa9335e66b8b7b0f89335e6698cd70f69334e6678cd30f49333e6678ccd0f1d333e6658ccf0ef9332e64c8ccb0ec532663ad8c990eb9336666c88051021336666c8cd319ae33245bd8ccd1996200440187ef0fe233443c787a50f6a1f143ea87e70fd21f6c3e987c30f661e843c68b790ec61ddc3b883850d392de63ad8b790eb933466678ccb0ef61df43b8876317ce1d7266cccd919922dec66b8cd3199a333c6658cc70fd61fb43ec87d50f8a1ed43d187a50f2e1e3c3bd877d0ede1d9400d87470e99334e6668cd30f2133363c28c9b0f0d33666648cd90fad33263e48ca50f9533665bd8cd90f8d2dee3dc8c9d0f75336666b8cd90f6d335e66b8cd30f4e1ea43cb87910f0a2dec3c34cd999b2335c3d54cd999b233243ca4cd999b233343c14cd999b233443b64cd999b233543ac4cd996e62dc43a24cd79992334c3c94cc9999a33243c04ccd99a233343b54cd199aa33443ab4cd596e22dbc3a14cd39992333c3bf4cc9999a33243b44ccd99a233343aa4cd196de2db43a04ccf9992332c3b34cc9999a33243a94ccd96da2dac39f4ccb9992331c3a84cc996d62da439e4cc796d22d9c39d4cc199822cb2662ccc11655330e5948cc18d662c9a65accb5137132fe65a89b6997b32d44da4cbb996a26ca65cccb5136132de4d78cb58d5626b2659c0090e16002a658c0090e12002a657c0090e0e002a656c0050e0a001a655c0050e06001a654c0050e02001a653c0090dda002a652c0050dc6001a651c0010dbe000a650c0010dba000a64fc0010db6000a64ec0010db2000a64dc0010dae000a64cc0010daa000a64bc6b50d5a1b1a64ac6b30d561b12649c6ad0d6a1b0a648c6ab0d661b02647c5f3001532362f8800a991717bc0054c898bda002a643c5eb001532162f4800a9907179c0054c818ba6002a63fc5d1001531f62e7800a98f7172c0054c798b92002a63bc5c7001531d62e2800a98e7170c0054c718b82002a637c00b0b7e0022636c00b0b7a0022635c00b0b760022634c00b0b720022633c00b0b6e0022632c00b0b6a0022631c58f000d31862c6800698bf162c0034c5d8b12001a62dc587000d31662c2800698af160c0034c558ada001a629c56b000d31462b48006989f159c0034c4d8aca001a625c563000d31262af8006988f15740034c458ab6001a621c559000d31062ab8006987f15540034c3d800e154c0024c3b800e15440024c39800e153c0024c37800e15340024c35800e152c0024c33800e15240024c318a66000a617c531000530b62978002985714b40014c298a56000a613c529000530962938002984714940014c218896000a60fc449000530762238002983711140014c19880e002a60bc40500153056201800a982710040054c1187fe002a607c3fd001530361fd800a98170f8c0014c0987c2000a603c351000d30161a7800698070d340034c018696001a5ffc349000d2ff61a3800697f70d0c0014bf98682000a5fbc32f00052fd6196800297e70cac0014bf18652000a5f7c32700052fb6187800297d70c340014be98616000a5f3c30900052f96140800897c709fc0044be184fa00225efc27b00112f7613c800897b709dc0044bd984d200225ebc26700112f56132800897a7098c0044bd184c200225e7c25f00112f3612e8008979709640044bc984ae00225e3c25500112f16129800897870024128800a97830024127800a977f0024126800a977b0024125800a9777080c0024bb9840200125dbc1ff00092ed60fe8004976707ec0024bb183ca00125d7c1e300092eb60f080049757077c0024ba983ba00125d3c1d900092e960eb8004974700140ea8006974300140e98006973f00140e88006973b03ac0004b9b81d200025ccc0a500112e5e0518008972b02840044b93812200025c8c05900092e3e02b8004971b01540024b8b80a600125c4c05100092e1e0278004970b01340024b83809200025c0c001008e000a5bfc001008a000a5bec03500012dee019800096f300a40004b77804e) (q (ReplayFast.packedGroup 6 0xada75cccad19253ade59b829716713ad61df83c11ca93ace5ae8b5e9d632cdc6b38b389d5f05643534ead971e3242755c3970d393aa60d786bc9c0f072c7034ea78c521c843174ea5850a3252751c1190d453a8635c869f0d460b5c5db8c911d3f01740458b8f02353a76352864b071611ca74dc5dd0c5939fe73f86ba9d331a84056803901cd3a5e3f783790fe13a5617486ba9d2732946494e9180d2076a747c88f08322242746c4150d7d39363508e4d01c93a2e2f1862c9d0f0f347434e89827a1ada743c6b107961474394851a9d0b08241088c909d07089c7324e8186021a6a73fc63b1ce539f635d8e171ce539ee0fa86b69cf304f42ee86b69a9306fc3668d489cef33346704e75820a046a72dc69f0072396a739c6850d7539c60fa82409cdf0c5c1804e6d937613a44de4e6b939a273c0d481b30d7939a65c58c909ccf398c103820f1c8e3244732c1e90485398e122824103de391a713ce270c51395e72b8e549cc303ec0ad4e5f80ba019c7234e27839e389c3574e5d86ce0ddc6494e5b80c237c272cc0f108a61aa272bc6b10e26148a72ac51d0d61394e1ca869c9c5f135438f84d09c6b38d47174e518d72081c1694e4f87da1a7a726c6a10da2038a725c49d09421a9c07d86a49c9301a402f8e47844208946484e4588ea1a92721c11f0d45390619085e5085538fe0378071192138f63538155171e056271dc2d50d7138e635180fb023d38de28085090d7d38d60b7849f0d4d315e3588c5718ba148a719c3ed042a37c2718c16b02e21aa4717c4a30d4938b602080849c5715c42ba8c929c531aa404b818c9b2701d46c98c909c2f385c32286a49c4f18b439586289c4b02e464a4e2387be1a7a710c69d064215fc1c94dff9aa60a1c6ff86249c3f387c16386ba9c3f19b435c82c50d4d387635b85dd1ace199a70dc3210859385670a86cd19ed386633386b69c2f359c14f86b69c2b1a6c5c38b8d0041384e046869e9c230e7434e4e0f970e2e3467c869c9c1b2e9c5da8b871921382e32f86b69c1308946aa4e05844a090c7028e078a861ac2702c1cb0485380e09986a4970b1a945c58b85026538060ab86a69bff14fc3584dfd815a02c434d8dfb862e10aa6fcc6bb0d1a18ec25086849bef08541694df5832e071a6f9c69f07b61c441ec4df1810a1a7a6f7c69f07b61c5c1ef4ded850e0b526f5c6010bf6325a6f4c6110c26325a6f3c4a9082611e26f2c3a107561afa6f1c161032535a62068d689bc30b5c35c4ddf85b21ae26eec4df0601376e0b081909bb318142ff8c969baf1ae410382bb05ad375609886a49ba71adc3448cee99db1adc3458cec9ba31a7c2cc83f307a937066e08a789b9f370453a4dcd9b8229da6dfcdbf15c5372e6df8ae49b9336fc5734dc79b8229ea6e2cdc114f9370e6df8ae89b8329c46558a729b7f2b7c6588ae09b7b1ae416182d69b771ae410382d7176e091a6dcc221040e091a6c2cd85152936de6c28a909b6b36145494db39b0a2a5a6d8cd85153136be5548229155536b610781da9b5704643514da982c2063a6d3ccaf04b536965dd8c909b4711443124da189221a9a6cfc59d0d7208743584d9d9952076a6cdc1190d4536661498d8e9b2f07043574d8f9956363a6cac2ab0221364e1d980770d4d364635483ed099d363e11281e69b1b0b4c35c4ba98d762ea45d582f29b170b5c35c4cff8d4e1a9422f8cfe9b13106405b86a49b0f1a8c09c80fb19f936165468cad151d360e18b8409086536061fb84ce9ab710f46ad4d7f8d422f745f280e49afb189c3128c7d1906325a6bdc5950b36324a6bcc6830d7535de01c869a9aeb1ae45d382d29ae332bc2fb8d7098bf1aec3408c5f0d0935ce19e85189ae3139c2e64d6f81320fc434f4d6d98a6324a6b5c59f192535a620b8c969acf190c31e86a5054a1aea6b2c2bd05ad358e2f085450c49358615f866d0d75357e05f80c51929357617a86ba9ab7110c0608c97196232526acc1f103d632426abc11d0d45355617986ba9aa70a243504cfb8d5233ec2674d51812e026c6a7c4cf0d51353634a80970d51352e35b86650e62198a6a4c1c30d5d351e5b28b749947328c5214d45994629026a1cca3147d35066518a3c9a7f328c51d4d3d994628e2650cca111ed34ee65088f49a7332844794d37994223c269acca111dd34ce65088ec99b333644464cdb99b621e2698ccdb10ed34be66d88749a5b336c4394d2b99b621c2668ccd110a534a666888509a4f33444274d2599a22132691ccd11095335e66b88409a43335c41f4cd399a6208a68fccd31041333e66787f89a3b333c3fb4ce799ce1f7a68dcce70fb9332666487ce9a3333243e64b7b96f61efa68bcb7b0f79332e66587ae99c333843ce4d1599c21e6a666cccd0f15344e6668788993332643b04d1199321d7a663ccc70e9d343e663874c9a1b2d9c39c4d0b8d6a191a684c6b50c65341e35684f09a0b1ab42754d038d660b22680c6b3054d33fe359810e99fb04843514cfb87f21a7267cc317064633de012869a99eb04d43524cf38d761ae416b823105e533c6672806107260c6434d4cef8d6e33b631d866099d706443544ce984822ea41224ce38822106c64b4b79827a1a7435b857b0bba197a651ca35194628da650c8e9194223aa66bccd3104e335c5bc4cd3999e334c6714cd799a6) (ReplayFast.packedGroup 6 0x3d027a3cf471e853b6676c8ed69ee73dcc7b74f759eea3dc27a2cf451b613d1e7a38db29db33b646c24f739ee636d27bacf751b6d3d167a28a8a9e8f3d1c5444ed99db22a1a7b9cf7315093dd67ba8a829e8b3d146e24f479e8e371a76cced91b813dce7b98dcc9eeb3dd46e74f4594c23d127a3ca5f1e8d3b6652e8ed89ee7296c7b94f759eea292452c4d3d943e34f265bc997196d3d367a68f369e9f3d3c7a44f519ea23d2a7becf7d1ef13dfe7bf8eda9eef3ddc4af8f7a9f0324dc7c04ca199423ce269dcd3b1eb134e669c8f5a9a6f34dc7c34d359a6a3e2276ecedd11aa34ca695c85b1a55348e4188d229997332c6734d179a2e346a665cccb1991345e68b8d189997332c5bd4d179a2e1eb468a87731a2534466888d0d0e9540560fb8f219e421aba809cb6116c6351a719c3f91c653e467c886a09d2332a47484ee19dc21a8a781c1611e0537de6fb86b8a0230634354500f9bc61aa26c0cd810d5136b66548dac97e7178c1374c1b98362fca760cec10d6d38be71786a8a01b376c3544d9983d63662805c15b0d4d40260aa86a6a00f0bbc35d500589a61aa2801c4d70d51400626886a8993f327c1f24fff891a1a9a7fec48f0d4d3fee07086a09ff306fc3574ff7855e1ada7fac6810d753fce33f86ba9fe30f6c34f4fef80461a6a7f6c0210d353fae23786a49fd3198435b4fe789261a9a7f2c4770d493f8e23a86a49fc311c43524fdf87ae1a7a680cd671a01326e64d83309fbb14843584fdb995a16427ecc51b0d613f5e65283529fab13e43574fd39956079a7e8c2f10d753f3e0a986a69f9b0bdc35d4fcb8a3e1ac27e4c5230d613f1e65785cc9f8b046c3514d0b9ace342a64ecc9d00953f0e07286a09f83039c3504fbf81be1a827dec1930d513eee15a86b69f730acc35b4fb78cc61ada7dac18d0d513ece0c886a89f630b6435c4faf87aa1a7a7d6c3dd0d3d3eae182869a9f53022434f4fa787261a727d2c39b0d393e8e65481da9f43021c34f4f9f87321a727cec01f0d353e6e64e83449f3313dc3574f9789f61aba7cac4f50d5d3bfe6468efe9ab7032c6ad4f938202117c3524f91815a037a5e4cbc91929358628c86b09c3f387c6b086a69df71a3c3128efb0c513e3e65485609f1b181c30486be9f1715142ef86249d6f1adc14a8f249dff31fc77f4d679ace3ada64ccc990ee93b7676e88fc9f133b7447f4f879dba24027c2c94d12a13e0e4a689529f0325344a74f7f92ea25e27bec97512f53dee4ba89769db73b6c4c44f799db6262a7bbcedb130d3b6676c8a6a9eeb3b645334f739db229a276bced715453dc676b8a9e9edf3b5c5504ed59daa2b5a7b6ced515b13dae76a8ada9da73b4c5774f699da62bc27b3ced315e53b467688afa9ecb3b4457e4f639da22bfa7b0cb2f16613d7e5978b329d633ac459d4f5d9d622cf2767cecf16a13d6e76e89029eb33b744824f57929a25527aac94d12ad3d4e4a689589ea325d44be4f4f92ea25fa7a6c97513013d2e76d898c9e933b6c4c74f479db229b27a2ced914dd3d0e76b8aa49e833b5c5534f3f9daa2b7279eced315e93cee7688b009e733b744834f379db6264279acecf16a5336e66d888a9e672cbc59a4f319d622cfa66cccd911453cbe34a8e9a9e5b39cc11486869acf0a5c6b386b69e570a2c1468c949e531a84020828701bd3c9e08c86a29e4b0ac435b4f23885a30342154f218b021a726d1c5dd1b453c7e72c85dd0c493c762ee8f1b88a210aa78cce590bba10aa78bc63b1c313c563518ce506b23bc408c4f13862e1a6a788c31d06261afa787c69d085a11a41ce4f0d9ad2325c204842e9e1731fc64b4f099c96390a783c299056d3c1609b815f03253c0e0af81630d761a94780c63b0d053bfe6098c969dfb073c31787211c4d3bee2ec8dea9df31aec15e86a69def1a9422e836708e52e566cd8b951aad3bd602e8c909c2f0b8435d8e171dd21a0a779c3a70762324a6b8c40b1ae13bb60818eec9de302b434d4eef88ae11440c94bf98d3a1a7c1ed83d517de30245fc86bf06260e745f5842c9ddb029c7214eeb86061a6a774c167096e1a92773c6a5192e35a423084749dcb0aec1794ee38d36007c36480229dc302b402f8d9a9dbf1a741cb839519ca35bc38c8df09a4304240914cd786b63972687c69d07260e742b985771802324a663c3170d39337e07d81070d4a18ec666cd6908e9338672386ba99a320144054cd999b2336e66d8cd1199e339c6648b7b199633846668c990eea1dc43b783230d3933466688cd3100a202a668ccd110ce34a44328cdf1075326664c8cc71a1a1cdc39a8d0f0e8e1b2c3a44cd199a2335c68f88151026348441686e7105d3b7635088f91cb223ea76dcedb0d4e3b74354898502c6260a76dcedb0d76261425889829dbb261471a89829db7261471889829db3298c6548a649daf3b5c34f8a9d042e2a6a76bca9d1b3e2a6a76acad3195e2b52769caed0bc62baa768caf719662be2767cecf0d4e1ae45a78d6116993b3e5a78e1f16993ac659b8b391d623ade70b86ba9d633ac475b86b69d9b03ec08e4ecb8206046a5f4c35719252fce5f98be90d7d3b2634f8089010a1b84120824519d22e945dccbb919213b1e6b3863b1aa93b164dd84e113793b0e354809f031d3b0615a86f3055d3afe23986a49d7b063c3544ebb8536))) (q (ReplayFast.packedGroup 6 0x1a8c1f6869f042a0fe43508e5b20a61a6a764c69f0082072476450658d3e09041228ce91d922edc648804103de40943584eeb8d363bac3898faaa0c718ec75f50619ad210b274fc6a31d3e1a7a6d2ce5d0c823afa719c6a307da1a7c10a83f91c663ea402e80671b49417e357831909be3e5282ec241048a2edc6ac505b81fa390a5f4c35f17d1412e0f5904aa0b317d464b5057955240f45554de9962237a45874ddd9bba1a6a82acc971bd618dc7394ddd8632377281ec5a92079414e18b8f1ca0a32c443058b0ea09f1cb43134e719ce21aba826c24705be3eea825c247175a3eea824c19b1f45411e12386f9048941162bb8c92a08714ec35850418d2237ac3144cd399a605d2812c6af0afe1abc26f85db0632409281fc19d192140f62d38c92a0771a9c6ad8fe6a0730d9464950379406141c500503193c227746999030a06b391c123503386ea1afa818c9f913ea284c5078dc71a3737145298a511a363de45618db49df3125c2508ef89c4f381c71381c919163f2a817ccdd1ff540b625284991df140ae5eb8c9498b335847e58c3f18b2324a814cd671e49409e15e86bb1bd639ca812c53b1f29408e02d80631921408614e8f24a03f391c6ac8246a03b07e42be86b6a0371a741908e5299971ac43158fc91ac22fc46168e7786761afa758c40b1bf534f669e8a4a9b6736cc5064d2d93da283279dc9ed140d32de4e089d29a2f345c4ec4cbb938227627bbcf77197537266e48cb69da33ddc65b4f83923e3e0a7c0c91f1f013b7676e890e9ebf3d7c45f4f3d915222fa7a1cf5f118936de45488c49b9b220c44a4d2b9106226a691cd231a553b5676a8dcd1b6e36166c28db39b6636c66d88d179a2e3d0c6e4cdc91ecf3d9c79e8ed11e763d867b08f5f9ebe3cce7998d2d1d62334473b4f059e0a1aa264ccc991995347664c8d1c999f32646674cc99932332276acc991da9373664c8dcc9b6f32646db4d85993236126d9cc991b6536c664c8db09a2f326468b4f4399323d0a6e4cc991b913d9e64c8f669e7b326479e4ed199323b4279dcc991e753d8664c8f609ebf32647af4f3399323cca696cc991a593ac664c8eb09cef326473b4cd19932334280cc5ad09e5405e2d683809a1b185c2764d1382f209d268ac22f00612dee15582a89a330aac1384cd3859a0b2a667cccf19a53326667881c9a3b34746644ccb99962062664cccb103d33466658cd09e6b3cd45ac4f499e922d62660cb191981373e58d8dce9db72c646e74f3f9e7e2c326dacdb516193d167a28eda9eeb3dd476d4d1b9e8a2ada673cf75156d328e50c8ca29b8328646e04d33942e37027c4c9e513f93e1e4f189fc9eb727944ff4f4d93c627fa65accb513953dc67b889ca9ea73d4c7a64dc39b863d327a0cf531e813d666e18f409ebb24644974d29923224c2650c8cf1941336666c88b69a3f347c6944cd399a63d72665cccb10113ce65ad8b5e9a231d1c6884f7b8e923442798c7471e613d2e3a48f309ed73dac5854f6d9eda2c227a3cf471e953b6e7a38ab89ef33d1c5594ed99db22ac27a5ced915693dce7b98aae9997332c3fa4ccf9996333a79acb4b1e693d265a48f349d9f2d1c7674f37968a3b3a660cb251981373e5918cc0998b2c846624cc3963e330a76acb131daa2c1a79fcac91e7d36d65638f3e9dab3b546da8aac9e8b295c7a24f7594aa3d126dacdb51ee937366da8a4c994728cc6514dc19462328a6a2ca2f1a89371e5168d449a8728ac6a14dc59452350a6a0ca271a8134fe5128d409b6f36dc69f4d3d944234fa6dacdb51a7936de6da8a229b0b36145044db59b0a28126d9cdb313dd36166d989ea9b6336c44ea4db39b62274268bcd17138536c668b89be996b26ac65a4f71935232d265fc9a7197d3dbe4d28cbe997b268c65e4ed7934232f265dc99f197532e64ce8cba9e873d0c65c4cb7933232e268bcd17196d3d0e68b899a9e9b25cc7a64f4192e23d327a7c96f1e9d36fe4b68f4e9ea325ac7a84dcb92d23d427bec9671ef93dfe4b28f7c9b9337247bf4f7792c23dfa68bcd171eed372668b89629ea7252c7a94dc392923d4a7aac9471ea93b4e4a28f549eaf250c7ab4f6992823d5a7c1c93f1f053e1649e8f829ecf3d9c7c24f8192723e1268bcd171f013d9e49d8d179a2e247279ec9211a2f345c4864ed19a2e2442650c8e7194134ee4728d3a9ecb238c69d4d3991c234e27b1c8df1a7134de46e8d369a6b236c69b4f3b9e7634d276ec8d71a69345e68b8edc9e77236468bcd1711793d864608d179a2e229a7afc8ab1a2f345c4494f33912e345e68b88809a5b345c4424d3190c634c2697c8611a5d3ac67588d2c9a5721746964d179a2e34aa758cd1710bd34a641e8d289ebb20ec6944d279072349a692c8371a4d39de73b8d249a4720cc6924d179a2e348a73bc8351a2f345c40b4cd19a2e206a667cccf19a1347668e8cd09a2f201c68b87f29933326473b4d4796c6351a688c7351a213cc639b8d10998333047984cc5998a3d72661ccc31d6133066608f32998b33147af4cc399863d8279fcf3f1e753dae7b58f629edb3db47b24ed59daa3b4279fcf3f1e793dae7b58f669edb3db47b44ed59daa3b4a79fcf3f1b853dae7b58dc89edb3db46e54ed59daa36fa79fcad11e7d3dae5678f6a9edb2b347b64ed59daa2af45654f459e8a) (q (ReplayFast.packedGroup 6 0x3cce62190d31e65336666c8ca09933434c64c4d1da1a63472668d0d319a13d0e8698c431e8534ae6218d2a999f333c6984cc9a1a633226d9cc4321a636ca7bad1231ee9345e62190d31a2d3d168918f449e7f448479f4dcd988637326dad1211b693dae8908f6a9edb44847b64ce7a246339a7bcd1231ef13b668918ed89ebf434c6218f5e9b93434c6218dc8a28f310c44351459886222266dccdb1141443688686a297bf2f7c5cb8c94a28700b42154e958d261a5434482471d2a3eca62dce5f0d7530066008c5b1925450670f8d8aa27f083c64850b18d5e137c858513d851218b289dc69f1de63fc2669cb93176e334c0b951399cae44de28284ff0d7d44d622884d89feb1aec31d8ff4a267388435751318d4604f4721512f8d3e3eb438e8faea25b1a741ac83171f4d44ae66e8fbea253280c2858a00a2034404351512789b63e3a892cd3f1a82347e86b8f3a99ab04dc71c4f93820e3e4c3534cd999b6229466c4ccfa1a6333c417882d19aa347a86bca1b21ae2872891ca7f202a2a02890cb051aa62c0a66dccdb188721f4866887ea1a71a743b883230edd347e6648d1ea133426486986ae988f311c6218e80a1bb425c86e86a6a23f18e47f4511d8df63ee2785c5f51e16413a88dc70d1f3d44663f790770fe1445e6ad8ffe998f331c34d51158d72387c7d84d839ad2360a889c9bb034226f2888c19f016a369a885c431085a4284866869b0076442a887c6b904363632886c0611b553bc602083171de2442e19086af062e1a6c0308323062e1a6c0cb8f9ca213354c35c82151b192fbe09b86a49aa7354c35c50a58d4a3ba47f28feb08b618ec8524c1998323baa82ad0550d75305e6098c17182a103c7d58bef1ffd441e40a83b710254416357853920bd440e6538c96a2033e4c67e50ffa19a36aa774ce311dd143f66b4845b1fc542c618d8f949c5b086c7164c75885631d485850fb8d6e18fc7f450f98d36339487350f7815633f287ac4091bd543ce350803d1f212fbe5f786bea1e33cac6ae50ef84d60ada82dc0a720b53aa67548d48a1db031475750eb939e1bdc4e650e99376068c4de50e7815a36aa872c6a921c705947d950e182be3eca86fc8150766204a85cc8912172223a86ec8bb1ab622e286dc293192143665548aab045a08ac64850d794061bf450050d584da32526b8c5d91ae13cc679882fb1a21434e4dd84e3137943462ea85d9192d338e4488ce3111d433e4e781ad1399433684686a097c32f345f08c94a19737c4373808ea19309ac64a50c78812102c64b8deb0baa18b2862c433085617646b450c388661c8421750c1895a18ec7f150b7924642da85fcf851efd42f66538f2aa17718ec70c50b999c632cc76450b79f0a3dfc65c4d1b997627dc50a8dc7196e27cc5088d1aa16b2aa42d18aaaa16735a431f8fe29dd33ba435d50ad883e42b2858cd692141380e5d68e02980b30146288c929adb31846b650af95522aac1118227192142b620e8c96a15718e46bc50a9820203ec6d050a796223cac58750a58d76058435350a3876a0ea464950a188621c3c216509f8d4e040c05f8eaea12b0e7c84a509d9fd630147f1509b9db63d2284cc9bb033226f284bc8bb018e22e284ac3a50d7d2ffe5ff90949d1b104c746509597fa3afa849c6a50c82314c7f54e599cb21a82848c6a51cba324c22e8fe4a11f110c21e8c96a11b02c43514d499a921aba832c42b1e464192845c3591f5d422634f83351f5a0e941d68c92a10f0c8c7d350858d7638c480350839c621aea840c69f092a3bcc6f7507f9406280483e850706c60db4649507d9406280471985030d7d41ee5888dd9161d41e635380bf0216402a754c1a71d5135ae2d08d6aa0ef01b40358c90a0eb381c3124ec99b123892838d0530812102c6f54df58d6200f46fa506f99ca01847898fa6991f205403988129c67280c2868a009c4f273c0d889cc9beb37d4358504b80ba019c80f50678d420fe41fb83ed0d3e08543518e5b0d36419c70f8451062e412c74f905d1c0e389c26384bf0d221a5435d8d8d05760af480f8289050e35643538b9f00ce3674358904d1c663f1483684e90bc633747c986a51f9610b47f38eb1191e35a2713c3f707f20fb434f821520ce1a8c8258e9f20ba381c72d869b062e1144713906f0812102c83886bb1bd63b2435785df0c4d3b267648efd0d6241ce2fc8d8ca0e30fdc1fc83ed0d3e085483386a31d3e417470384510576407c6ac8b9f00ce36748268e3320da07142f186a50d6210b4312904f190635a2837c4511c3e10ac21985e30bb2177c35781f51d823eec82686a50d763be42068deb1cf9389e1fb83f907da1a7c10a90670d46412c74f905d1c0e396c34d831708a2414c2ee8409081610b471386bb1bd6189a713c3f707f20fb434f821520ce1a8c74f905d08a20aec80f8d59173e019c6ce8e3320da071466e86a50d6235a481284e90bea389a825c3f907ee0fb434f82150d46396c34d845120ce02c46fe90530bc6412c71980dd1b1941b63518dab0dde3f12835cc11181e3f9a832cc791bd5419e1f6869f042a1a8483386b1050e3632833c6b707f20fdc1f6869f042a1a8c350906701621a548328e071b4617e46c650658d3e08543518e5b0d363a7c832504fa09e18b26b6cc011ad9334e6698d02a0d3176c6e950678d6e) (ReplayFast.packedGroup 6 0x48ee4f89177a42e45da8a7ce071b3e453a892cd2d224945de5089176a47339947428e629ccb08947324e6d80ce201464c90e99d2e44643524ccd999a1a9266cccdb11a6336266dcccf114a336a8c1d1830d453b1676286af21d239b435852379c8e411a91acc6f18d235a48614dd59d723752667cccf222721646b78856a07f00b4707903f1f3939b673691130d3548ce46388c9117622b42218ce3113148c61749046990f35a477f8c870c5545ee90b8cb117a2325c4e6912913b6284c4fa8dc7141e45ea917cee9092e3af289bd1371ca948b67bd80151e9548ae1dd86a6a4530a4c7dd50eb93c227e44fd89e721d6276a913c9271ed146f626191bca24f38ac8938c92a2d73de476c8ac322d548961498d54a35346a435c5169a2d2404c6628f3716ad488e63b8d60a4433964761515ba2b61ae290fce371ca948761b38e2aa43733946d54ef580ce3bd290cce4300fe2f7a6bfc6b91afe1a82878d0f10d7535fe6bf82831f61485e5238e0714894856354914b2005484e6a99114a13b114426c51ab867a46ac35051738d4a190461c8c3322e5424e849909d192548466b385e30ca63ee2846d08d0d413b2634f8faf1d9237ba907cfaf188a4522698c53b1a62084c358520d864a1a72640c9d71b8a27dc5074f998a7618ac7cc8c8120b1482e15e8fb0a1c3438435451fb8af640542bf86af042647ea904ce1f057a3682903c5730d39481634485dd209d480e64f8f8c9e2f1a2478b5201871210b2893cd7b224d3b262cd8ef299eb1a9467a8ec908613fb667b86cd1fd947fe2ee8e18a3fb0b9c35d51fb83920902802c4d9200a39640ca51f99cb23f028fbc6b10cee413a8fac225048d38c60b78e310d4a12dc35d4e719c0e14fc29d8e70a3e71ae415d82071b15420e0c18e591a9e400c39390829fab3f5435751f181fe391a8f7c6011bd641642eb8624a3db176c8d6509b8d763ce4828909a96f707d43578d0186421a725c9c2ed172634040b98b7b02ed39de19a8e76a35b354c8d65151a2a21ae28d3c6bb1af21ccc7f94d9f9b3e469c34f51eba3ce1a928f4c3790d49479e34e8e5d1f3d47966ac8f24a3bb33748ee51e39bae1aea8f0c1050245477e61086bea3bb367c0418faea3b7474c35851d993d243ac4f351d7827a114435451d5a3aa1ae28e9d1d30d71475614391d3842636328e8cd6f0982473e7748fb2a0431adc0f59020a39b1aa409e8fb4a397090c5d68e84a2c301a48b051c98856471e72c84511f6935be6b7869ca38b0af473f51c39aa646ca8e0c6b907da1a7c10a90671b1546fe6448d78a37b3ba475e51bb8d6238dc30f85fd1caa0cd435f50e3826e438a8dcc53f1e3d46de75591b5884a3f928d9c53f1b4546c682186aea35f176c31251ada08618928d5c2870d6146a610a8d8a9b9f1a7c6cf913a98871a742b983771f3d3db67b68c42a28b3db48a24c17981a305a7b5cf6b1b9d45167b58b1699b7336c45a4ccf999e45128d3c21f0d7135be1fc8d6f0d51334e1748cd29e1717dc7854c1198f230426edcddb0d5145c68b8869ca34b0c8434e505ba0b61a8a860d0c10d493bb677686a2a3470c5c34e50759aa641d266accd50d4540be846902ea3433fa4236842ea32b1a6c1ac91949cdf1ac434e86a306b642340568e6ea33f2ecc7d8519d97ca3ec28cdc63b0cd146663538161057a3aba737c69b067a39ba8cac3172329465e2a1862aa2f737148bd51958d360cf474051938c561ccc312519185823ec282cc5f720b13bee29f8efb0bee17d46f590d1209d39be2728e6ea30327c44f9918113d1463e35484510d2238ba8c6c6a908a21a54717518b8a7635ca626cf97189a3e52762d0e91d8a1ac28c4ced9158942f685e8dd8a30f1aec7188d54a30b07d4357518392123e4c485518193ce43ac65b4c11992e45bc6088fe4a2ff1a9472e8fe0a2fb427c64a4fd59faa1ca47cc517b94a2457a8bcc45b192d45de6a2915f14a245d66e28d4321ae282a8b9ce5d1fd5380e1138e02a0c7418c3524e03844640f46528c90975f2ebc701517187da0d647d34d738d62137c6b9516f98f2303464b50558d761a2482a516d8d3e37c470982191c7d2eae7fb8bab1f713d166998a131b8e294c5078dc514a23d145058d3f149e3d1c79f8ac51b5e3b626c9c8151026437c6c986a6a2d72b048b4cf6b1629451e34d8f7b00263d2a697cd2f228d457e5298f451ef2457a8b2d165139d459e1ad8c92a2cb13bc4e651638afe1a7284cc20504420912874d0e921321a6a8b0c05f1921457e5618db4a15b2244856888e97fb3e9c5fe8e52a2bb1a7472987191d55456e1438d8ca2b32b0c6e78ac11ed5455e20984151c6e35a2612cc251fe54556764888ea0870a1c8214eb986d23ae28a9c6910d75454610982871b19433667290cd1b55453624b849d22993ae61bd8eb920ed453e2d88240a29b1aec75b86a4a297125c24e86a5052a1aea752c2831d4945267d78c011c452f6e896869a9abb1aec35c82b91aba2f6c7d84d318a8e15141204ca185ae1ae276ac6b91df2362a869c2870d41346e354849520092f7e7e08bdf1f7d448e703853f0481443635180ad2219448689091231a3540c689091232061310e89091231886434c76a4f47a2463d1a7b9d1231ee536168698c431b0936c662190d31b613d9e62190d31ecd3d868698c431ec1)))) (q (q (ReplayFast.packedGroup 6 0x43c474d521f8d6214fc90f524f8bc617747fb5061a1a241827e7c6f51f9d49368d08e52a49712d42598f109a83350c6da8ac31e8e347e93a8d1f1a813c868ab8fd8a03b407479052499a7e33127b2c6a3015e36aa69dd06f0d393b2e35180a71d953cfe71a817f20013dce7bc9275231346246734d3d9a7a3dca7bacf751e7d339e6738f3e9b6b3dd46da525799ce36d26a0cd4124ad495692a8d3a99b7336c7b25259a4aa3d92667cccf116534ae66788b0a48f491c4584d239a4634aa7bbcf7724b135166a292489a87350c9254cbf997e493265eccbd249d34ee69d92509ecb3d949284d399a72494a7b1cf6324a5349e6938d2ea377186c8dd5113a2262c4281fd03f0d353e667cc86aea00b40147d94b93975a2e4a8e1c6972385346e68d86a8a59b4b3434e52e58af61a7291ed23d0d6d46e634991b8a3671a5c8d950879ade421a971ce5901e94b8672c80f29d573aac34e511da23a1ada5c6cb87171938b6716869ea5bf367c16952dd8bae17dc31252db86723e6a96cc8bb019622e296bc5971cb93bae35789e9219e49026e2c923115a3712603cc071dd54b5672c8dfca5a7069435e52d18bb2102c2155039a06e40e2967caa91c062aaa68dc3ed1a354b362bd8fa6997331548d34df99bf243a292dc9f921d627a269bcd3724b543d663c90f4a57b1ac495e90a09feb34fc6628f36a37f1aec31d91bf1fe9305e7c98e4b20c52fc67e48bf11ac137a66f48c971b03360476d50c78bba419474d4bfb8bba1a6c74d86250c0e18242fd8deb17f6431c60b8434a2e745cc8484dc79b8e49227b7cf6f249934d681b8c99254a498283fd08f1ff540e681c907e9daf372c76b924f1b6e34d492d89231f0a3dfc65c925913ba33647ac8f7113c23d6c93092171db63b445888b0f1f02181476e8c19a4763cf2835d06b18314b2e7df828517bd4b264ee89d713be27ec4fa927f93e249fa798cf310d353aae755871b1c2145ae1bc8eaaa24b33145089175a2ea44948b54df9995249a63f787f124d20da4649529189421362647c5dd1bf5441e4099107191d435e9528f3ca0671fbc3f8836f2065328e35d84ad1cfd4afe95f924c9b83370465190d7142541a635b857f20d13716461926e9a7f32ec8c089f71422282c8ba8d3f22d7492c92b916aa5774aec5089125249237149484c85990632146fc503986e640e2963c5930b2e324a962d0a7194e41ea6eace5d1ba94b0e5f58e52a5833e24930511f8d6e15cc88f52838d4e256c91d8f7f25054afe6df8f6ea56b4ad47bf4d81a252457a889cb0f20f617fc20491129e2702b478952b987ee4ae46c050b79a6a42dc8af52b199324ac2947d175196e492c892928e9ebb1a840568f5ca57b455c72b52af9a464aba95dcdc71a8a435c5074cfb8d5235bc67d92b98e4a40026e6c56f17d134966928d2ea4d749ac6e652b7915a4ad67c292b3918649bc49150ed858243b2958cd2325614ab69568ed0a5633b44957cdcd255b49747c052ab9a5e3494693882f2553437c64c52a79b8a492a952cd231b994a8e6b783f71f694a867689216a53f43c4753529d9cb2114475e52258d760af4912529b8c160be294ccf5124e13ae63f78eb90fe14a5e45d80c111714a0e79e8cb91dba49647c089dd1da24a0a85bd25b216e496294acde709563c42949cb5720254a46925928fa4ae45667bc8ed922b14a368048b971c014a2e65c925913ba4a02944d25b1a6a34dc46890971e794a1e8af8edaa50b324472381e904914a0e4fd92809e971a6c7a58f7b001a003c35e5281997627dc8c0927f942a49fa916d22d0d3536963528da5192549fe6519176a4fb1c9c8014c8f991e324a93dccaf192949e609c86a4a4ef391c17c52759a7e495a939cdcb24e33b5c927523b9176423c45c5121a24232ec8ec89f7247549be69a925aa4db372c7bf92659dae32e49279264a4d7326469152698fde0dec3f8526799724962932d25922bd498e6478812a4c336dc69a925b12463e147a88ed7249e457c92c8cb924bf3dfc7be895b1f02425c92ecf3d1db93fb67f6869a9ebb00e47df4f6d8a6a18aa90bccbb13ee460450791751416492c69f8f7924ae2b0c76c8ac12305444e6b4843498e331c463d8c4ca3072c747b54ec59d8a460c88992171ed9460676291809a5f444c6974f45a42e3d12890cec5242e44826c2cec52306444c6c24db1a306444c7628db09ecf460c8898f669ec3444c7b04f33a2263cca7a1d1131e8534f690b8d3c9a47444c6914cb59d8a32d26d9cec52306444c6d94cb79d8a32da7bad2171ee9345e8c191131a2d32ee7628cba99cf485c6734f5fa2263d7a6e4d183222637227b8cec51ee13b768c18edc99b333648c18f5c9a53460c66c8d28a4b7460c48952599d8a271292bd217149d336e66d88ca999f333c44f525599b62332929d183122949468c18916a49f3b144e3524d9d8a2722925d21714a1492690b8a52a48f333c44e52458a76177c3155243963a426a920c9f513ae48ee50a923aa47f35bc8338fb29b3b07cc6ce522983da48a2915c6251e463c2c216511da23a3c92647c815191e48aa91ec29104d63eea6d3c26d033e0a140598da69c2b00447f64b8d8d362e3470a4d9d833a3672640c1ab1a9140c68a58d5f0d4d457e90b89e113ba27ec5098dc71946457c8188a5123b232028aad1551121) (q (ReplayFast.packedGroup 6 0x3e9c35283d11daa1362908c6a120e61ae410a86a3242243ec35480970d3a36346c5915b0d621a2435d8edf015a036434d8ebd2462409276fc6b920e608543518d8b24221a846c686890d760af435390fb0d52025c87186a523e6456c3588e1f050a1a742ee8e071dbe3af48de82e9208e1abc85883210d363e5403080391d3213747e290cb1ab64bba76fc6b90d121aec15e8e1f1aa641cc2ee80971c0e08543518e5901b618ac8a086f9208e47d474a8e5f027a3f1481f90cb1dbe3e4c78c842d08da11a463f8fb71ffe32348b751419cb2025c10a86a30d5e42c4190869b1f2a10b40308e5b09ba35a46438fc522ba3e4c2349140a16f234c4528e8f248e49644958ed31b7e3dbc66c8f531ee223247b189271ed2372c93889e11eb61a846b890dd1e1a230c89490b6a07f0c5c34d8039207e023a8a0ce591aa6036c31590cb19123ffa87dc69524214b067b792c0a423381c35090730d72085435192110d52025c8848f1f239a3ed475e81371dd21a742ee86a519de43ec6c5915b0d76450435882e9057a411c35386af204a0c8434d8f9500c202b401c8e9909ba3f14865908f25dd484670386b9042a36346a98da29a8f3b6c767cf491d65404e0a38fc299873cd466190131d9e2d5a921d2431a8d426e84d8d469d673acc6a34f399e72351a90cce0304853e2e2fd86011e19446e2fd90fc99e311b48ae4ceb8afe17946774dcd9a5a350c7bc8ac31b9a460a94fc54108b21892838c45120e2413a716d073042207bc1204ce199c2092280ecd490d35338604b8d6f0d4633ec80086a71c9604146705053a11a02b4829869aa4f749ec8475073a0e61a8268bcdb11a2e27cc5088d40a573231c92a510d9132333a882c5111fb541ce35186b91bee41cc3498287050a0a0c35b86b10d321a3c39786a90d76441409e910d0d361a7495c8ef5172a3254148901d1f714ae635b8bab052640762f1911d1e4a407482f524193be372c7bf89f924e2499c6e089db248136566ca82cea20b082c15d8d8a97232e447f64d419a5a3502859c6a518d642ca839c6a320e61adc88291d70d421a8c35c90730d6e441409e86a90d3a4ae47168f3f02721a948008ef909421aec84f8fb11aa60a1c14282830d62325429f8291253d441688286a320e633ac34e8e2d223a3c94357901d19e144168828e5919d61a8488d86a30d7241cc35b8bcf1f160a141418c9508a2029c90c91cc9f17363410a86b8a20b1ae488d86a1042a178c6ff8d8c9ecb0a0c16082da99d741cc35b86a1221a1a6c88d85e319d63d9480e86fb0d3a44148ad86b09ecb33ac35c90730d423d945ca911b1e4a2f3c64a82831b1933ae10a86b8a5db0c842ef842aa23738b435190731fee40743508d3b223639642288e28a23741cc6d58ff70d3a1a8c83986b71bfa177c0fa86aea493371c9244e2d8d4641cc35b8e2d22361a72716c6a11ade1a8c35c90730d6e396471686b10d3a0fdc1f783f507d21aa409e910923a214fc976910d19d63e2c2f185d92422493c34d8d630d5e2eac18b81f31c26339402e8c91195a082c7558e4301b2035c16d8bbb1f513aae3588f930252391435291571d564b5c72b4e139b56355c06b8df11c26082c10c8eac9c5b39643508d6f0d461ae483986b704360a1c02082db1c3e1a741fb83ef0d5238b47d4813d2212019c02e8bbb247e32446b18bab1c2e178c2d78624a23735bc1fb91cc9e533c1c07f829b192207cc15b4f0783da3c1a5bcc4a921213b3635181371d9941be354813721c1438e87186a8a1fb1a9487e8c9697d72e8486c8eeaa2173a342185073a0e61aa404b910b0d42396483986a90bba1a7435186b90af62fac10a906f1f6a3af48e6910916f204dc7748fe922821a94320863b0d7605843538f290d6214fc88d869b1eba3a6405680391cb60a147e290cb0b323e4c6d08fff07a6488c6ad511b8d620c5c88d8e571f4e16cc62e8be89e531a847948ef1211a4932885d0730d52177434e86a30af62fac83792ed0d62442c869813d026e3fa4352846d1ca63bc435050d38bba1a8c7938dfd0d4141ce35c821520e6434c3585073a0e646ca869c6b921a6443a5f5c6a30d7235bc34e83ef17d61a6c35082151cb52fae34e83f70d5217742bd86a30d720fa41fa83ef1ade0c5c350910917d61ac429f91b925da3a9c9518ebd239a04dc7748fe90d4a190463e82151b1a46dc6728eab06ce46849638c8b8816322a8dbc6a5089a1ac435083170d4637c466e80dd1f8a3e4c8db842108163f94786837106ce4b1c90f51b78d4a11343588317085e468420a91b706ae2fa4963913899173c346458e5697d71a7435083ef1ade1a8c35c8e2d17d63964794811725452fae35c821b0bba1a742bd86a30d420a1c16d8e1f1ade0fbc7168ce5062e3aac0208fa907ee1aa488483e907ea42849688dfd1d36189460f8eff17d63fec29b86bf029e1a9c1dc92f1027a04dc7f492530d494bc635191d11c864bbe7c98ffea5db14fc975d1090c494ba66aa918197aa3f42878d09f21e1446e2c985971cba446a6e6cac11a3e3b6288dc69d2236373265dccbb23014b9e76d8caf20f5358e88e8fb91ac61aba6e6ceab1b9a394a814d0291d7d44e6358853f22714b6e35892bd062a4b6a697c6af13d2433c65b8d2ca45348a435b52538d3a3394030869b062e42842368eaaa4a3) (ReplayFast.packedGroup 6 0x1ae410a8d8d2352331c34e90671796178c030869b19ca37ec18b840b08123e9c3509015227a41d46f58c5b04912f2e3518cc70d3a46a497586b920ce11445e58d3b202a3eec77a86910d753bd635192eb0d6e47cc1498ef4979746a43518cc70d3a1ae483392eb0d6e34ec80a8ec11fee1a9409e8ef92001331e6638bcb0d41331e97586b70d461ae46d588a520da1a94747924720e6331c402869d1d2e34748d48ef912663f145c786e91b1a2f745aa8097132635bc5a18abb1236336435088d323aa49643588a1b1256475c76990011ea61a447b886bb1d6636bc15e8f490d4e256c9558dbf11323dbc45688c91ec6249c7b48dcb24e227847ad90eb17322f0c18b8d7719f12f0e8398cc7012e264c35c91a90d464bac35b86a120da1a9477c8d6f1b56475c80086910d760af44ad89331236234c4528e8f100a1a7474b8d1d0d4e4aac44c88ad1f8a2aec3748d8d17ba2e3c8ea86b1143636bc5aa8b431d663d24923925912563b4c6df8f6f11923d8c4938f691b9649c466c8f531ee227847ad90eb172e22e4461926f12463e147bf926717322f0c58e8bc50bc6025478d91130d3600e474c8fed19ee2fcc1398d131a2a03e40178b8125c1444e216841708163c348898d80a1d71aec58e8bc50bc6354c64a90a719622f441358bcd1db61abc4f3832125da410c8758f23085a18ac6e0917b0826105463384dd18e23e5c61786151a0e406430c4b8f971e1a845e5c6a325d61adc66386e91b1a2f2c84691a917ba1ae434e80971ade02b4053869b192a11445ca83170272470435286af1df207d491e915320012e3e35092eb0d6e1a8c35c88a520da1a94747924720e6331c402869d1d2e34748d48ef912663f147c986e91b1a2f745aa8097132635bc5a18abb123633648ea8285163a1ac450d84512006400434886bb1d6636bc8f982bd1e921a9c4ad88d3092a4aac7ac9259105e22647b8892b115a3b4c4648dbf1ec63dbc4938f691b9649c44f08f5b171e3eec6b3829305220b7475f8c95161e0ddc0848edb192232a472e91071a692e3e97586b7202a07d46ac86af171e177c29d8fa120be35da8e0c5df1e35331e8d492eb0d6e41cc3518cc70d4a1ae410a8ef91b1a354c5ee8451172a04f434e91c12002400c34886bb23e60af435086a723aa12543588df11cb639c466e80dd0d363a7c18b905d203e35649088fa3209a13a42f181bd189a3e525cac6b71b562e548c2908d1796325478d8b7b18b33fdc5e78f24998f1a8483686a325d61adc09c8451230a331a626cc4d18b1472e83991cb048146162ef9185249d484634e836706ae3842820c241048e381c72390410d754bae2ee92eaa2d32b048b452eba5d639648399211202a1ae410a86a32212353470f92370d761a2422886a91c52025c09b82471d7a1a947168ee91e0148de90886a322121a742bf86af00ce41cc02e92eb0d72085491b809708a21aa26a6c6b9042a362a884d2eb1cb241cc90890150d72085435191090d5238a404b91d7026e1a741238ebd0d4a15fc2bb91fb1dd21abc3588d4d1c3e0ba435d86890c763c5c79691a70c0217ec2d38e03207a39748498fa317fe418c6088425033a301a6a6c6b9042a362a884c45125d71a8c97580610d36442434e80970d521ae46a68cfb0d4e38ec15e86bb0d42338683891d50d6138ee8399109012e1aa49088d6f1a9a400471a8cfb25d601e43518067202a1ae410a8e3b19c23802975d1090d3a025c3548d6f0d461ae46a6900125d63be4352906d1bfa1a82975c6b9042a362a884d0732422405435c82150d4609041238e072212397c35d868925d544264529109132a3a848399211202a1ae410a82411c0e091c3518abb12362c7481f869d0afe47ec35786b114364bac5aa86570d12196c74a86bb1d662d0409b8daf05ca0af47a486a51266201458786a712b63a3c74b8edb1a3a4aac44c88ad23ea3e8c824819d0d360c5c8508417216d47d635c90732422405410a82411c0e4bac34486bb206a229475086a30d7241cc10a9211202a40fc1208e070d3a4bac74a81370d4a3a3c40286890d760af43538e971a3a4aac44c88ad16aa196c5a08eb31e9237dc6a986570d4237f414291f4a07f1ae410a8d8aa3eb329435186b9221241cc9089015042a090470386250d121aec87189330d4a47d412382211b5e18ac75091fb14361ac42bf86af0ae62c744ca8abb12361a8481f842b085a31fc6458cdd01b600e462c8ebd0d3631ec0b0911312b642dc76d4c8b994a1ac46f8808f1af6322c5c65109a0e6484480a86b9042a0904703910922813a868399211202a1ae410a86a90482381c8a08d531b1938ee34a90751c75450634a8da2998f1a8c84680ad198e10aa91ccd59056d33a635d82a1044a3f32716c6a30446089c77a512799260d6c89352118d72085435186a1242235bc04b869d0d5235348298d3b08a241b48008ed50d49484690886a120e61ae410a86a3048a36346c585dd1c5a1aa467480d9239a3ed475e813705d21a946e986ba99d338b435486a10d7241cc10a86a31b1a17749088ce9048a362c5db8ef522b61ac48368dab1f8a1a9409e869d1ba61aec17482bd1d7a036c0478b8f24721abc29d91409c5b1a8435c9073042a1a8c6c685dd242233a41228d8b176e3bd434a8451235a1abc716869d20a6419c836903f1d42))) (q (q (ReplayFast.packedGroup 6 0x462462d869f07da49f46a79003198e1aec71a8ef90d4e1a846d3909f21b63d9434a923d1929436e353913f00be04147e2513f841e081c35d8e47244a324290acd9d0d3a470418b869b16f6462462d869f07da114493e8d4f0d761a548f98f25242a0a4c3539161057a048c6c58105227d367634e91c106421abc35c8451231204f462d869f24360c5c34d8313063a2dec1f686a123aa369c35891851bde367486d8ddf1f7e36347fd8e5117ca420c6cf820f1f5e0cd469084d9209e419c604902d0d4a39dc7c690310c1a1aec67a91f1200d436e62d869f0d3a0fb48c4813d24361a848ea86b11bde1ae48e083210d5e461418b869b1b4e11441898b7b0506436c6cf8207041e3ebc78d8d218d221a5435d8f2505260a448b08c911a42325278dcd530d3a316c34f83ed09b23c6c89e50db8d721a841418d532382367462d869f0d3a0fb48c4813d243647543588def06421abc8c283170d36369c22890b706260c745bd8d8b21b6136431290671cc238d481685350d4a379481886a701f633d286dcd8b0d361a4434a86990d763c947fb91f305260b7c8b08249037a3e726cecc5b0d3e1a741f69189027a486c35091d50d6237bc35c83210d5e461418b869b1b4e11445bd8cdd23ba3ebc6c68d8b0b2a166c6a9828301aa398434886950d763c9475b91f305260a443529161192a479c0918d9d0212436a730c69d06260c7462d869f07da136431290671c6a302481685350d4a379478886a7075e398278dc6251842302429a8e769d17178c7458c270c4947068e0813d1e353b0690d905d1e49311e34e8c5b0d3e0fb48a584970d4a04e490d905d056d470662d869d0d3e0fb48e086b1188e1144350927d1a9e400c35c86bb0d2a38d476085df230a1abc09c81f51b4e48f4352849725b63be4659917c9d83114421551c188a247042f1842aa383114434e8c5b0d3e0fb48e08f1d216a3b0480186a50d723be41098d8a9d3315c41bb915ca3131a7462d869f07da423435080ad0d360c5c62391510d61311e34f869d0d360d6419e908b188e37ba78dd1851e3542d609e8ff698030f1c7088fa7187e3002623ce111f4e311c600cc51180135069538d2d1a8249d455d8f47216a4622889c6d31aad33e662d869e9aef0d646ee4bc39b3e422a875cf7f24be257495492a4977312545c786a6a01739642154fcf9f9e402a5d7ce351c8e1aec2508e4b093a2ebc5dc8e009ee7283c9538d45141642bc7b9508b8d3e0cf48454c3b86423c8a61bc69f186e30ec1aa913aa24f0d9c1bb91269f37113c18f853d06763e6a92dc9e124b5434622892db211a43447918c5b0d3e1a741f692aa9f77486c7dd52ab9b3633947ddd24f202a3e9a868c45125b6316c34f869d07da34ec34d86a30d42423483090d1195e366c7708ce500d23e9c7878fbb092a1a9c35186b91c86040c34e90151b3601a46728ee118b61a7c1f68b8f192a44cc6488bdd840e36f2899c2991e0e44cc7924b8f8d720a0c1608dde9e0f09ac78350db8cb61a4479290db0d753eee80a83ed09b2472c32d86bb1e4a436e8f990da9a774b442049060a5b711448624c53a3161ac2960cf71258140f681e8d6b048d312e6258c531f4935b67798d6d18963e7a6d1cd531b4542de18b802d0d3539b624b909ca42f40dc90b4bd797ae352285fcedd24ce249485f527da4fa353a8e2ce1f23893bd68539168a4d7201434e8f851f0624d476e8e9724d63cf28d7c53b235d45de66d8d291eb23dc44958ed31b7e3dbc7c48cc91a4a44344638f63124e3da46e5927113c227e46e0889914361ac4402869d13b627d450a8dc722ee495c4f88ac313ae3de493392a71efe283c7c29037124649a49378c991cbf230c95288ae982b413c21886250c02305482c5031853640c27c5ce3502c2400a8e5c691252145a658e8abb0d5e27a471389f513ae283c4f892a7141649d47a38ac31eea490c76d8daf1e923b648b45067a0ce3be426c51ad8bbe46b2825c10d02b94ade44c92b6a1af3e147c189351dba3a3c86b52af8d4a41dc1bf50ad833a3a4265accdb12563b4c6df8d2b118e3d8c4938f691b9632fc66c8f59196a49c44f08f5b1a4622b4461926f12463e147bf926713ba457c4fd928122523b4485692aea0bb40545bd8fa69bef329c6f551a9815202cc64a4e8588463f82820c5e31c0e18925e5cbcb0d3941ce92b8a0f15864a9c7bc51c183ea2dec8e086ae97973e7c38a8e10a5d7105418890c29d273a4c6484c5b8d46316c02e92eb0d6e2f2c3549073012e473472c813d230a410474291a91bee417483a8e070c561ccc35d91f320953a1682092eb0d6e1a8c5e586a9012e04f48c28c5b00c21a6c34e831700ba473472c82091d0a35648108f2523961a941498e071d621aec7c5862aa083354c6fb4c5b8d421a8c97586b717961aa409e8dab012e473406c8df69b07360c8304cc7892e400a5e5cbcb0d464bac35b90730d7208546c68bc51aa646a4663869d20ce387c5aa85e300c21a6c033805d215e33945a18abb1236114462d88a51bf60c5c205840921423e9c70886a1202a31448ea9041163a1ac450d809700f20204348907b1326204c41786bb1d66332469291f31cbe3bd415e8f491cda0924792895b1db6348c7038139115a18ac35289331dfe31fc787846506d63ffc85b92db1882300262dc6a320e6) (ReplayFast.packedGroup 6 0x2fbe35b86a10d72316c34f8bef092a1a9c34a82bd08a241b487886aea0db1ae48d68fb0a1e31a8435c8c5b0d3e2fbc24a86a7057a1a741f686b70d2a114479f909f0bba2294829895d12362d54469882d100a2d04878906d1f8a1a9449981051d2e3a3c8d989931c5e12847598f490d722c7415e90971aca3ec41428dff214e2aec76d8daf041e364a8d9c4510bba1a5435c81892416368c6ff8e071ccd43c635086b918b61a7c5f784950d4e0af434e83ed0d6e1a542288f3f213e177408a8e0121e246cc0c4920b1aca368c6ff8e0d1c0e39928d9cce508a21adc2ee86950d721a7462d869f07da38bc2508f0f062e1a6c8d98e491f623f441428f2aa3671ae489e8fb0a1e31a8435c8c5b0d3e2fbc24a86a7057a1a741f686b70d2a114479f81151c02177435281371c5e1ae435382bd1aca3ec47068285227a0a8c33e90f097df1ae435b869517de1a9c15e86a10d3a414c62d869f07da35947d88d9f0dfe354c3588da30bba114474d92b12366381c29d8d9109b21abc0c48c2117f2399c6728e7497df316c34f869d08a239b45f78d90a2cf0d548b352b188a245046138e9aa03b2f646a44d659aca1ae2748c19d03de3a42948c68d25212ee69678d929bdb084c6f64e6d8d3a316c34f83ed092a39b2876d0ed0d4d37d635882131be9462634e8c5b0d3e0fb48c486a117724754358901d2562423405680a7015e1a6c64a8359067a41746ee923d0d5d4ac662d869f231212544ae891b19b2234c35086a7212e336c4958f41203a132c4c98f710d322aec35c8b55105a201434e92b119ca0f146c38ecb102a1a9449988a519923a5c7478ed3248e349464c88991b7e231c95288ad1ede3d8c6db8f3d124e49bc76e8f6912463e046e58f851da249c47bf89e124b6499c7ad89dd0d221a5435d8eb3168636bc15e8f492502377c5e5cb1d1db60a14853523d8d221a5491e86baa563316c34f9189092a1a9c350901d0d322aec2658993098a1ae48ea8a1b1772425c5aa895d1236234c34e83ed105a20149588285163a1a4434a86bb1d662d0c6eb82bd1e92362c10790e91a3a34945e586af03ea48f47e78c9524ce427c7bf816d0d4a24cc4528e8f256d2f2e62d869f25621a741f68bcb23121a8462d869f0d724754358853b092a1a9c80e86910d760af46c58d9f1aa612e42628bb90d3a0fb475d92450bbe0c847cd86a5085a0dac1b8841308ca11b48dd8ccb09ba33327e7c8051a3a34946d786a7212e257448d869d03ea48f46af8c95213e040c765816d1f9e1a944998e0d114a433c9148d2b13ae178c4638f63124e3da46e5927113ba27dc7588bcb03760de46cc4eb199b624ac7698dbf1ede347469288a51a56231c7b189271ed2372c938925b142a371c74789e91b2627c476d8a11258a4a9c7588f79245a2b0c6688f6b254a2b0479e8ed91dba49d47c08ed11a5d4ac662d869f23121254353901d0d723ec415e86910d75364e68e8d251a56231c7b189271ed2372c9388899115a230c93789231f0a3dfc93389dd19b624ac7698dbf1ede33647a08f7113c23d6c92d8dc11dd64a046c992b09dab30d481b92cf22bd4076228901c9aef42340568d770d35407680e8ed523121a8462d869f17721254353869d07da3aec35284a11c5e04f48988f15015a37f482e869b0bc644b432e8ff69d771a7409c8e3920b63c540578dfd192a41742f18ebaa03b3b5462d869f23121ae424a86a70d421aec15e8d8b1bbe114480e8e2f1c6a44fc7008eaf174238340698fc4a03b466406991309dab316c34f91890d721254353810501f61a9476a901d0d760af46c5913f08a20584717501d98b61a7c8c484950d4e041407d86a51daa407409e918ea03b316c34f9189092a1a9c08186a117721a741f68f1520ba407415b8f251c421abc13690c8a03b316c34f91890d421254353810501f61a9476a81031f261ae45dc8d671c8a105c206901d192a32bc1428c971f62445415e85fb1ce5407662d869f2312125435380fb0d4a1a747c986a1020a3b546b38e45081a0fb478a905d23aa1ac45e7913317b23fdc80e8e591c5e17740c590531df641c46dd8dab22c21a6a80ed1890d42316c34f869d1e2a0fb482e8ff71c42125435391d50d6211448c29053202641d4838901ca4730a446eb92389dab1ae471a84a1227e3b52809d0131f612f0e15c82831bbd478672491e11c8d462635091890d3a316c34f83ed08a247543588bc30d221a5490a900321161a9c8a584970d4a04e4760508b9c6a1aec8f986b923121a7462d869f07da0af46c58d9f227e422c5d081050d36458486d8123092e49e290acbc30d221aec8f9869523aa1ac4228921523121a7462d869f07da04f48eb905d1d6e45343538f8b1b39453635286910d761a5479282931fee1a7462d869f07da37bc1d883a7229a38447d38c011cba38ac8458ca90d5e1a6c13690d1196634828a6c70f0d3647068b08daa97874754358845123121a7462d869f07da364426c813d23ae38d48c2905d1bde30245e191c10d4e452c24c914d188e0ec41d58d5d1c42343c3578f1104d609b429a8e8b209e325496e85f50c06440a8e0c4871b392f0e09e8e4b1c85367635c86bb1b3a0af434d8bc31bc1367635c86bb057a436c6f051d7827a486a90ac6b9242a475c6ce921502721a9434e91c1062e1a6c19086af16f6)) (q (ReplayFast.packedGroup 6 0x1a6c38791709a171a7c034916119561a747278e6d1f4e3e7c8028def0626127424d83a71a164abc80b8648a3871adc34a85dd202a3fa46b38695211a3c9c72190cd17162e947278e21200a1abc24e8ee503d23242772cee50d71467e35c8d87233e470a8f6d1890d4547de7e7908d1cb247dc8f686bb0d221a8c8988e4b1c9e13628f6c6b9057a47dc7e7908d0316061c72c920b1aa60a1c35891ed0d46316c8988de1219a1a7c0828d9f2356314c6e88faf0d5e133482551ed8d72482c06d80d1057a47dc84681830316061c72c91ed1b161a6c35c8c850d223b8489f4c858d361ae415e908d235a3214357911d052645b45c6904b1bfe0fcc2148fbaa097399c8c29074971b2e3482551ed857a1a5472c91ed01a2036c6d18d870d5e381c7338b8d02ba2e465c58b90a3ef39640c3818b0d6e177484691f70d763c2478b8cd50d493c263518695211a3c228fbce59030e062c0c18fcf23ee1adc34a86b9211a0af48368e1d256e38e46d5920b1aca1a940688e0d239e402270ec6b9057a1adc34a85dd1c16387480a8cfd19224b946dc4cfd98b61a7c35181050d3a33f41f68b85170e40148e78e00a3ef1adc34a91f724a31ae435d82bd1dda482c7528d53050a0a8492851f78d461adc34a86b9211a47dc784cf09256d47de35b86950bba382c70c869d1c9e47ec8fb90049f9f1a846bc86a70d72132425d84cb211a060c0c581871cb21a8c7e786b72262366c5c780fb020a040c3528c851ce22e9c66f91151f620b0c6488bab0bc6469486acf0721a939c68468d8d22b6354c3588e710c4a10a495551a58d5e07ac35b8f25234a34c473e90d11906189266fce59235a03441688ea50d5e40247838e0c990b1adc35c920b235a3a94357829122393f3e3508d790d4e12ec265818b030e39647e792b78bba1a8c35c908d18f238e46d58e430d4a2e2c95b86bb190a337a7e7c6a10d4e177435186b9211a38e46d58e4317163e4c7e792b7a41637fc8f68da30d5e381c7334fcf8d4a177435d8f170c763f8c21190d1190b17ec6428e9a9b0f1a4c2ee8dfe9d0b3a147084d89911e362444850b393ba3cfa8e7c497239d37a63588a1b1bd13ca609c8f28a4c730d493150c5871e1a72682c69b0d5e06846824eb19d2e3ac292ad2a924a92fee3448bfa9e5309ac79450c78d12431a5f5cb9f17d545b68b6869e9a7734ec86250f7a1ee1a8a965d2cb0d4142d685a86b69dcb3b9435d4ded9bda1ae278bcf170d6d33ae67586b698cb319485952339a5648ca600c3c11801482e90586b8a4c730e4931523d842a448a6eece8f2219435e774849d1f7949ee065927a9e1f10ac8668f0e9f531ac450d903724a9360e7038242a4c7498c851869e9a4f34746928d271b0620ba960cf4f258138fe1b8836b1ced408e66e8fc09cbf3da47ab893512463a3c72f926ea2db45b403190231c7e082c7d450c3862e430a8ffc6b70c7647fa6e2cd231b8a435a6c1d0a319314b4618b92d11b0546ce0f6826d056d43c635b8ff71dda435290bc6b11436485a60ace65192133c6678842c98231a8c7248daaa0e31a6c20584e7232939d6351805f1ce9456634f8c6118be3eb419983371f19347e3548165026e3ef261dc5df1875350e6968d431a3e456293dc0c124f5338e79f928124fe3b447c08edd1e7a22ec45c80c9017a39aa8aacd6f012e44b434f4c33986a30cc34e91671f4d35e624a8cf898c73b446e490df12b9393e34e8c5b1c9d31866308c631af13ae609c8beea1db46ac8764ce1882a3f8a876ccdd1f7d350674788a51b254b6696c86a0a3ff47fc35b50a3902a428c4095265a4fe3b6a954cd1d1a4a226445688c31b6e425c95292a90d4d4ace6e58f5112b63e1484b92b2a4ff277c4eb89f924fd49569238d1d1a4a226445688c924aa24ac7698d39124e3da47a78f6f24de248c7c28f5121d6499268bd2471a3a349444c88ad119249544958ed3118634e44938f691e9e3dbc93789231f0a3d44938925b13ba3cfc50a8dc719b23d4c7b88f891b823cc468b88131b9236c465d8a111a813cfe4fb89f523b2275a967cdaf259e1aea68dcb5524854a466cf8e1f1b153b961108ee4a5173e4c7214ce999d2458287bcc9122c2042487b52ad8d4e257484b92ac9efb3b447be928aa0db1ae41078d64a38736348ad91c30d612fbe35b8bef0d761144350869d18b61a7c1f6868d20da37f49488e2f0d72392c7e28ce51c421abc68d912d1fd21a6c33b913d209e37d635881c91be9346e34e86b717de1aec346845125221ae44028c5b0d3e20b445286a111a641b44c983ed1a3625747178e4b1e7e43b4353909709421a9449a8dfd1f8a33947108b551682490c48d868d23aa3384358869b209e01a42fd8eb922aa32bc67152918d3a1adc5f786bb0d1a1144350906d223e37f462d869f07da3cfc0c481370d4a4a4431d84a119d633bc24a8e190d5e40542bd85770d7236ec8fd86b120e2413c34d860720ca17ec3048601071e0e3460b906318223f1460a91611c0e453c7419089234e3c4470f8c9f07463802836c5dd0d6d3ae62bd857715763ae45dc4d1b893a346a8c3c6b9050a3ec268bcd1d1a4a34ac4638f63124e3da46e59271113222b4461926f12463e147bf926713ba27d466d892b1da636fc7b78cd91eb23dc44f08f5b24b6370479883a9102a345a8c0d181230d) (ReplayFast.packedGroup 6 0x458e757901520021aa405780a7171e3254685813d1ade025c8b186af04d60adc14d82910d4a4234056869b25d61a7c32a86890d3a3c5418b85772186384472e846906d647548ac85950d613abe7578c5b0d3d3abe05690010d521ae4757918d201e38c40af86a518b633ac34491ff0bba18ec7f48c41211a02b434d92eb0d3a3c546fe8317223e11548e48d6f23aa484470886b1208a35ec1b5901299d71a248ff85dd0c763fa462090150d36423408b817d0d3a47ec18b8ceb218615ec35892350d5e105c82c9071232a35a46f584e9237e3bf46d69218a01f463475786890bba02b434d908d20021aa4807813718b61a743528dfd062e0d6488f90c323fe374c31d92eb08aa4a746208d6f242238448ea904508d20dac35885952027317c8448f8ca01f177480086a91dde37f434e518da31a403a757c6bb231a403e35c82bd015a1a6c80086a92416359406c80d32356367c8078ebd012e044c6b7869d1d5e0d64897518d9c6205848c64e2f9c72390c7c98fe2975f1ae415e8fb0a00340045d78c5b0e3e38bc35c91890d6e2fbc77690131aa60a141438ea50d621a7478a90531c72390c6d586a5020a3e4c22885dd1b464ac4797929f24ee0c5c34d8ce9182e0e346774ce98d721aec15e8dd71e5633a293bc6a518861a7435c8fa71c2215dc1b8836b06ce35ec8448e8d23be1afc7c68fe3231a183c35d8d6720da058415e9276a0272fbc35b901320a61a72809d0131c852ebe34a91890d6d38d67768ea4a003316c34f4e2f9c5e316c34f4e2f8e3e38bc8c48bef0d6e1a7480086a520a638e2800cbef0d3a1adc7e78e590d721a548008e3509423be435d90531c8604148368fb1175e46047524bdb9d7203ec71c8d570da62f6a717ce2f23121ada717c6951f9e35e438f8e590d7238bc35d900109421a9475c905a9c5f0af484f8e311c5d47ce4578e8f2549456e8ad86b09c8304ec88e50cd9c4243347205035a06a3c9c09e86a2a06b1aec14886b90d760af46794d0b8d76342c353816105221ae415e903519e63c9a81ac13d0d45342e62d8d0b0d421a7c38e903523a61ac281ac6bb0d4604f414890351f72447479285e30d5e405429d90b10d363b848f950358d721aec3518ddf057644549058d8d027a0a44658903520b21cb491c85e3055a2f341358bd118261a6c0568d9b1aea3042609c6af22c642c2608c6a3027a1aec77080ad182232448989007210a363c7c981651ffe1a743528c1306f2429291cc6a3027a0a4415b9015247207d477086af0d3a1a6c2ed905ea06b1ae4351813d0d760a4481a81650d4a35cc15b8d9f0d72084c91c81f51dc21abc8c5869a9ae7367c351813d05220ab41358bd10d5e14ec109820f1ae61a6c77080ad1922366c6c78ce50d3a0c842bf916aa06b1aec1488f27046208dc8038bcd056d342e62d86a10d720a1c35886bb05221a7c351813d1a160adc79285e3179a09ac357853b206a366c056869b22c642c281ac6b9050e1ac4351813d1e4a1abc81a869b204a1a7281acce50d463c9435d8ee1015a01a4608869d1c423f346b783ef05a240d2685c6a3027a1a8435d8d0b01b244c46cd8b8b23e747cc6ac4d0ba02a1ae434f86a30e3a1a8414386b11af20a4468f8fb50d4a35bc6858fb9223a178c357853b21621a6c0568d9b19ca34047d34d0b9ade1ae434f82870d620ab468590c523561a6c77092389a1740543518d9b015a44b434d50c59ade405434f8ce51f5a16542cd91e6a29f462435d8165026e3eca7beccdb1992349464c8d23199e231c7b1892d1e6622bc461926f12523d546df8f6f1a523d047b88f3d1dba24947ab8dcb24e227847ad925b1b8a3df47b3cf331e7a3b747c08f6718c73a3c49a4dcd9b5e2aec6e64cd199a24a9479e8edd1f02318a90ecfa7243a38426a8c16901263c9a74cce990d393c9e7938194a08b1a746219044a47b0c4c7c65141894a129c22882870d62354c35b91411e5e4ac42ee86771fd23864863923d1ade354434f869d240e3c547888def17f20e946bd523da02a1294228923d229e431434f869d07da2fe274ace951b1549466b78fa6a3ef17748c286b69e4f3ecc7e7cfcf0d2a1adc8c486a2a3db4ac46f24f1d9e163c7a813ce1f204d3f3e7e781830316061c72c86a31e3a462435b4f1d8d461a7435085dd1e3a323c82984310d3647b46728f26a3db1a7435090530d7247b480a857b071a47dc3538dab1c8636ec71c8c1724a245828f6c6a10d3a414c2ee8c5b1c9e3e7c7938e4323da1ac4827918918fe3fa46b3846d0d4a38e43538d791a1640147258ee4a3db475435051f78d3a47ec2bb90810d614b0e34e86bf1e224b0c2194c1581fa1a927e7cfcf0d41477e61391dea133426460a4fcf9cb2061c0c581831f9e47dc8f686b70d2a1774353908d238631f429f92dd24561c3c34d8d7d18da1a8c62d92e5219a3fa4793919f1a1535f635b86950bba35f49728fe898fb475435851c38d6e1a542ee908d2386382c63e8ce51b5531f68ea86b10d4e1a742bb9080a3871adc34a85dd23aa1ac435391c31b761ae463e8fe9188243d2840cc5b0d3a393c2b99080a1eb42343518c5b1c8636ac8668b8b21ea1a6c8b08cab1c9e420287ad04f0e1e43d491586bb1c0e34c473386ae98fb1a542ee91d50d62413c6dd86a7211a192c63e86a318b63c9c866869f1a16))))) (q (q (q (ReplayFast.packedGroup 6 0x181c9274e0f9c1e4004354813d0d72458c0b086bb1d5e44c47768dbd027e47346ef8e591aa63a948c28ced23263c1c8d84e0fa0021aa409e86b922c63abc70791311dda04fc7528ddea49f38fc7d64bdd97ba1ae2707d01520021aa409e869d22c63abc62c857f0d5e3c1c7218ced8d72041409f8de1041e081c64851638d3a3abc80086a90d72458c676813d1f663bbc6b78e0f202a493c6cd8ce5171e342c8998c590cb64544358904f0bf64b4434d8bdd22c12e3e8008995212e458c74786b90d521a744529247257233b4707891b12563abc66a89331da6231c4028e9718b620b434f92a91a72249c7b48f4f1ede34a47a98f712262041409e8eed1b363ecc6b78b1d1dde2e3c5aa8c951d4a32bc6ef8baf1aea05340a586bb1e7225744098dcb193249c495289e125123d6c4918f851efe499c60686af0af215fc61d832115762d0c8309151215e3d246358de8981b3bb464a8caf202a493c34e8da721e21a6c647865b0caa0c5c8508c0d1e1e409a707d0010d5233b409e8fb31d5e36f66b78b8f20021aa409e86b90d3a316c8988d9b1dda1a7c0828ce5225a3e9c34d832100d21abc6d38c951e0e32441038dbc99db425c8b18e8f20021ae4354869d114a491c95c8d29118e3a5c4028eaf132a2d5435b8b410bba33b455d8e0f202a15fc2b985770d5e27a46938899115a230c69c892d1aca1aec78b91d51236316c66a89270d3e20b44998f551ed23d4c7a78f711ede3e2476a820f1b1a490c6a990ad0d36488446990571f52324a910c69d062e484491090c69dab1ae480086a90d3a458c5a08ced15761adc707857f0ae615dc6b286bb132a425c74788a5248e4ae446388051d2e349c44c88ad118634e4496891b124e3d547578cd512663da47a78f6f13d234a47a98f711f12316c416869f21463264952928912463e147a892711e6e499c74982c323aa286c92d8dc113ba1ac45aa8f391e924b3c73a8c911dd6490a73ad2cf212e229492392b9118e20146938899115a230c69c892d1236249c7aa8f691e9e3dbc62d882d0d3e428c64c92a52512248c7c28f5124e2496c8598a151b8e27748288ca5020a39d46498fc5206e3b545c48cc11a22234c6688d3e9d27496c6e089dd23aa286c35886bb16aa1ae46508207041e490c9678ed51dd63a4a6b2c6b91d5e0af48368d65230e33e48c386b90d3a458c67690010d52359410a869f1b3e482c6a982bd1bda1ac48368e0f15761adc2ee8b41114a3abc4ca8b551d8e44f475992e91fa23d247528103213e120423e891b19aa3b2c7228ebf19ca104c1c5912f233238fc72c860d1ed944f68c39001132a425c8b18e8f0d721aa434e88a5248e4ae446388050d6e383c2b98e970aee349c44c88ad118634e44968d2919da359410a882d0d3e428c64c92a5251224a47aa8f531ee2367c9058d531bae0af46f68a1b0d6241b42bf89e9202a17745a08eaf16aa1a2478b891b19aa248c4998f571f0a3d3c7a88f6f24e23e2492d8dc11e6e499c89e8ea51d96427c672848108fa3a74831912f071a33748fc90c6a27b41446a989e90d5e389c4ed89f5142a371c8b490371926329464882a105f2182c89e8efd1cb23b0c6af4f3791a6497a6afc6af0d3a32941aa83671922384415081ab216e0be45e68ff8a30f40044ca909722c63a3c35c869d114a491c95c88c7100a1adc70785731d2e15dc6938899115a230c69c892d1a5233b46b28215105a1a7c8518c99254a4a244948f551ea63dc479e8b1d057a461c9058ded14361ac46d7857f13d21abc55d8b4116aa02fc6af80d1214e389c7828ebd1d86234c7c3893304623b747b48ec725d224947a78f851ede3d444ef891b24e227e487589db1b82499c4fa89d724fe28544f88edb1b8e28447a491692526280c5008e33206e3cdc28191671cba324c6628e1122ea492c65b8ef72559466634e857f13d2425c74792472572231c40285731d2e15dc6938899115a230c69c892d1a52249c7aa8f531ee220b434f90a319324a9494489231eae3d3c7b78f8912663e147a8927124b6370435c82bd1bda286c3588daf23321204241847d11a63f048758cdd24ce42cc4ee8a151b8e44847238ec71d7e3bdc1c38d7b225d448634f86b10d3a32948908d7b228e0d647d651218d3e1ac46528d7b105a286c35c82bd100a1a7471e848311a63f046688cdd22423eb490b91669c1f1ae434e86b70bba458c6e986bb057a40043548eaf241635948c38d9f042a383c6a58e0d1ade33cc1188fd117aa357c7528ecb1dda427c6728185204644ba706ceaf20021aa466a86b919da1aec6b282150d3e367c9058d53057a37b483686b70bba3af494e80d119f235547e88bd51d4a329c0818ecb213e0574240847d1c1a3afc7f18ce1175238141b584130c56332c63b8dd899f3089472381051f8a38340ae4e0f8d72458c35b85dd1ba61aec8008d65042a1a7c905906d057a3abc6b38ec719e6391c75e929d020a034406d8cf11c1e0572676c6b70bba1ae4349857b19da3fa435d8d67057a482c6c38cf32539458e80086a90d4a3354757c0a7015e40043548eaf0d6e04f45c78c9522c6405462c51639d5e1adc80086a9027a02b434d908d22c6316c34f51638d3a0c5c8968d6f23ee4722757c0ad0d363abc6b79163225a33e2757ceaf20021aa409e85dd015a1a6c84691a32391) (q (ReplayFast.packedGroup 6 0x47a271fce3f23d146ae8d591e8986730cc8f45071a0e247a272fce6b1cbd3ea68f48e6b1f51449e89391e8a2cf459c8f44cd799ae47a262dcc5b186d2ee68f48e6b17713ac68f48e6b1d61345e7358d1723d149568f48e6b24a943ae8f48e6b21d54aa68f48e6b255135b66b691e89aef35dc8f44d93a3d239ac6c950a3a14647a2935ce6b24d532d67358cb4a2ef39ac8bb52a59cd64a92691ce6b1a4534967358d249cef39dc8f44ec998b63b228eed1dd23d139be73791e89d8b39ac7625195a32a47a26e7cc5b1b9d45768ae91e8a277316c89d512da25a47a2754d12d23d144be62d912ea1bf437c8f4508998b642226c2ce6b1b0936c67358db09ec339ac7b04f339cd63cca7a1ce6b1e8536ce7358db29ebf39ac7af4dc99cd6372278acf1523d13bce77991e89d6b3ad48f44df398b637ca743ce8723d137be62d8dee9bcb37948f45081867647a277cc33523d146062cd91e89fe3316c7f84d7b9af647a27efcc5b1fbd47862ca91e8a0db1c5c8f4509f867a47a2736c3eb23d1472e1f391e8a13b0d6c8f45067879e47a283cc3cb23d14a361f791e898030fb48f44c098e3247a25fcc35523d13a2e1ac91e8a53f0f248f44c21876247a28a0c71d23d1388e62d8e229f5f316c7d74fad98b63eb295dd27f25753f3e6e38d4299731a7472e8e1098974a2c351521d8d3a0c8490e4c4f989e312c65c8fa4989f312c62791a6a2b747a46cf859922b53ae666e8fc09d5f316c8978faf20021a9a61fd1711f792fbe5f786a89b23234c9374d798d7235e48b886a09af347a46bc84511b2135e66bc86a0a293316c7088c51229230fc7d751358d46390c7d891151f2604fc7f34e4f841e36328b8d1710d6e462435151719af245c47279134a2e347a425e86a322e213047578eb90bc63f3c6bc869d1e2a37f48a08d9f1b19450662d8faf19ba3efa8b8c13d17dd3abe757917117de1a8a8b8c69d23d23abc35b82870d6235e41f691710626450478a8c5b23d237bc1d88d0ea2e347a475c85e308a235e48b883ed09b20a1c358904f1842354c94f8e8b2282316c8f483ed1af2379478a8deea28347a46bc845122e20fb426c8eb90bc63abc8a086bb050e1ac48278c211aa6189474586a7057a47a462d8ca11e2a367c5fc4eaf98b647a42289171235a1abc75c85e3050e1ac48278d53253e18947458d791d5e09ac752869d07da3c5426c8def1dd230846048bf918020c4c7888de5075e4a3483c90670d4945c634a86b723121a8a75cceb90d6e46243514eb99d7246243514df785360a547528df70d753ae635186951c9e35e45f78eb90d3a45c434d80ad08a242748e58e6d20ce3ba435d86a7213e41b47d88ea523c246028b8ce4f22e13ae6352869d1d72316c7278bef22e21a6c056869d0d4a1a542ee8ef91af238843578df508a244d46f78ee918123c9c049809d209e420418e83131d523ebc96f91e91af244d4228904f1842302477480ad17de354c1428da32562477c84a8de5075e35ec3539079223e03ec7528ce902453aa68f48fcf066a44ac8ef8da2a103316c8f48d790d5e37d46f7869d1f9e3e9c6878c010aee42041da8faf0d4e41e466e912b1f82030c05d8ea520ea3aa28b8cc5b23d21a747e78d7906b20c5c8b88e110ae615dc8a4905321d93be677c8f170d2a1ada77ccc5b202a47543588e4f1df22dec35b85dd1fd2382c6bc86a50d3a3ae47cf8c55241e316c8f48cdd0d3a3ae47d3831d1f3e2f9c6bc8def225a1a6c22884d91f9e1a8c5ed8f910d4e354c24c91ec9d7347a478a8eb90d452dee7578b7a9df3393c6bc86a31df2130c89a91890d6d3be635190151c9e35e484e8ee91df2374c35b8bef0bba3c9c7f482351d8d374e7578b7a9e2f3abc5bd51358d2a44d25bdd1e9202a2dec34e8e4f1e2a3e9a6bccd791e2e1a9a64ec037039a327278bd0010d454b2635c82bd1f6139ae62d882ca3d3316c34f5241a48e49644638f63125a24a47aa8dbf1ede34a47a08f711f0e248c7ab926b248141de83b91e8a51f1abc4f490cf251d2dfe66d8d291992349469588c71ec624b47a08f711932348c45688c324de24a47aa8dbf1ede3e247be8dc51cbe3d2c7bf8dcb16fe499c9388e6b25913dce66d892b1992349469588c71ec6249c7aa8dbf1ede277c4fc8a1319b23d047b88f891b8243a464c8d231b8a397c7bf8dcb24ce49c44eb90b313e23dca834c15f1e4d383e09e86a29d5f04f43514d1986e23faa971c0c51c993a6e3448e9a9beb1ac41438df497e72fcc9718d1901ed38e635181371c721b4c76650998d5205847de526591a63d8a8b2cb1d18da459483d9264980b49446028e109cc70724731820d213138c686a86aea2c7427c75250018d724004354869d22c6057c3528e971d1e058479c86bb126638c44028eaf132a2d5484b8e0f0d6e2d0483485dd0d1218ec7a489e91e2e447c6e98c41202a15ec48d8c5b1a4e2aec66c869f105a377444c91d517ba428c95c88c70d62286c64c892b254a47cc76988c31ea634e47b889271ed23d3c7b78f891c5e05f445292892486248c7c28f371ea2499c93889dd24b63a4c70f813f238a3c0c7e285fb0c0239d45d38069207a41c47734e759b824b3c73a8eeb192138be8ea86b118b61a7c62086a50d7618ec3448e311c8638bc90d8f93027e104c8318e9d194239746cf8c5f18c2) (ReplayFast.packedGroup 6 0x32b47828d1f0d4e1a749728ef51e2a1abc7108d1aa5cb43b45a08b5524853bd635181370d423c5482d912f19ba427c34d8f91015a3a947949130977b2ef477a52e38d420a0c9714d1b9686346a8a8d1510d4142a635386a3184219ac84f8c39187a35ec7ef90a919ca355a876d0ed22a21a82935cf270d51318e7c28c6324d543b635c86a111a6286c81b8c39187a35ec9318cc91a4a30d482b8cad0d46246c8c48cd90d52265409b90ed25ca1aec87181651a3e35446b7809d1cb203b47578805114a427c695869b24b202b4751892b173e0a8c1128b7b2232382480385dd1c42326415e86af13d2348c95086a712b6433c46492651e82249c7b88f551f0e36fc6998f6f13be27e45098dc71e96413c3498abb24ae2b0c7bc92a7141e27d44ed92711b963da47ab893512463a3c7c44f4ba06e498c6648d251a56496449588c924ca249c7aa8dbf1ede277c4fc8a131b8e33647a08f711f0e34cc64c8c3d186a415c302828f1e963ccc6c889231eae372c93889db13ea283c7a292a713e23de44eb8f7524ce2b0c7bf8abb1b8a14fc34992dd24754b9635c86a323121aa48768137132a1a8448d88d3143640dc61c8c3d1af632b434e880525ca438c0b28d6f1dde3abc84f869b015a3a8c5cf8ba1054608945bd8e21240a1abc4f4860b0ce619ec86782f91d060af4610895b1fb6144478b52e58d3a1a8c8c486a921da04dc3508c39187a35ec65692e50d36427c18b8eaf1ade47448348f27238e1a9c3358bfb0d6e46148f29131211a10aa8f2c6b701fe04a48f24bfba3961a6c18b90710bba2fea972c8050d3a1a8c8c490ed132a246c66c86a111a6286c81b8c39187a35ec9318cc91a4a30d482b8cad015a3a8c5cf8ba12232326469192a116f61a249728ccf119235bc92c8f631c4224ac49386af13d23d548678f531ee23e1c6998e830cd644ec800895b1b7e3dbc4ef89f91426371c7b988bb08f635ac55d925715863de49538a0f13ea276c9388dcb1ed224d4651863b0c0e469c62e8c1c9ad71a2461c8c3d1af630d429f8d6b0af616ca7b9d189132a498c65688a51ee53a0e4ca9263195a1a9c4ae9097114a3dca60ed03724c633246928d23199e49644958cd91eaa3d4c7b88f871a6630e461e8d7b1d5e420461a908920ae3084335913b1fb640042d2895b1b7e3dbc4ef89f91426371c92b8ac31ef24a9c50789f513b649c46e58f691cbe24d445d8ca3095a18ec7468c1d08fe38fc23c52e58d4632b435080ad1d462dec9318cc91a4a20145cf91191932348c9508ba10d3a46243548137132a246c66c88d3143640dc61e8c3520ae41a479391c70d4e256c4528ee90cd634ac92c892b1e823dc44649265124e3d546df8f6f1eb635b478b8e070a7627a435790cf1ee64b6491d8caf1b124b9455d8e83234e18ec49a92549e2f48143448f1723de433c61d86ae96f74624354813720413c5e4528ba1173e40dc9318cad0d1235b490292dd23de48ec61d89e91ee53a8e35191890d5204dc75152e58d1230e461e8d7b186a14fc6b5928d25ca16ca5fdcd6d17f63c8c82c4e818d36427c273840b1d01382635d81651c113b3667286a323123b3435450ed8d461a848c486a9026e3c5434e5053914a3712950c8a511594ace79e8f63124e3da47a792b31ede49c492d8a131b8e371492f8edd24ce3e044ee92a0980335bc6008fb499d3280c5008e33223f140c68c5095a2ae31247ec50ab86ee0d9c85551df8d363e740ce8b91192145c68b886a09c4b387c6c54d198d4a3a3468c86bea3b347442358f9ea17f15dc779515f915a2322891d1d51b1a1ac46a991230c4931ae63591292476457c79e90be9cff359c3288f249d371aec3448f271d363ba49098e7e9c6335ec75750ab9de642aa75ecebd0de23ed290dc6a30276486c6cd91311c42458407e8e309f134aa4937525d91a61a846e58f5112b63e1484b925d12493d6e7ad8f8923b2277a934d2690d3937266258e449ccb1aec7958e651c8e060480352179f523b6c90b90a7252e48b46e44dcd957632649528ce31db6429c94b922d19a236c465d8dcc9b1322444478d891c49385634d80ab1c2942e674790b89feb4b3c4528ff5177130ce2bb8c32a59b1a7494692cca20344043918fe0a20345cc09b910108f14ac68e3842c9af31a7484e8e5d1af2459a6d1c69d197215dc7d34d798ae645726d2cbf9213a3692960c42508f1378e6f186a8a44f34746928899255222b446492b31a72489a6dbccd91b6e34e44938f551ea649bc4918f5725813efe7df80bf1f81415e6d790570d753a8e8b08ea2a313462435b86951af21a7261bc43b087e325a8f4cb9717c13fd66a090b9a1721a92949d09f0d6136466db8d909fe732ec7a34c2b993232d2616cc4b1c8604ac7f14c25984a39546168c2b1fe530966138c2498473a346b48c771ac2308c7ec4f47941649d47a38ac31eea3b6c7a48f39252636bc7fa5241a3121a8a5ebcbcd17ad42ae6bd8fde9f7f46a47528fbe9c3f387c35c4d6d8c024812764cee91bde05940af86bb0d4e3b246b690aaa5874b0c60f8430a06b1a9c35d8161057a482c81a9162a3d704dc8f5511398963e4c8894e6b9cd649025bfce6b16fd3dce7358f7299a339ac66891e89efb39ac7be4f679cd63d9a6a0d1e91cd635028f9ce6b23e53a6674c91e89b8b39ac6e24cf199e2))) (q (ReplayFast.packedGroup 6 0x4aa49378cc91a4a34ac44c91f311923d8c4948f6924ba49c492c892d1da63d3c7b7925b13d2369c0fa91d514361ac45aa86bb1b5e375c35180ad206a246c6cd91311896248c03491611c923e1478390cf052643ac4ed82b724ce27d44eb8a1513e2371c50892a71ef22b0c9128ee91dee3afc6bd838b20ee3abc6138d9919ba427c5cc81b503723fba912c9e91aaa24cc45286a51d1e3a5c954926f12463e14875926713ae27c450892a70d760a4c7598b1d1dde4894803904f12b617fc79592d1252e48b47588d851b663cd493a8cc51db234f45608abf228942de35c86a11b4e07d440291d514361ac458e85dd216e35bc9468c0123a2471c6dd86a3015a366c6258ee100d2458485790e91e0e433c8b886a51c0a1aec74d906323360e248324e058d4a17740fa86b90d42399c7028293056e06dc6cc90771d7e3f9473f840d1e39466e344919aa2e3246c46986a1114a34746928d2b24b224ac05691311b362aec8b8926b16aa3554872906f229e416c092812b1e721a9c4ad9051233a3a9464a888f126a437c00b801d1f624b645f192271da632647bd8a0124e236fc8298cd11efa3d9c4ed8f6f21d63b6c7bb8f3f24b63cd450a9248a16f1a842ee86b922e207d47d38f9f216e19648bf901124d6471c77491231b3e1a8c32686590d420c742ee86b91b4e07d48ea86b1222602b48998eaf21de309c77c86a51c8a329c1b58e8d1e1614d478f50b78d423e9c85b8e2113d23e7c89688a50d72369c0fa880523aa286c3588b551aaa2c7446986a3015a246c6cd91311dc201a485790ef0d4a24cc74b8e8f18860d9c68e92472552489c6bd8d2524b249bc9388eaf113224ac4918cdd115a3b4c7c288c921d63d8c933892721663da47a78f6f24b628546e39133233a4b2c94b922d1dda2e5c5cc8e5919a21a9c4ad8ffb1fde32ec86f8db11b0e06845088d2d15763e3c95392751a82479c7bc8ed91a8632b481b8ac3158243dc79d90cf1a7a2afc8a28ec5198a330a899c6a1015a366c0348ee1189607d48998bdd19221a248f150ef8d42416c8778c278d423a948ce8d8d19ba367c757517f8d46193432c86a11f4e0c747cf85dd0d72369c8ea86b1222602b4898917f17ba309c75791e1188a4b7c8f38c151d49309e3508cdd1df24b2c8ce8e590302329c07e84311e16309c1b586a497bb1a840568d9b1c4217740fa913304d6458415b8dd71ca22f7414d8bd90d761a9c6a490c1084a41d28bfc6a1015a444c189831d1b4e07d48ea86b10846109c63c904f22fe3abc66e8ef51816391482d919d21df0a6c877519d8d423a9464a919d1ff545fe8f08c4525be45fc1418df720b6432277ac6a1015a44c46cd91d50d62337477c8f8d0d76375c72490bd22c20a4c899900703024b2a961cff11bde367c35882871b19309e2ee8c3f1dde3c7c8278c27258543e62058dfa9be7399c35d50118d52383c808513ba2e61c8c8bf4d55932645c44ca529ba5363552866d0cd0d39459635789e722c936a66d486a8a193432415b4c398d5204ec0b2926aa41b483401686aea1db43b43504bef826e04e45f74c358d4630d461c8c21227637cc87c50eda1da475435850eda1da1aa48c486a2a1db43b435c91710d4604dc77a8d6f23a23af4871906f1cb21aec353866b16aa490c5a192630d3642a494f92e597f61a72931c6a30d7245c43508ef51ade438c35d90ed026e41bc5aa924316861a2475e8e591ada2c748288edb1e723cd4662891b11a6498c6648d25114a34ac92c892b25ca416c4ad86a71f6626548a88a1b206e30f461a9057195a02b47708ea30d3a20148988d59173e0a74946812b024a446415b8abb126a223c64c8ed3244e4aa49528dbf197e49c4937925b1246284c7c28dc71efe499c4ee8d3f1da23e0476e8f3d25b248ec86a85f7235e1aba77ac6a30d4230e461e8d7b1dea40047668faf213e38e434d4ef58d423bd472c86a3026e1ae461c8c3d1af632b43538b7b16822d0c2ee905b0d3a3c546fe912f20ba337484f869b1d46388414e91330d5e46cc7528c951bbe2f947fd4b7b8d3a2d5435086a3026e3c5435c86a11dea1a9c5bd86b7187230f46bd912f1c4231a272fc2f90c164812634d151143640dc4f486af195a1ae435186a10bba39646fe909f0d363a8c8679171132a256c48d88d324c6332469288a51a56496449590ed248605944028b9f2232326469192a1119249944938f551b7e3dbc4ef89f91426371c66c8f411ee23e1c69982a3026e3544871905b1c8631a414280d11b0e3a9485388b920a6397c7bf8f5124ce32f44ee916898d31abc0f49243044a427c34d8cdd0d42177472c8dfd0d4e308407780ed22e22654469903724c633246928fb11b1a44547fd82b9047208ec634910525ce1a248888d492056401a634c9e90d5e433c4ad88a51a5649644958f551b7e3dbc4ef89f91426371c6918cd91e823dc47c38d330d361a9c6348c6d1e4648ec85b90531cbe3dfc7a89267197a27745de8c95033e2dde7f78d9716ee2df496952e7a486089458e91050d123acc8038f4925ce47a2882c22517422e7c72c904f220a401c7328caf1bb1441661c8c3d1af619ec88291ee96f71a8c09b90ed187230f46bd8cad1e2a44bc84f8b550d36490c0568ee1052a3a8c6ac82b716f62f0c90d4ef58d4604dc35c86a122e243b461c8c3d1af6) (q (ReplayFast.packedGroup 6 0x367c61a8c5b1b9e41147db8fe90c621a245aa92c51a8d3f4e7e58f249aaf3b648c48fb31ade3ef407780ed1e2a47543588dd71b1a367c118912f213e1a6c6ab80ad0d45355e8c48ed91f6635bc6c68d9f225e427c34d90811df233747d882b9047208dc7de8e591aa23fec5cb8d571e4a38843578b9119223f4c5bb86a29fa732ac71086af192a06ac7e98d4920ee2f847cf8e11200e15dc18992051de619f433d920296ef1abc34d9111033e2ddc0dc920d1fa641dc7084b7796ee1aba6abd1891b1a3ecc6b78d9f225e33747fd8b970d363ec415c8239047608dc40286a31b5645845d88fcb054234e47108d57192a421c5e38d96a0cb46248c18ff31db21a846eb90e90d4e437c4ad88a51f6635bc7de80ef01da201478a8b1d23aa1ac45aa8d511b5e246c46990651b1a3ec46cf82dd05c644bc5878eb3213e3d2476d8b7f117203347215065a3121a847de80d91c8534e68c48ff31db21a8448d85770ae6428c66488d3114a457c66c8d2b24b224ac7a98fbd01de3bbc2bf89e90d5e17748ea8a1b0d62375c6a88daf15762e7c15182a1219e43a435289331f0e32647478d2323e64aa4464926f1a72248c4938f851eae43ac94c8f4f24ce496c4ed90b313ae37045f58a1513e2371c50886a31bfa390c8328e35241538663448e191d9d41968c186a10aee15cc8518cc911a622948af8d2b1932348c35291f311923a3c9548d39124e49bc4918f571e9e24cc2bf89e90d5e177458e8b550d4e256c22f8e191e923acc25690630d1248141c69065217538667f988d3114a1a84954926f12463e146648d2b1932348c8f988c91a72249c7ab929924b643ac9338edb16222c3c2ff82dd25a23ec41428dcca01715ec3498fe89aaf08e46a450f79922178c87b869b0636355c6728b8b1f4e1a747218c01211a402a6abc6a31aae36ac0848bc8a1ef1a8c8b090f717e63252920d2411c313fa69208fe89c1749047054fb7a4823eda644c29b0d6d38de14886b69f970a4c35b4d2583d61ada7b8c2950d6d368e13686b69d133a2476c4cd383e21ada8ced19d0d7144ee89d86a49bab43b46ea4e1f9c3e334a64bcc970d494b8e97186a09af335e46d14e4f9c9e1ae264ec02b193945268a48fa6986730cc34e4d039c3e340a7a9cff31ea63dc27a0cff31e823dc26e1cff31b863dc27accff31eb23dc268ecd1d1a4933266648d249e9f3fcc7a752bf9fe64afa94ccff3253149ce7f992729f931ac47e4906d1f95325e255837d1d7d49b67f9926c983f144428a8624a177490485d4bf3816a36aa5cdd08f216d460e5a0924116853efe6cf82131ac145968599164a353389c93f52e3a5c646a47df4f758cea16ca720ced90d6e0a547204ff3a312265276cc6a9231346243514df9a1da37e434e52b58d4e257484b92b49e7f27748598a151b8e49d66d78cbb141649d479f8a11254e3b645608b1d1ef23fcc56190511eea460c7675191a3221ae27b7cfc302a23ec27a7cf4f1edd457e695925912563b4c7aa8935124e3a3c7b1889922bd2f365e68b9b17e531fe3548e59084a3ef47748fe2a4571a8c35080a71c862e5c7fd4bed9dd23bfc85b4fd599ba44ba85bcc4b0d4e445489a8e0fa2823ffa896c69d0af64a3489652418d3a49043548e0f0d423c5435091d50d62490435485dd216e1abc2bf8e21064214ec928915d239639b48e88fd51f2a471c8e48bed18f63c8c2168f99245631fc30d8733183e3bfc64b86bb1c6e32248068eb51d0e3ff285bc6b90d42475435892410d5217740fa90b70d3641c418b92cd18721a94903901124d6471c6dd91c91dd2423487f913118962e2c89186891c0a3a52891d2410d521a8435c926b1dd207d46dd91c72022475435885dd2246300c702c20f0d7638146485207a13e1a8418b8d6f186632e48f08eaf0d4530e635090b70d360c5c8ea86b120e2177461c86bb0d12300c8e392070d45300e8278f231bd5481e92086a921da1ae435091d50d6242dc34d909f062e07d46b79155240e30cc7088eaf1926300c6cf8fab1b1a423414290ee98731a8492086a9062e07d435c8c3902ca0a546b78c3f056e3c64136908d21de1a8a85bc8050d7249043548b1d216e15dc2bd90350d4643b493486a11b4e07d48ea8a1b015a366c89890ef00d235bc9678dbb1d463ca48679170a06b490435490b70ae615dc851857b157615fc32a865b0bba201435c90350d4624cc35290a30d421aa46d391d50d6202b46cd8c4b1dc201a46cc8f391aaa3ba46168ebf08260e2c1b38e5d1af6317c75786071c7d355635091d5143635547478e9719324a9435488a511a64aa49378cc91a4a34ac44c91f311923d8c4948f6924ba49c492c892d1da63d3c7b7925b1236248c7c290eb24ce42cc50a8dc713ba42bc8288d291ea63dc47ad8dc1157607d43588b1d24d63bbc6b7904f0bf64b447838c91040e39446f09075176e0922783cd5511a61a8448d92a924de248c7c290eb24ce27a45aa8f07219e3bac61389d71db64a5c776922d13e23cd44ad8db1224936660568d9b00d2312c35281f523aa1ac46eb91611e0e0a4c15b8d991e4e3bbc6b7904f0c12181c33e8ebf06ce2e6671f8e309b33375c89891d50d623ba41758ebf1f6237841c590771d4a367c6cc8b991d5e06d40dc8cdd213e3fba81acd550d421a947478e9719324a94452893311a6) (ReplayFast.packedGroup 6 0x46ac7688fdf2002256a75fd25f095a3cfc9238e07050e1ac429a90430d5e43c46a98ebf1ade30b484680ad0d36465428b8ea2985b497c2568f3f248e381c14386b10a6a410c35790f10bba18ec3448fe91b9a31048568ef31aa63afc6b78def2002256c5aa880518b6411446989e912362aec74b90df2516390c6d58b8b185a3ef47778b7701a2481486388a511720c5c1c6869b20c63a4409692cf16fe490c6eb92851c920b4494d4c2d9c864a2c31d84ad185a04ac2098ef71732418a75fc5dd0c761a247f48dcd095a471c7d98dfd218e4a2c721838d0256418a878c2870d620a0c92f8e891cf6447462c8d671d4a43c4053905b25163bdc75f8fe306ee0dc41b584131af639dc7578d6f18023ecc1218b771725491e92f84ad1e7e0a1c6a9924721fa3a248fb90a3232631446b3911d1e4a1abc80a832124a131467448eef1cb235bc628925122aa109434d80ad1859314674482870d620a1492f901518b23c94752812f014e3bdc9458e431d7e2f7c6288cdd1c6143f625685dd0d12373431d91931e3e3fa48568ea71882113422a86070c0217ec87e90ed17de39746498c011c22117496050fda2821ac477b90fd192635ec63b8c571ac22fc483c8e3f193e346279fcce51e2a3a2c7448e7917de1a6c344863b015a3fa479f8fc4a48f491c19083170d5e1a6c05692c3231217747aa51899aa63a2473d9188a587491c18b869b015a354c80a92c31d1246268fb8c591e4a4a2c72191931d4a359c07e9188a48f0a146a99247202a4b0c74491f7214631648c98d6f1d4a39648a480a719ba2f7c72152c3a4be12b414386b11aa617743448dcd0c7615dc2b991931e3e3a9c779844d08aa181c30085fb258635bc8e58ebd1dee346487e8d7b18ee2fc2923d25121463a2473c8f558d123d52851d1f72145497e6a986a724be1aec92386a31d121a841438f150d623bb47528c59202a39ec8fb86af064214ec92890a3a38e464a923c6a30d4e497c35d86890bba22944ae891b19b21a844698287212e286c66d892b1e822f3c35289331d1e3a5c856863b1a8a3b4c9238d39202a15dc95f88c721463d6c7b18cc9124e22647b488ad24e64ad492d926713ba201464c92ad20162aec5aa928124852f3e66a80d91e09497e35086a324be1a9c5e78e59057a41dc06890091c7a0a1c35891631b162ed41078c911c8e0a8472f92e8979f497c3539077057a36a47de8d6f1b16367c35082310d462fbc8b18ea30d4a4ba45e7863b0d1234e292fc6a124be38dc8b186a2a4bf497c3539077057a354c3518e891bc6376c799911d1f723bbc5c182f90d5e178c5e2862b20862f3292fc6a720ee0af492f929b0d463cce7448ddb046a3c9292fce370d461a848b1c6a720ee0af48b152ad8d4a24cc74792ac9f6b15ec3498e0aa4f7437c664910d24b224ac76992bf113222b44649265124e3da4939925b19b23d047ad92cf13d21abc64c92a917724a9493788bb1172248c068927b1f0a3ed4713925f208a276c9338ce29d4746ac7458eae9747437c6648d2b1932348c45688c90d364964495828714361ac46528ba11746451c02f8d7b19263a8c799912f206e24cc66e8db71c2a2f2a956d2a525594b8e15e8ca0979f1a6c6d490771d860af46cf8237046208e45e792e319ba480c7268ea51d963abc3514ecb99ca3b2a5e7cbcf17ae0be25e7cbcf2039480e05f8ea52415364e4028d929b9b177434490ba9db33b6c7a44c7f9e923aca79fcf93070e418a8c1d1831e7d49d68c19274a313462463f4bed97da3b6275eced923123af28ecd1d91db149ae8c4926a9fe73fcc6e652179fe6485a635cff318d54ace7f992b29b5346246d450e1a31243826dbcff31b6d378e8c48de29d933b2476c4f47a3063d1a880d1011db147ae8f58ed89feb3fcc7fa4e6b9fe639aa5bfcff316fd33467f98cd0a133462484c4d519aa23b627becff31ef945568aa8ed899c73fcc6714fa99fe63ea268fd1891a3d435e86b8ed897733fcc5dc50b5a16a3b6292acff324a94ab67f992ac9b273fcc6c95169a30645a265acff3196945de7f99176a1c7462487152679fe6499a76bcff31dad4a0e7f99282a487460c92152619fe64982917d22f1db1426e8c1909aa3a3474476c4ddba312376a66accd51db13ba67748ed89e93460c7a44ed19fe63b42782d1891e093bbe7778ed89d8746247614e799cf23b62806d189201941de0b08ed89a9303bc76c4b7781da3b626a3c1851db1411604e8ed898b7024c76c4e1983023b6268bc1691db142560bd8ed89857059476c4fbda3123ef27dad1891f693ece8c48fb29d23083c7484fcf9fe6276c4fa89d713e2284466c8f591f0e22948af8edd257e3e0492d927f1da2285465b8fce9a3b3fcc68e90a320ae30aa622cc450c624252856c5730c823fa2940cff313d21abc48d8bb92502083c82b90ad1a2d34e62ed857f1fd130d68f08d789a8b18ec7f44f558c763fa25d8ced91fe6460c4028d1d113227a43578d6f1b3e3abc66e8e430d3a08dc7e982a30d4a37744998bb1139a0a846b38cab04762aec04e80931b5e246c66c90df1932234c5ef91f324b239640c080d1119249944958b1d114a22e44938f5520a63da46e1929921d63d3c7c3925b13b6499c6e089f51dd6275c50a89f11422351461a86b920022d5469c895b1c323fa261ad1830d3a)))) (q (q (ReplayFast.packedGroup 6 0x32e26dcd11d1f9635bc9468fb305da39ec1238e431b5636e41078e68a163347c35290f10d760a1c35882830bbe0c8429d90b11d4a029c9458e431b562e2c90e8d6f251a474481490f7174a349473d8c9122ba3e5465684db1cb943de7d98f251fee3f4c6dc82ed21ee083c1235029a02a0e2c814521d850e1ac487886bb1a3e1a942ef853b21623a940538f15064236ac61590151fa6375c8b0869b243a47847514c2b9e2a3e9a858c32118b238dc80a911d21623e5434d84db015a40546d5915d1cba32b469291609a3f43c475986bb050e1ac492f90df17de438c68f8c2b1e2a35bc06c8ed9219a390475b8f710d5e40547dc85df064214ec82d8dab1f2a3e947528ba509b62f4c6ea50cd9a3e234c06888b919920a0c1428d891132229445688c324de39648718d6f17de2c74349891b1b5e2aec8668b55179e416c35789e91e92256c75290a71db6389c7354ed9a1e21aec14386b11a3e234c06888b924be437c6648283050a362444c88a5115a230c9378e5917de3acc58e8d53235a1abc4f48e412372246c6d78abb179e416c4ad8ea5214e389c7358b551db143c687886a517de416c7528fc120861abc64486891ee93226644911c9eeb43c449a8f751236336435282870d622f3c4ad8f591f82410c4f48bef20b63a943578e271f0e381c8fb8abb1e2a497c86f8cc905060a146c4910d20a2286c469925912563b4c95f89df13f237047a18ca5195239bc2bb91811c8636ac7058b8b0c6242bc5aa90dd118e3d8c4938f6924e6276c4fa8a151b8e364c89785111406201450792a71ef22b0c673924322d2375c6fc8c989b2742bc357891b15762fbc6b78fb31cce229409392430fde364a652d0f10d4a0a1c3588f75179e256c49a891b24be437c6648283050a362488688d324b224ac76992bf19b23d647e0904313d22fbc82d8ea50d5e389c7c38e0715763c5444c90ed20a2324c65292691ade30048e891c71cce22940689205115a22e446492651186249c5aa926f1ed2490c49192731f0a276c7bf89f524ce49fc55592cf0ce23a449725269a1da49a448d8cd9050e1ac45e7895b1eb2410c4f48bef20b63a943578e271f0e437c6648283050a3624886925912563b4c95f89df13f2370478a889914362d54669850f1406284c4028dc719324a84464926520e6249c7988db499a743b4934891b19b20a1c3588bcf12b63d6482189e917de416c75286af1c4e3e1c86f8cc905060a146c4910d24b224ac76992bf13be27e46e08f151132286c8978511140620145098c991b8e4a84464926520e6249c8b48f319ed249cc4ed4f438ae618e47f45169923645a26dac91b0a1e2d545019169a48645a468f926701a23dfc45c9052a0e70a1c50d904313d21abc713891b21be3324886925912563b4c95f89df13f2232493289271ed249cc4ed89f5142a371c66c8f591f0e370455d86b120e6143c5aa8a0322d2283c93392a71efe36d47c28ac312463de49379057259e3d0c7488f30a0e7410c357828714361ac4751912f0d3614447488a03259e41ca7e0d0f10d4a2fbc7ba905b1d4a0a1c35891f712362aec78a925f21be332414182851b12226488690ed126a286c6a990a3232635bc72c844d08aa201468f88d324b224ac7e0918116aa49a49218c99254a4a844648cd30d1241b2669c91b18b2322488e88a5202a334c35789e7259e0c846db90391f4941b614386b11f8246046a990f10d4a2fbc8518d6f1e2a43b48368c4b1e263012836d0f10d4a2fbc7ba905b1d4a354c14386b121463c546b78e210d5e389c92f8fc120da4a448fb91931dde4604764914113d2396468f8b552486234c86b8cb1179e256c48d8abb05060a146c4893521be3ffc7128c37088241c445c8e91259e45da712d0f10d4a2fbc7ba905b1d4a354c14386b121463c546b78e210d5e389c4f48ea723ee464c72c8d1f1f822d54921918111a611542268bcf12b6246c55d8283050a362449a925f21be38948bb88b901a64942712c60715522aac82b85ab1f1a3c441b28e10a4a343c43528bef1eea0a1c35891f71aa6464c72c8e4324be435c8518fc120da3c549488eef230235bc7649141179e3ffc71086af1d4e416c7528cb115760a0c1428d89211e494474890709f8343c435282870d622fbc7ba91f71aa6464c72c8d1f24be435c77790a31ade416c7528cb1179e2aec78a8283050a3624751912f0d36337477c80ad1f82390c6258dab025201a4712868924a23a9a712cd6f23ee3c5462c911d202a08dc3578e2506423e5462784db09ba3bcc88b52518c0e1a945f78eef024e1fbc4698e591a3e435c4028455089a316c6b7895b123643b449a8e2124a215dc5aa88a524f6490a928cd6f24a23e7c7f48e0b06263c4431c866f1bca0d8c7ff8c930c62423a7bad0f10d4a2fbc14386b11aa64a3429f868f22b63a9c8fb90a320b608fc7528c590af63dd480550f1850e1ac4878853f248d43c692f90df19923a3c44c8ddd095a3a5c82882870d62286c55d891b19b23cfc9238e07208614d435789e921e217743448dcd0c76234c7f490ad18824964779892b1d7e2fbc5aa8805114a24cc77b8c99115a457c9548d7b20ae324c95288c924ca3d4c9379037124e248c6db8f691f0a490c7a7929921d63d6c92d92671a66284c4ee91831b8e45a475292971e7a334476e922d1f02) (q (ReplayFast.packedGroup 6 0x3d7c7448e7916aa20144528f4911a6246c6d78c99255222b492c915f19b24a9493788c924ca24ac7a9892912463da47c28f4f253243ac7ad92671b0e35bc604928d239639b455d8dd723560c5c8128d9f21f239646d4895b250e319c2058d7109ce430c1838fd917ea308a943d2c521ba32d476d50f99b5e4b4487c9129258a4a1a812d0251576246c86f8cc91bba234c92c892b19b222948af8f531d1e226445688c924ca24a47b48f4f1eb6248c7c292991b5e4b8c650904712b60ba4172929d161e4b4487c8c6b1db5375e6c3928d157639b48e5828714363d7c45286b11d12246c92f90df1992234c8af8d1f12661a946ee8e8f113222b446492651d2e2014954926f12523da47a789231f0a4a6492d90eb24ce42cc50a8dc713ba49644958cd91ea63d6c87886bb1bae36bc7598b551e9239e458e82851aa6485c5f583210afe14ec74c915d06ce0dc48938e5d1af618c46248fc91ac213f48ab8c29085a113473b4beb8d3602b46e0891b255249bc4918f8521d6499c6d786af13d22fac748916119223f140848ea523522f2a6c3cd1f1266497c86f8cc90d4a377474788991ebe229445688c924ca3a244698e97100a4aa493789291ed20a1c358891b12463e1494c90eb24ce27748599259125633648af8f531e9e3d6c92d8dc119324a9487886bb1bae36bc7598b551e92361c55d8bf9188638843578c350d363a445f580ad1746458464891811f8a3f545c84beb93d21abc1438a1b142a371c954926f12463e148759267163a433c5f589d7179627c494b922d142233449474c359ebe3a2468f86a5050e30d43584ba393d21abc4ee88a5163a0a1c50d86b121be33247798ba31bde324480090cf17d6256c7e78bcb252e3cf25fccd8715760a1c50d8f5f114a1ac4744891b24be437c66488d322be347c49986a51bba3a3c44c88ad1192499474b8805255249bc4948f691e9e248c7c2929924b643ac93390b3142a371c4ee9259125633647a98f5b1b8243c435d8dd71b5e3acc5aa8f49163a0a146728bf91d16427434d9217015a35e46498e5d1f8a0c4c190831d241a32ac32091011f261abc8ef84131b4a3a4406a84ab192222e483e914719a2460a6c3c2870d623d7c7448e791a3e1a9487886bb050a497c6a9853f22b6361c2bd900b0d263ed48968ea7089a16cc6b386410d3608a461880ad1c7e339484e91671f8a3bcc62b8c5d1f2631dc72a90bd20ce42149048fcc9c7f44bc71f8f9e9ebf3d7c78a90f10d7636e485886af223a38dc7e58ea5014e390c6d58b8b1bae32a26dccf5f1b723c5468f86a5050e1ac492f8d5323c214fc8ad8d870af616cc753912f089a3e7c6188e3ea3c33d7c78a90f10d7638846eb91e11d4646b434d805f21cd478678a8f5f1c421abc6dc8d1f0d4a0a1c35891f7215a497c8f091811af20c5c34d80ad23e62e7c7de90751dd2109484851ad8d5e46b48fb8f5f1b723c5468f86a521e21aec142925f1d4644bc34d8cdd015a3a449458e4323e62e7c6488bdf1f7a08f483a81ab05423ba46c78379236a38425cfd0f10d76375c8f98dab1c862e2c8d691f71ebe3c5468f86a51d2e3a3c87886bb050a497c6548b9f044a07a49428d9f05a22ec4751912f1f9a1a6c66e8eb917be2e5c5f08c80a3e736ac7218b8b1ebe3c5487886bb23e644747e58dd7195147ce7af8d1f0d4a0a1c35891f3186b0c5c61a8ea2a3e7347c35289331236497c86f8cc91bba3a3c44c8e97235a201464c91f3119249944938f6901a222e446988a51b8a4a64875926713ba42cc92c892b19b2457c7a98f4f1eb6496c6e089e91b56390c5c59045157643c435d8d511b5e3d7c78a8eb316aa375c7a48ca91dd60a1c50d8a151b8e2c741428bcb1dda48b44ad8cd11fe632ec50851ada3ee36e487886bb238e37f48d68ed29ebf36e487886bb1ade4a3460091c701b246b48fb8ed39c8636ac35790751716399a6dcd25f21be332468f86a51d1e22646ee8e97126643c475986bb050e1ac458e8a1b050a354c6dc85dd0d26234c48d8daf1aa22aec5aa925919b224ac7a48ed31ea63d7c6b791cb1cda30048e8900d114a03645bb80d11a92256c456928b11724afc464926511863d6c493926f1ed2248c7c28d8b06260c8418b83890d5e27a47f2880516fe104c64c907d254a4aca6c5d00d12b63ecc6d791c925621054209907d24da3b6c5888b0f258a187c173860d18f6362c73b8fbe9ebf43c47598db916aa3d243498abb050e1ac448d88d31e2a347c3528e9712661aec50d8f5f014e02b406c80d31cde22945e5869b20e2426445c8317100a310c908895b1a393d7e6dc8f5f0d5e0c842bf8c2a9ebf0a1c3588db91a3e1a947af83171d4647846bc4f5f9e2a0a1c3588db91b5643c435d8dd71c862e2c65490cf03d2497c68f86a52516437c6648ddd11a6496448d892b19b224cc7698f531d662d547a48693157636bc74788991d2e2c7450d88051c4232644f491f3254a3e1c4649265124e3da47a78f5f1d4a2f2c15081ab1b1e0de47cf8e110c9e0c4c18e8c971bce41f445292609ebf277c4fc8805252e3bb491688c312b63d7c69b92731dba248c4ed8f831f0227d47bf8ed1142a499c65b8cbb257536e687886bb21621abc88e8e371d4a029c6dc8fcb1e2a390c6d58b8b1bae32a668f86a5050e1ac48b08c910d3632a418b8ea323c2) (ReplayFast.packedGroup 6 0x497c3448f431a8a18ec256857b0aee42fc8fd8ef71e7e2aec82b8c931f5a1ac47d4912b248639649028c1f0cf63f6a879cd2511a6437c664891b0d4636ac452915f17de24cc69586a51d1e226445688c91ec6249c7b48f4f100a3a5c64c92a51b22248c7c2929924b643ac93390b3142a277492f8d8d1b3e02b46a38e4d1f2243cc7b78cdd006e1ac450d895b225e37746e38ce5213a3a4462d823b259e2aec5cb90a7895a3cfa5cbcfc5172e234c664891b22be33646e18d2b1d1e226445688c91ec6249c7b48f4f1eb6201474b92a919324a945aa86bb1d66429c7a48b1d1db6485c67190f11af136ae69285dd11a61a8c056891b21be497c78a8c4b1b56390c402806900be4b7c4ad8e0b0d763acc86c8b551b1a3ec47a48d9f176643a47318e21225e33747c88ffb2456467458e88a5214e32c476d8f411c32355a7a0c95b1236336446990df199234ac92c892b1e821a8c0568dab1b1a3ec45d99161219e457c95f89df1e9a27a44fc8dc1100a326469188ad11923d8c493806900be43647d990e31dd242dc3528933087a3a3c7b492a524e636444ed89231f0a43ac9338eeb157637d482c91b89cc735bc94691cb1cda47448e390e31576398c90088a5163a1a944998df51436104c20a8e8f20fa372291ecd9f1b194b7e0a68fb09c171a8c92f9115015a36ac03488051c86312c78a8d2511a6246c4ad8e0b0af615fc2bb8d8d1576367c1038df521d24b7c86e923d1c1e3ba4256893516aa355c7fa8b1d213548f6692925f247a356c30091f71c994b7e35180ad1b563494705857b24be36341039161219e01a48748213143637d46cf8577259e15fc4f48abb217e256c34485dd1e8620146258f15123633642fb92df248242ec94986a5126a43b482d8f5919263e1c6138d6f239639b41c5839121463f5c95885351835309e5aa88d3225e309c8958bc1163a39646c488a50c5a307c33c8a0324aa426a96fc5f721be33244028c991a46433c35180ad1b5601a42bd8577259e2aec85f857f202a1a242ee8f431e2a234c48d8cd918f22d5496f8ddd225e422466e9081225648ac8ce8b1d1cb23c7c78c88a5035618b48a18c1f1c0e0c4c1c68d2b22be22b45018ff91b2e3e3492c88c9257e2f4c00c84af12563d8c4ef888f1ef6327c7a089271e9a4aa47b0867b24de3b7484d89231f063d5c93652df9ade0e448e44e0b9a4a1a242ee8f430d46497c88a80ad18963c547f48e0b0c6e4b7c6fa9293247a36343188c7318ee31e41098ef31b9e36848e08d6f239639b483c91c723923f64316831317ee3e328e0c5dd0d12351435290ed1e86324c7d38f9f225e4224189831d06c644ac7c691f79cb248126e7d1d108f6373a949d25f222a34949498e0f0cee481291ecd250d12177492f8d5b186e3fec7268cdd1cb244bc9028c03239639b491e4d5398e6356a692cd251d121a8a692c6a11a4a354c6b78fb324be3ec40a2895b23a61ac43518e4f1ca22d546008e59251a2aec8fb85f50bee234c8e090211bfa44728e0c6a321d21ac472c891b1922470434d909f25a21a9449a90e325921aec92180cd015e39bc6bb880511723fd2692cd531ade497c3518e4f1ca2300472c928d0d4247dc6928dfb238236ac34d908d062e10aa6fdcc9123ee1a8c72c91610d362e2c721908d1bf534966928fd31e4a1aec5d68d8323252f263588e6d23961a6c83892bc9fef3fdc62c8bc89aa71a8478a8d5324be475434d8fb11ca21a8c05691c124563fec7218ba1204234947e98be502a233fc6ca8d029aa7497c6c686a11aa61b4494b801d1b554a5e66e86a11e2a367c94b88d31aa6081c107912f1802033c45c8d6f24d643a43688abb114a246c86f86a31b56390c8e0880500be005c0a08d251fa642bc7bd895b1efa2d549214d5399ba1a8478a92971576497c34d83171aa636347d8911523a639448ea86a31b3e083c91f86b1239639b460091d120023a0472c80d7216e36ac72191f7171632448108d251fa64474792843f086e17d46b38c251a31354e3508f1524be354c68f80d720ca47746b791d1226a49aa832d25f1b19354e66e86a11e2a497c6a990651c463f7c6b78c011b3e4a4493580d705b605146258da0a0cb33743508f151aa61a6c18b9297091612248328213040e477410786b11ade3004740906b1cb2035c8fb8dab1c862e2c64890211a4a3f4c3528f250d764b445d68deb0bea465c1215065a4be363294bc6a122b74a348ad8f15225d470605691c09d0b15ec3498e0a9f8f3f1c22e8e84a4c333648af8dc31a5623247b189271ed23d3c7ad9261252d37767458ddc9b933364664915f1b8634ac44c88ad11923d8c4938f691e9e3d6c64c9255254a4a5e9598edb252e429a964c6a301fe390a88ec6a51ad210b419086af223a359c96486bb095a3722964c6af223a27a492f8d8d041e3ec435092c905c2355c8324d1fa4be30043508f150d46347c34d8fe7225e427c358821324be36327f3d25f1b3e3632707ce0f1fcd4a4e3508f151cb23004350925f0d46347c34d91d59b1a47546cf92929bbb427c8975293a52644ba68fcfbd1dd21a8472680ad028642da85fc573217d497e92f86a2a40348047f2525fa4be1a82878c32113d1354e8e884851c45497e92f90df1992354c14382850d62286c58e90f10d763acc68f86a512663a3c74b8ddd1132))) (q (q (ReplayFast.packedGroup 6 0xc5c69d8413082a455c8e985f51cda472c34d909f17923f6429a82fd1bca1afc21f8c9aa1bb34942ee891b19b22aec34d8e8b21be332492f8e59100a2d547d8911523a639448ea8e4f0d62286c8748d6f1d8641c464c8ebd114a3ba40a290dd2172348c6e292a50d4a24cc695915f12b6231c4568f7f1b223cf46e68dc3257e3d8c93389231dba1aec7598f5b124e3d5c7c08daf1e9249cc7688cb524b642cc4ee92b31b8228548948dc71e193fc692f8d251b561a6c35085dd11a6246c66c8e8b21be332488a8ff120022d548e98e5123aa393c4ad86b1143643a46b79071114a437485c8d2b22be336c4638899257e24ac7b188ad1ea6249c4618f5b24de248c7ab927324b6370483c8e59253a3af4774880518c624cc64c90eb254a499c79e90b313ba3b7450a8f811b8e3b4465d8a11254e31bc786c6a5089a39b48e5831715763c34636863f20aa33a493a4c6f9976286c3588abb18de44a483d8b1d1e8d41e66d58d250d361a8492f8ff123a61ac48388e8b23aa41e473691cb1436393c8a091150bba48f418b891b214237f46478c75218e2fbc40286a51812105469d92bd22ae104c7e184430a6a3f6435f82fd193531d67918d6f0bea31d43528bef21c6474482a4ff1a4be44546928dab0d36177491e83171d163fc46b78c2104261ac4838909f1fbe42fc85585f5245e1a945f790e121c647448e38bfb0d7548be63a8f0d0c4218fc7f450ab9a4a497c6d5869b0d42177491e8e8b1fe2308410986b1213e3f7c85f90711436083c73691cb1ade445418b891b218e2fbc7d8880522ba1a9460490ab1d8648bc7378c49188a05147e18d61214240ec31184671fd1431e3508c2104261ac46b7925f222a349418b85dd23a23ecc8e391c9256237f486390ff1896390c35d8b8b0282399c70791979dfe465a610d25f1b193fc669283171d163fc46108d0e9b571a8469288d30d4602b448d90df1992497c6d58bef16aa36347d888a5100a1a944998d9f1a563a5c747925919322264952892b115a23246ee8d6f251a472c7368abb1bea3a441098a1b181239347b78d7f245e3b0c5ce8e1f15523bdc2268c9d0d761a2431d8d3919d227a46db9242993b349477b844d0d4602b46d5925f12362fbc4028d8d1b3e37749468df51d22084c50d8c091afe3dbc7d886a51ade48bc7618e4d173a387c554895b193a2aec73691cb11a6437c66488a522be24cc6958e8f113222b44648f63124e3da47a78e9719324a946c889231f0a4a6492d8cd91b863d6c875926713ba2d541758d1705ce3acc5878b1d1e92498476d8a03140238cc83e8ce30a063c441b889e90afe457277bc6a3015a36ac692925f12362fbc4028d8d1b3e37749468df51d22084c50d8c091afe3dbc7d886a51ade48bc7618e4d173a387c554895b193a2aec73691cb11a6437c66488a522be24cc6958e8f113222b44648f63124e3da47a78e9719324a946c889231f0a4a6492d8cd91b863d6c875926713ba2d542ee8ef70c761aec7598d1705ce3d245878b1d24c23b6c5018a011c66338c28189e91d1a386a77bc6a3015a36ac692925f12362fbc4028d8d1b3e37749468df51d22084c50d8c091afe3dbc7d886a51ade48bc7618e4d173a387c8958abb1cda472c74b893311a6437c77b8c93163a3eda649ce6d23964a346b786a50bba40542b9857707160e441218c931fd63c8c7038413082e105482c913698134a3455d8e6d2396437c66488a51a561a947478899115a2324469925912563a5c64c92a512662d542ee8e59163a30247db857f0aee0e444f492cf1e4610b42098417082a416483e8db72486482c4ad92611e923acc8638dcc9f6f326474788a516aa17746648fe91f6e1a2435d8eb3241636bc7a4895b1b924a1c5018a011c6631e4281910a98132c7472c928d157639b48e58c0921be1a9474b8c991d1e24cc4528b550bba234c664863b0c821aec759920b1b5e3d244ad8dc9250e280c5008e33206e140c746910b085a31e463d83911e223e3c5bc4ddd9bea1a8c6d58bef0d4a34942ee8ddd201618fc2bd925f015a2d5488a88a5100a36346cf90f31e861aec9058d53225e3e7c895846d08d6119c72c91b90862383c60790589aa71a8c92f8dab1b1a367c6928ddd0af61a4c29f85b30466084c2ee900b1ace2fbc35290ad1d0a02b45aa9115114a20148798f430d76482c67291671f8a31747c98d531cb2425482792dd217a401a6a9ce4d245e44ac7078d531ca9377692f8dab1a4a1a8c0568bef16aa445445288051b1a367c8798f430d76482c4ad8eb31e92246c55d8df5042636bc6ee8c1f19ca3f147c98b1d11a6437c664915f126634ac3528e8f113222b44648f63124e3da47a788051d2e32649528d9112463e1494c925b21d6499c8598a151436371c66c8dc31eb627749548dc9242e280c5008e331af2459c66b8da50a06190494a4c1f91a6437c66488a522be2fbc4998d2b0d4a3a3c44c88ad11923d8c4938f691e9e201474b8c99254a36444918f852532496c87592672166285450d8dc71bba33646e18f5b13ba4aa42ee912f22562c7472c8dc9242e4a1c50185f7183e144c62185770c623e3a621cbef0d4a310c8f58c931cba193c32b8fc69e87349446990df1992246c8af8cd91266370c69586a51d1e226445688c91ec6249c7b48f4f1eb63a5c95485dd0d46) (ReplayFast.packedGroup 6 0x3fa266accd525aa3c127f8c6a31fe21abc1908d250bca15fc92f86a119b235bc86f91d124d6471c8e48c3b1bfa390c0a092b118f63e5429d91daa5631abc2f292b1238e474c85b86b11dfe3e6286fc91b11a6437c66486a11fe21abc69285e51f6a33644528d2b24b224ac6b78321157615fc4f3925f17de20148ae86a512662d547d891d31d2e3a3c1b386b114364aa464c88990a7649bc95288ad1f2a248c464926509ba136c7c2892720ae39748758f69206e499c94c8db72486371c72c929d177e4b1463f4cd991a61a847f886af064234942f28fb51576246c66c857f13ce437c664925f251a2fbc45288051d5238845fe8c3322ba1a944998b551f62474c695915f0d36339482b8e5d1d2e3a3c85386b1143649646e180ad1f8a4aa464c88991d6614ec81b892b029a49bc95288ad1e923e544ad89231192499426e92bf1f0a36dc4938f5b21d64acc7b49267247649cc8b2528d8d423fc43578d251e2a38827dacfb5251a1a8478a8d251fe238843574fb59f6a4a346928ff10d5e15fc92f8bef1c421a941908ea919ca406c34d91150d4202b48058fc50c7e33c4233846d08d639642178e4d18f2423c0a48e0e9f6b3ed46924ff18d461a847f8925f20e21a6c05a8e9122222fbc8ad8cdd1b1a3e447fd8e591bea08ec7744df59bea1a6a888d0710d363a447f8925f2222178c05a923d033e32bc6fa8d2511a624cc34988050d4a3a5c48d88a51d1e437c6648c99201618fc91d905321d6499c69588c71ec6249c7b492992166457c7a7925b19b249644958f531eb64a9479e8edd1f0215ec6a28eb30d7642b492f8e85222a4a3458e853f0b6608a46258b5523a6482c50d8f4912b63b4465d8d671d5e42748b38d691a1231747a286351caa3f7476d8d0d20b22c44682861d1875359e6b3869b19ba44ac72c9095209e33c48038c31241a183c7ce8ce51c7d312e692863f0af6497c78a8c4b1c86456c8ec92df19ba41fc7074e91a4be34947f890710d3602d488885e3247a234c86f8cc9114a34ac48d8caf15763a446fa8bf317de2d547d8911523a6394440286a51266286c8748e8f1932226495492a5115a49bc46489231ec63e1449390eb1ed2499c94c8d471e862efc72c8e6d1b8e1aec31d84ad240a35b488d4dc7a1be3324469915f1a5623247b189271ed23d3c92d90b3142a371c66c925912563d4c7ad8dc1163a36bc15e895b23063b5c7688f491f023acc76e8d6d183139b673691cb0d4a280c5008e332252455c281842d1e220e242548feb1fca18fc8bc4f439fe2497c838869b2222229486f8cc912363494469915f126634ac3528e8f113222b44648f63124e3da47a788051d2243a4954926f12463e1494c925b21d6499c8598a151b8e336492c892b1ea63d6c6e089dd19324a946fa85e3016a2c740cf8caf1e861aec7598daf057a3d244ad8ed7140640dc6bc920d064227a46b4912f19ba44ac28a85111dc639643158c91219e3bac7e78edb1e7a2c3c302923a9ad31a948948d69206e42747f0917308c644ea6a3d1d31436437c664891b11a6457c5f789331a561a947478899115a23247b189271ed23d3c40292a924de248c7c2929924b643ac93390b3142a371c64c92a51b1a2d5458e8d6f1a8e08c47b7912b1552256c7578ce51f8a3e4c7f090a71d663b5c7a44fe1a13a1a9481b912922ce39746b486411fc12fce838869b1bea3a4455d925f1a4a3fc405a923d11a6229448d8caf1e2a2fcc721805f25be42bc4ad8f23225e33748958ffb1cb22ddc6a48ee918b638646ab8e2113d244bc77c9081100a437c35d92051ada181c304923b16aa40cc5bf92429dd3497c838869b1a4a3fc405a8e4325be312c657926b1dd2438c35d91151ada423c70750e3a4d63ba492f90710d3634947f880b51c864b7c6258caf21c631945cd4f23a4be41c434d8d251fe202d472192df17e6017c6258df52222178c6578d6f239639b48e8926b238e3c8c1898c370d76438c73386a5240242dc7038c86986f44549028d6d1c1e30dc7c64f23a38e312c2f192b11e46465c90985f520b241548718c64a32f471c2f19197180641046f951978d121aec85b91971ccd41c67f88caf1a4a497c83891110bc60c5c350923d225a1a4c3448abb1d161aec88a91d31bea35bc8e58e6d21c6427c78c86a5256247248e38c74a25b497c6928ff120e202d488885e30d4248f418b8caf225a2aec7458df51ade3c6472192b124d6471c96f8bed209d3c6684f8e6d239634943508317195e497c5f7911523a61a945df8e591e32428463acc7505fe3c825dfd1d314363ec45df90511d8541c6692912d0d423fc4692925f15763a2c8388ec31f62474c3588a1b177e4146587905123f93a2e745925f23a941c692f91d30d42396492f923d20e21ac25dfc8d321be332448d86a1114a457c66c8d2b24b224ac7a98e6d239635bc0578bbf195e3f0c7618ebd100a48cc7748b9d02861a944998f6316aa3ec44ad8e971d1e249c70f92bf19324aa49528f6915523d6c9379273124627847c28c7f196a495494188bb14062804719863f0872447a63fcb1d24863b6c1758c7e9fe33fc46928dab225a1a6a7f8c6a31b56497c35088d3247a3fc486e907123a61ac2838c69b1a4a0c5c2ee8e8b24be41c48ea8d6f191e1a9487186bb0d12300a647c69b191e428473691cb20e2)) (q (ReplayFast.packedGroup 3 0x1a8c8008cd51d1242347d98d6f1cb23c54190925f25da45246fe902f028e3ec2846cfbd0d4633547448ff10d4e497c976908d1c8604fc7d852ed9cb24bb27dec6a31e2a33547448ff10d4e0c8492f8fbd18023e9c80a8fb1058204fc7218ff71dda1a8278accd51d123c543504dfd8d4637f47214cd58d463fc4353925f0d42177466a86a51d2e15fc90586bb0d12351274bc6a11fe21a9c35185dd19aa1a9474b8e8f24be393c84b8abb0af61a4c6a2920b0d75393e92f8e4ea12f497c7d88ff10d4e0af435d909716aa490a84bcff10d4e1a8c35085dd19aa1a9431d88051266425c469891b114a25745dc85770d12) (ReplayFast.packedGroup 1 0x1a7435c86a119aa1a8c7448ff10d4e3bb47de86af24be39ec85a8c591b46464464a4fbd8d423fc43538fbd0bbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000000000000011012000000000100110002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000000000000011012000000000100110002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000000000000011012000000000100110002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 116, 128, 169, 172, 180, 184, 241, 252] 0x1002000000000000011012000000000100110002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)

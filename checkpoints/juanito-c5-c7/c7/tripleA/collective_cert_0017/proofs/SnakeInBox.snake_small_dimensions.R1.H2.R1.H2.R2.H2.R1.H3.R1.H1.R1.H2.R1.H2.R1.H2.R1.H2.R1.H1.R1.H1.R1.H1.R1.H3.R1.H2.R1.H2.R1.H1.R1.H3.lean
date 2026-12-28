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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xcb58f240)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x125643274)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x1706d95b0)) (leaf 0x3a05406805)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe0dba24c)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x142854)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10d613266)) (leaf 0x1da3346584d)) (.fork (leaf 0x15a27446885) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0xd65a5348)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13065927a)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1025fd260)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x2b3)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xecdd2254)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1488e0)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x118e2a26c)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1422644b895) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 33 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(start h 1 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0xd1d9c336)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x13c848)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfc5f125c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1816fb2a8)) (leaf 0x15a2ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xe6dc6250)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1458da)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11361f26a)) (leaf 0x1e238468851)) (.fork (leaf 0x13a2644a893) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xdc5b1360)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13f84e)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x108e0a412)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x2023fc608bf)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf25dd3b8)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14c868)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xa212423845) (leaf 0x11f637270)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1762744d893) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 44 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 25 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xced96242)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x128e4a276)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12e8ac)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x1528f4)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xe3dc024e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x145e84286)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10fe18268)) (leaf 0x1de3446788f)) (.fork (leaf 0x1a22844888f) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x12581a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13365f27c)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x105603404)) (leaf 0x19231442845)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1822f45089d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xefdd8256)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14a864)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11c63126e)) (leaf 0x1f23646a899)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 8 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 14 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(prev h 24 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 18 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xd45a1246)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12d6534a4)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xfedf625e)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1887092ac)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe95cb252)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x150e9a28c)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x11562326a)) (leaf 0x1b634c49853)) (.fork (leaf 0x13225c49817) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xdedb624c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13a66d280)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10ae0e41a)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1922a44c889) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf4de23c2)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x14e86c)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x12263d272)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 39 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xccd92242)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13b846)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf8dea25a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x173ee05be)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xe1dbc24e)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x142e7e284)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10e615266)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15a2344280d) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xd85a9248)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13165b27a)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x131832)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x2bb)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xee5d5254)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x157ea8290)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11a62d26e)) (leaf 0x1f23646b899)) (.fork (leaf 0x1b22844c897) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 8 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 14 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(start h 5 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xd2d9e33a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12c6514a0)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x12f82e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1558fa)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xe7dc838e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x14685c)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11462126a)) (leaf 0x1b635469853)) (.fork (leaf 0x13225442815) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xdd5b3364)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x137e6827e)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x109e0c416)) (leaf 0x1d636c668cb)) (.fork (leaf 0x15226444885) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf3de03be)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14d86a)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x139842)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 9 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 38 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 19 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xd0599244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc214427849) (leaf 0x129e4c276)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xfb5ef25c)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1538f6)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe55c3250)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x148e8a288)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x111e1c268)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xdb5af35c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13466127c)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x107607262)) (leaf 0x19a31442845)) (.fork (leaf 0x18a2944a885) (leaf 0x1e23b4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xf0dda3b2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14b866)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x11de34270)) (leaf 0x1f23644c859)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 9 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 15 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 43 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 12 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 18 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xd55a3344)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13d8ca)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x130830)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x18c7112ae)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xeb5cf252)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xea19431825) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x116e2626c)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ae2644b887) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xdfdb824c)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13be704de)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10c611266)) (leaf 0x1a23346584d)) (.fork (leaf 0x15a2744688b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x12d8aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14f86e)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13a8c4)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0xc958b240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x121812)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x126645274)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1736df2a0)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12781e)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x10415f) (leaf 0x141e7c284)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10de14266)) (leaf 0x1da3344684d)) (.fork (leaf 0x13a2344280d) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd75a7248)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x130e5a27a)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1035ff260)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x2b7)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xed5d3254)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1576a7290)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x1378be)) (leaf 0x1c23646b899)) (.fork (leaf 0x1b22644b895) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 8 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 11 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 36 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(start h 3 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xd259d338)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12be50278)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x181efc5f6)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe75c738c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x14ce9228a)) (leaf 0x1fe3ec7787f))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x113e2026a)) (leaf 0x1101d1)) (.fork (leaf 0x1aa2744c895) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0xdcdb2362)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x136e6627e)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x10960b414)) (leaf 0x1d633c668cb)) (.fork (leaf 0x14e23c44887) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xf35df258)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1656c3298)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11fe38270)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1762744d88b) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 9 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 28 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 19 2 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x122814)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12964b276)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xfadee25c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x17aeee2a4)) (leaf 0x3a06c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x128820)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x144858)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x110e1a268)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1a626c4b893) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xdadae24a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x133e6027c)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x106605262)) (leaf 0x1aa33462885)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf05d93b0)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x15e6b5294)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x1388c0)) (leaf 0x1f236464899)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 12 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 18 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xd4da2246)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xea15429815) (leaf 0x12de544a6)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xffdf825e)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x10317b) (leaf 0x15787e)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xea5cd252)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1478de)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13683c)) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ae27c4c897) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xdf5b724c)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13b66f280)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1338b6)) (leaf 0x1a2334658c5)) (.fork (leaf 0x19226444809) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf5de4258)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x16c6d129c)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12363f272)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1422744d88d) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 22 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 53 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xcdd94242)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x128649276)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xf95eb3d4)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x176ee62a2)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe2dbe24e)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1438d6)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1348b8)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15a2744680d) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xd95ab248)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13e84c)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x104e02262)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x2bf)) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12b826)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15aeae55a)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11b62f26e)) (leaf 0x1c23646a899)) (.fork (leaf 0x1b22644a889) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 8 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 20 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 24 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(start h 7 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x123896)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xb215429815) (leaf 0x12ce524a2)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xfddf425e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1857032aa)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1298a2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14fe9828c)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x114e2226a)) (leaf 0x1b635c69853)) (.fork (leaf 0x13225c49887) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x12689c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x140850)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10a60d418)) (leaf 0x1d63346588b)) (.fork (leaf 0x1922a444885) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf45e13c0)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x168eca29a)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12163b272)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62744d81b) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 22 2 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 52 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c03803) (leaf 0xd159b244)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12a64d276)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xfbdf025c)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x17e6f52a6)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xe5dc4386)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x149e8c288)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1358ba)) (leaf 0x1e234466851)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdbdb035e)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x134e6227c)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x108609264)) (leaf 0x10f1c5)) (.fork (leaf 0x3105209411021441004) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf15db3b4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x161ebc296)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11e635270)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x17627c4e89b) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 17, 65] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(prev h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 12 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 25 2 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xd5da4346)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12fe5827a)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1015fb260)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x158880)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x12a8a4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1546a128e)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x117e2826c)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16e2644b817) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe05b924c)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13ee764ea)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10ce12266)) (leaf 0x1da374668cb)) (.fork (leaf 0x15a2744888d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x16fed829e)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x124e42274)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x17a2744d895) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 23 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xcbd90240)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x125e44274)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf7de83ce)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x150870)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xe0dba372)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x1428d4)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10d613424)) (leaf 0x1a23344684d)) (.fork (leaf 0x19a27446885) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x124818)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1306594b0)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x102dfe260)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x2b5)) (leaf 0x1b23244c889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xecdd23a2)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x156ea6290)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x13783e)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x13225c4a889) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 7 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 23 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(start h 2 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 17 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xd259d244)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13c8c8)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x181efc2a8)) (leaf 0x820fc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xe75c7250)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x14c69128a)) (leaf 0x2023fc5f87f))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x11361f43c)) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x13a2644a885) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xdcdb224a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13f8ce)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10960b264)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x12e23c44887) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x12c828)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14c8e8)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x11f63746c)) (leaf 0x1be36c698cb)) (.fork (leaf 0x13a26c4981b) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 9 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 15 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 28 3 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 12 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 25 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 31 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xcf597242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x128e4a492)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xfa5ed25c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x17a6ed2a4)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe45c124e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x146685286)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x110619268)) (leaf 0x1de37c6788f)) (.fork (leaf 0x1a22c44888f) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x12589a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13365f4bc)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x105e04262)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1622b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xf05d9256)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14a8e4)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x138840)) (leaf 0x1f23846c899)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xd45a1340)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12de54278)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xff5f725e)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x188f0a2ac)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe9dcc252)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14785e)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x115623444)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x16e27c4c897) (leaf 0xbbd70238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xdedb636a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13ae6e280)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x133836)) (leaf 0x1d636c678cb)) (.fork (leaf 0x15226444809) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf55e3258)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x10c16d) (leaf 0x14e8ec)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122e3e272)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1422744d895) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 10 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 13 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 39 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(pinD h 53 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xcd593242)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13b8c6)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xf8dea3d2)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x151872)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xe25bd24e)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x143856)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xd8daa248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13165b4b4)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1318b2)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x2bd)) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xeedd63aa)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x157ea854e)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x11ae2e26e)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1b22644b889) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 8 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 20 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 36 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(start h 6 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x123816)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12ce52278)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12f8ae)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x184f022aa)) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x129822)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1468dc)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x114621440)) (leaf 0x1aa34c49853)) (.fork (leaf 0x13e2644b893) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12681c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13866927e)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10a60d264)) (leaf 0x1b63346584b)) (.fork (leaf 0x19226444885) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf45e1258)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14d8ea)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x120e3a272)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1762744d81b) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 32 2 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xd0d9a244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc214426849) (leaf 0x129e4c496)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x17def42a6)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe5dc4250)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xc216428821) (leaf 0x14968b288)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x13583a)) (leaf 0x1e234466891)) (.fork (leaf 0x1a626c49883) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xdbdb024a)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1346614c0)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1328b4)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3105209411822042804) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14b8e6)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11de34466)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 12 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 31 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0xd5da4246)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12f65727a)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1308b0)) (leaf 0x2023045e841)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x18c711620)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12a824)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x153ea053e)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xdfdb836e)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13e6754e8)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10c611420)) (leaf 0x19a32c6288d)) (.fork (leaf 0x19a2744688b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf6de625a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x14f8ee)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x19616c2580b) (leaf 0x124641274)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13a26c4a88d) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 26 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 5, 101] (by decide)),(inc h 33 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x121892)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x126e46274)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xf85e93d0)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x173ee02a0)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x12789e)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x10aa13) (leaf 0x14267d284)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x19a2b446885) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xd7da8248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x130e5a4b2)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x103e00260)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x2b9)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xeddd4254)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1576a754c)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x119e2c26e)) (leaf 0x1b235c64899)) (.fork (leaf 0x1422644b889) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(prev h 20 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 41 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 36 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(start h 4 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xd2d9e244)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12c651278)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x15587a)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xe7dc8250)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14d69328a)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x113e2043e)) (leaf 0x1ae35469853)) (.fork (leaf 0x13a2644a815) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xdd5b324a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13766727e)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x109e0c264)) (leaf 0x19e3346584b)) (.fork (leaf 0x15226444887) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf3de0258)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x165ec4298)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11fe3846e)) (leaf 0x1b634c6589b)) (.fork (leaf 0x1b62744d88b) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 9 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 38 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 31 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x122894)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12964b494)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xfadee3da)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x153876)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1288a0)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xc217428821) (leaf 0x1448d8)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x11161b268)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1a625c49883) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xdb5af24a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x133e604be)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x106e06262)) (leaf 0x1ca33462885)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x15eeb6294)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11d633270)) (leaf 0x1b23244c859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 31 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd4da2342)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13d84a)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1005f925e)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x104a07) (leaf 0x1578fe)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xeadce252)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xda19431825) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11662526c)) (leaf 0x1ba354698c5)) (.fork (leaf 0x16e2644b887) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xdf5b736c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13be70280)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x10be10266)) (leaf 0x1a23346588d)) (.fork (leaf 0x13623c4688b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12d82a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x16ced229c)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x13a844)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x17a2844e89b) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 22 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 29 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 26 2 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xce595242)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128649490)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x12e82c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1776e72a2)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0xe35bf24e)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x145683286)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10f617268)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1a22444788d) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xd9dac248)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13e8cc)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x105603262)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x63e)) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12b8a6)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x15b6af55c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11be3026e)) (leaf 0x1b235464899)) (.fork (leaf 0x1b22844c889) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 27 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(finish h)⟩,(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xd3da0246)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12d653278)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xfe5f525e)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1568fc)) (leaf 0xc21742884d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe8dca252)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x15069928c)) (leaf 0x1fe3bc6f87f))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x114e22442)) (leaf 0x1ae34c49853)) (.fork (leaf 0x16e2644b893) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xde5b524c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1408d0)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10ae0e264)) (leaf 0x1d63346584b)) (.fork (leaf 0x15226448889) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf4de2258)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1696cb29a)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x121e3c272)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17626c4981b) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 10 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 16 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 13 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 52 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xd1d9c244)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc214424811) (leaf 0x12a64d498)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfbdf03de)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x154878)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe65c5250)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x14585a)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x112e1e26a)) (leaf 0x1e2384688c9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x134e624c2)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x108e0a264)) (leaf 0x1ce32463847)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1822fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf1ddc3b6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1626bd296)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x18e15c23807) (leaf 0x11ee36270)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13a26c4988b) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 15 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 28 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 3, 99] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0xd65a5246)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12fe584ae)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x101dfc260)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x18ff182b0)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xec5d1254)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1546a1540)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11862926c)) (leaf 0x1b235c69897)) (.fork (leaf 0x1ae2644b817) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xe05b9370)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13f6774ec)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ce12422)) (leaf 0x1da3346588d)) (.fork (leaf 0x19a2744888d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf75e73cc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x1706d929e)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x124e42482)) (leaf 0x1c236468861)) (.fork (leaf 0x1ba2744d895) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 36 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 23 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 17 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 33 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c36483a90d95330e41c8843109532ce6598b5d101932ce6598c830ff932ce6578cb30fd932be6608caf0fb533063e987d5197332e43668385071a1b2402d86ce9973015c02f86c907121b3a65eccb5197a22e265ac8ab191a22b265eccbd197632dc4538897108632d4426883b107a20b440f881707821b2a65acb59197a32bc6598c83196e2d7445388431152224465f887d10c632d43ed87ed19721ff44068820997f225c44a886b0e3a21b265cccaf1966320c5ae8897112a218c432885110a6212c41c8cb50fb61fb43fe880d103a205440b80ab07e61b3265ac85310a2225c44a87d30faa02b41fa86cc997b2d6465e889296b322146428886997b32f465b8cbb1102220c435886d16b2207c41e8cad10c632c6428871b10a532b6421884c96b321b443588150e32205a65dccb71976209265bccb716ba203a65bccb719061ffa65bccb3196e1fba65eccaf197932ce6578cb30fb932be6578c810f9132be6578bff19561ecc3da87ab0f5a1e743c487830dfe1e1265eccbd196632dc65d8b5d190621a4421884d10ce214c42887dd0fde1ffc4078825107a207c4108815102e20343fe87ed0fb61f4c3ea80af07f61b3265dccbb16ba204265dccbb1906200265dccb719761fc265bccb3196e1f82659ccb319021f2a659ccaf19661ee2657cbff195e1e7a5ffc79718fe1e6265eccbd1086213a65eccbd196e32ec5ae8c83190232bc41f8841105620b45ff87cb0fc21fc440088111046209440b880f0ffe1fbc3ee87c916b21e7c3d987ad07861b2a5acc79716b21e625ffccb3195e1edc3dc87ad0f3e2ffc3cc4cbd997a2d746418cbb196e32046598caf1956209c4148815102220043f887df0fc21f4c3e587b70f721eac3d0801f0f061e2265bcc81196e1f32640c7c119021f0a65ecb5d197a204a5aec8051916201a65ecc83197a200a641c7f519061fda65eccbb197a1fca65dccbb196e1f8c3f287d30f9a1f045ae87c2997b32f465d87e6997b32f465687d0997b32f465887be997b32f465a87a8997b32f465c8794997b2d345a58780997732b465b87ce995b32c465687bc996332d465887a6996b32e465a879299732d2c5a4877e996f32b465987ba995b32c465687a4996332d46588790996b2d245a3877c996732b465787a2995b32c4656878e99632d1c5a2877a995f32b4655878c995b2d145a1877899572d0c5a08776994f329c5874ca9961a329e3708b0a9937326c4fa4ca5993627ca651cc9b13e1328664d89ee993f326c4f64c9d93d6326e36c89e89933002439d800a992f002439c800a992b002439b800a9927001439a8006992300143998006991f00143988006991b002438f800a9917001438b8006991300043898002990f00043888002990b0004387800299070004386800299030004385800298ff0004384800298fb1b8c36d86f498f71b8436c86f298f31b6c37186f098ef1b6437086ee98eb18f40054c738c76002a638c639001531be31b800a98db18d40054c6b8c2e002a634c6150015319e309800a98cb18440054c638c1a002a630c60b0015317e00586090011317600586070011316e00586050011316600586030011315e2f4800698ab179c0034c538bca001a628c5e3000d313e2f08006989b177c0034c4b8bba001a624c5db000d311e2e08006988b16fc0034c438b7a001a620c5b9000d30fe2db8006987b16d40034c3b8b66001a61cc0070b62001261bc0070b5e001261ac0070b5a0012619c0070b560012618c0070b520012617c0070b4e0012616c593000530ae2c88002985312940014c278946000a612c4a10005308e24f8002984310b40054c1f8856002a60ec4290015306e213800a983310940054c178846002a60ac40f0005304e1ce800698230e6c0034c0f8732001a606c397000d302e1ca800698130e4c0014c078722000a602c38f0005300e1bb800298030d940014bff86c6000a5fec2e100112fee16f800897f30b740044bf785b600225fac2d900112fce16b800897e30b540044bef85a600225f6c2d100112fae167800897d30b2c0044be7859200225f2c2c700112f8e162800897c30b0c0044bdf858200225eec2bf00112f6e15e800897b30aec0044bd7857200225eac2b700112f4e15a800897a30acc0044bcf80120ac40054bcd80120abc0054bcb80120ab40054bc980120aac0054bc780120aa40054bc584ae00125e1c25500092f061298004977f09440024bbd849e00125ddc24d00092ee61208004976f08fc0024bb5847a00125d9c23b00092ec611c8004975f08dc0024bad846a00125d5c23300092ea61188004974f08bc0024ba5845a00125d1c22b00092e860028229000d2e7e0028227000d2e760028225000d2e6e0028223000d2e6610b8000972f04bc0004b95825a00025c9c12b00012e460948000971f03440044b8d819e00225c5c0cd00112e260658008970f03240044b85817a00025c1c0bb00012e0605c800096ff01ec0024b7d80f200125bdc07700092de603a800496ef01cc0024b7580e200125b9c06f00092dc6036800496df01ac0024b6d80d200025b5c06700012da6032800096cf0004031800296cb0004030800296c7012c0004b61809200025afc04700012d76022800096b7010c0004b59806e00025abc03500012d56019800096a700c40004b51805e) (q (ReplayFast.packedGroup 6 0x34845884e7d83061b5273dc3d50d9539e60ea86ea9ba708746e94e7785d631ea729ce530496376273ac6d119be0c240a08c769ce718b43374e5d9cba1ba2738c6cf01b6014c0934e6f90560ef44164e6d868a1ba2735c8cd089a233a734c4490dd9387e3678e1f0249399e318866e9ccb1c040594e638dbe162c3b185889cc309dc7224e5f86b61b2272ec6791ca9396e0bb862d0dc939660f386fd1a45395e6408cc09c771b340298e3a9cab1ae43744e5384920a7a728c36906b5393e4fb855913f139365048a0b03a207643754e498d9a38547244e4b8d9a091c71c8e4998ee01f405a4e479c86096c1308e1918ee391612282a09c870a8c14f82471c3137d66fa866a9c6b38d47184e418daa385463b814702f938fe03e80851c3137d61108df50db938f61d783bb18f138ee0408dba9c7309141238e149c6f04d425a86d69c6b1b7c3a0858e9c671ba435a875d0d7538c62c586de9c5f1ad43744e2d9b7602043644e2b8dce0cfc1a282a29c530f4c3654e078a861d4429f4e0b9c16381a713ccc501021b2c6f68e25882e1b32711c3050dcd388636f82110e0a085270fc6cf0e06048a70ec5150a321b5409e86d29c37021c03f8e1984e209d463b4e1786e218cc22c4cdb99b6099c05a4e158126025c63b4e138daa05fc5be81829c231934707c33f0dcd38362b2856d0dd9382e0ce85170da938260cd819f0dae381e28d86d29c0b01740584e038b8e173c63c4e018dae03040db4dff84b209c41534dfd813e35e463b4de19bc21a143694dfb8c8631f26fcc5990b4237de10686de9beb19bc3b2866a9be7116c0738df181d231ea6f7c40d0d9937b636583710baa0f426e4cd2d05da37243334deb9bd60cc43744deb8d3a1b9c19586d49bd31b943168d470d2d379e10786de9bcb377c37e8cd69bc71a5c3724de19a8e0c3c3724ddf8d922dc45bd80249bbb0f643654bbf96e22dec66c86ca97532ea45df8ddb96e231da6ecc68f0dc9375e13a8d2e9bab36cc6d38d369ba309d41508dd11ba7167436f4dd1843a0a826e7c16b0da5373618e86e496df1b4c5b98b6f02d5372e0c086d49b93166436f4dc781b603743648dc586d211626e1c50d095e151a6e0c6df043636fe0e1820c9b7b1b94315868e9b7702c43664db983ca1b726dbc6cd08121d1c2064db585da0cfa6d9c6550ca231f26d8c1690da536be0c581bc9a9b11046a64dad860a1b9a6d5c4af0a7936a60c581ba9b4f195c3298c7c9b4b1b3c32584af0921368e0b386d299a31b9435e8cd09b431b2438280270d9136666cc8a8e9b2f365c56e4d9f9b322a426cecd991525366e6cb8ade9b332a2c6488a8c9b2f2b6464b8ada99c3062c0c98ce09b2b1b4c0c981669abb11b46ae4d9384e2096c1524d699ad22a8a6c8cd691549363e6b48aa69b1b2acc13e8ab49b17062c0dc4d8987c635e46b08c9118ed361e36683ed0bde101a6c2c4b30ccd360e27f86d49b0305bc3694d7f8be61b9c13686de98df1b3c248849b18de35726bec3050da135ee0f686dc9af30fac05286d49aef1b5c20b853c9aeb0c8c19f4d7383d61b726b8c6cf0922126c637864f18f935be0f486dc975f1ba45d78bb106a1338636a86d3097e33826b6c44d01ce1b4a6b5c0f505ce04826b4ca9f19262a826b3c3690862118269ac4731a692fb63678bed17f604925f9c34d17e60d426b2c6950dc9358e334866718ce31b463e4d618bde17c463c4d5f8d6e1ba26aec46718f9356e02986c89ab31a4c3b7868e97772dbc5dd8ba9053d355664a86471aa9355e5f28c7a9aab155c3074bbb85420a7c5db8bbb18ed354e061841b0d993546152872f0541353e2fa8c789a9b112c63e4d4b8c3a189c63e4d4986be1b226a3c6830cf61b4c18b86e89a8b0a7c6a1c26704c61b341c586de9a8310dc2178c7c9a7f0c9434e86e89a7b1b3c0928d3b81de03d463d4d3980ba1b7a69bc3530dd134d623b80f118fa34ce64b8c7a9a63195430c866e9a5f0d443744d2d85de19343674d2b8dae336c29e4d298a7a1b5a693c6c301821b5a692c6e50d2a1dac3494d2383de1b72690c30b0da1347e59f8b4e991332245354d1d991229a268dcc8914cd34666448a64990f321c49b4d17990e24d268acc871265344e64389309a23321c4974d0f990e24b265eccbd119532d665a88b69a1b32d445a4d0b996a22ca684ccb51161341e65a88ae96b32d644484d0596b2223a681cb59111934065ac888a99ff2d644444cbb997621fa67eccbb10f932de65b886099f732dc42f4cb3996620da67cccb31069331e663881a99ef331c40c4b5d96ba202a67acb5d1011320e64187fa99e7320c3fc4caf995e1faa660ccc10fb133c666087d6990332043e34cef99021f125ffcbff0f3933b65ff879a995732ac3c54ceb99561e22674cb410ee9339e371868699cb1b6c2ad4ce38dc20cca670c6e1029d337e0ae86d099bb1b2401186f70049336e21086ca99b30da41b98cd7805a1b2266ac16d0da5334e0c4816c99a31b9433c8690999f06ec36b4ccd853e2ebc1514ccb888a113c63e4cc98dba070c10d81e4998705dc36586e50ba618b43474cad8b32192c3334c8994c232245314c879252321c4954cbb996e219465d8cac996f32cc65b8cc2997732dc65d883c9967331c659881c996f32cc65b8820998f205440b8cc5998a1b341d386ca998b) (ReplayFast.packedGroup 6 0x2ffc72b4d1f967a347a676c77119d93c0e3b98cec994f329c7814ca999523a02653cca71e0932a66548e7e9e233c447864e9d9d3a3a62788cf111e1d3a7674e8e9a9e233c446cd4e9d9d3a365a788cacf1e213a765668e9c9e2f3c5c7894f199e323c52750cea11d3d3c5e78b8d8e9e333c646c84ea19d4235a278bcf1715393c6678c8a9a9d433a8454c4f179e2e367278ccf191b3d3a867508d989e2f29fc78b4f1994fa3c62750ca7b1d4132764eb8c9c9e3f3c7c7844f219e423c6a791cf231e393cd679a8f309e6f3cdc7514f2f9e5e267c7994f3992ee3ce2643cc871e15345e68b8f2a9a2b34547964d139a263cfa688cd111e813a9675289131a1d341e44c8d0699ff21bc67f4caf995e331a679ccf319ed32be6578b5c99e733cc67a4caf995e320a679ccf30fd233c43d78cee99db33b467487869de7092c77986dc9f9334843734fc796762cf468f4e4b848a392a66dccdb0d993d2e7a586ce9c5b0e2c7164ed383163b4a6d7cdaf0dad35ae6b586ce9c0f381c36b4da99b521b5a6d0cda119ad2fce5f986e898ff31fc01c4fc5830a1b527e1c17f0da93f0664680d29f7f05943694fbd869a1ba27ddc5030da93ee62a086d69f6f12643674fb5892e1b3a7d9c4930d9d3ec624a86ce9f5f151436b4fad8a7e1b5a642cc8508213eae27c86d49f5313ec36a4fa789fa1b527d2c1210d9d3e8e0f386dc9f431acc3744f9f88121b327cec0250d913e6e26b86d29f331a443724f978a021b527cac4df0da53e4e26e86d29f2313643694f8f880a1b327c6cc930bd53e2e2c486de9f13326431f4f8799160e7a7c2cc9104853e0e1a786e89f030d543744f7f8b1a1b7a7bec58f0dbd3dee64a860e99cf351c6734f79824a1b3a7bbc1270d9d3dd608f86ce9ee706fc36b4f71837a1b5a6accd590dc93dbe34986e49edb06dc36b4f6b83761b5a7b4c49b0d9d3d9e20386cc9ecb100c3664f6388161b327b0c3610d913d7e1e886ca9ebb02d43664f5b84221b7a7acc2130dbd3d5e1eb86ca9eab00ac3644f5380461b227a8c5630db93b4663a8ed09e9f087410d86670c461b7269ac0fb1a693d360a184bf0da53d2e06d811e9a7f161c36f4deb9bd634fc36a4f498c52187c63e4f47991e16ea6f0c6590cb61bb2768cc691da1351e6a38de09e8b325c1664f4388da191424e4bff97fe1ec2752cea512793d06752893e9e7f3a944a04f3d931a264279dc98d13253ce64c6898e9e6f26d44dc4f35936a26ea799c9b5136d3a8e75189c89e633a8c4e54f2f9d46271a750cea115093a7e74f8aac9d3b3a7456a4e9b9d362b9274cce9915d939fe73f8b129d033a0458d4e859d0a2caa796cea512853cae75289449e5326344ca4f27931a265a792c98d13313c8e4da89bc9e4326d44df4f1f936a270278ecea313993c6e75189ce9e333a845434f179d422a2278ace9f155d3c4e74f8ab09e233a7456b4f0f9d362b9a786ce9915dd3c2e75289469e133a8c4e84f079d0a2cb265accb511913c1673f8b149e073a0458e4cbd997a2382780c6c31ce53bfe238846918f9351e1868d470dc93bf617b82fd18f53bee367805d05da047a77ccd21060a1a3a77bcd7d1a421a3a77ac45b182e1162779c5d70d9536163168d849de338dc31686669ddf18b425984589ddb38dc31684589d9319e46f14c198d9e3aac24a8c191d9138b63668cb9070e38b2758ce5b1d613bae6d98e729dd30dbc1b386ec9dcf1b2c22d84c707b13b9633c86e89dc732e402984070e961012770cd4d18fa10c422e4edf8956199a76ecc6918f93b6e0c986e899a7334c3694ed982461b3a76bc173031206f276acebf080d3b4e0c4818d0dd21b4c33c86b69da3306c63e4ecf864e31ea766cd710dbd3b2e11086710eaa37d2764cc7518f93b1e37483230da93b1602a8dc09d871b4c25e83af09b53b06367843507023aaa75fc3e107d231e26aac43b1aa93af636f80591b813aee06d86c89d7312e425981bc9d6f0d743644eb599720e041c58dc10d913ace0ca85270da53ac625586669d5f0c841a84ead8d92008c37c80289d5712443674ea98d960f541e98cc51aa61d2c6dd4ea78d9e119c24c4cfd8d9610641e88e2919770e9471e4ceb8d960f441ec85c90ba2302c63c4cab813631da65fc13d02921b4c33c8c819a9a1372660ce190dd12d664218848997b32f465accb516b232cc6638b5d190632bc6608c8117fe1ec43d687ab06e61b2a5accb59196e210c4244b5996b2229468288a3197e21e25ffcbff195633a43b9877119d61e0c37d878496b32d6465d8cfb10a6214467e886b0e3621b2752cea50d9e24ec25689389d4b24e471b893a9d473a8c36a8ea50dae27140c689c29d473a8c37489c50a4a270a752c9c51c16270a751c9c51c12270a750ca81191e2a0a74fce9f0d9a2aac1348aa89d3f2aac6bf8aa89d3b2b4464a8ad29d372b8c3188ae09d332ba464c8aea9d0b3a1436a86e7165234fc5934e85965237ac5934e7f9cfe1b9a740cb1716323a046f0cde10dd13a067408e850dc92e9636680b301621c5414f82a3199a2e945e18c769d2f351c33c8d2e9d2b27dc2a789f8973b2e845cf8b9d1c913a4e06d81209d231b4c5db8bb502c93a3e36b80c703713a3626d86d29d1738f43654e8983721b5a743cc9318f13a1658b830d16313a0e59b8b389d032c5c6a38b189cff))) (q (ReplayFast.packedGroup 6 0x36ec65c80550dbe192c80686d5203e35046908ef91bc60f3c635845a9b4b1b3c816c421083e105c36682670da238ec364902f0dca1b0c259862d086210ec8168dd31a42358a724d02f0dca14dc7248507090e1b5419186e90d863bae21b842f1dd53d1632e8f449c931b94210841f082e1b3413386d10d9e38ec364902f0a6e1b0c3168431087640b46e98d211ac540b636682670da20a7c7798ef89c7338e4337502f8dca1b0c368841f082e1b341338421205e12bc8168e491b4a1b7c6908dbd0dba403c10d8bc1053e2e947798e531c9632e46328621203136967168da49c9340bc37286d1083e105c36682670842141c36a832906720c247248ccd1ba612bc3618ec50c963612762c6df2022385c3648ec50db940ce5ee8d7aa05b105c21086cd04ce1b4471d902ca063374c10d86670c561b72817c6e50da2105c366826708421b3c71d90110d9140b637290110d9140ae69a8f78a0531b3402e821b1749409e33c8e8ca04b353422d50238daa3d347cb50219c7a1a04746501f8d9e19142368fb0a03b2e2c6ab4fef99723fba80dc13f19bd406663786d4a02f190463e50159566400c55a4c659bb231946b24e5598fa36cc72a4dbd8dca17546de4e558cea3952809ce170db9400e2fe900297732ee46c0501186d23bba6facafb0cba2be271cc7690cd1403613383230dd236cc8068e391be9403e152872b0545336e2e88c789beb37d414f4e65882e1b3413384211cca336a806c6dd0c56165c3394fe78dba175436e854d0c560dac7f34d639ac6378a805cb7d16ea3efa804c67f1edd401e2368c7ca00b071c63b50038bf631e25afcb5f001a1baa800c3ad18f13ffe51c856b146d3fe650d8a1719d23fe27fece1905493fee30c86751bc53fe65178a2b148a29047958ff79e1629d45398fcd16ba2b147a04d399a721b327fac50f0a323b1a7f9c4c51a4934e66e985971a722e927f8c31f064e1ba428a86d49fdf122c7ba4fed8a3a14447634feb97c631ea7f4cd3f1efe30ec6258c789fcf165c7a84fe58d960dc47144fe386fe1bb27f0c43b1b893f7e5128a3e995f289451d4e7f93fa283264ec9fd1425367e6cf8c9c9e5f3cbc64e4f3b92be3cea79cc95f1e713a6e74d894e9d4b3a944a74e999d3223f2684c8e711f93c5674c89029d3f239c4814cf39182234a683c8c111b13a067408d0699ff33fc6834ea39d4633cc78ecf1d1b3f367c6c7cd8f1d3e3c5474dce9b1e1f3c3c74cce991e1b3c346848e811cfd336e20b8cda9d032d647404ed79dae1b5a5ffcbff195d33e65ff8cf899672ffc6594fcf97fe3f3a751cbff1d4533ce5ff8cf29e3b2ffc78e4d9f97fe367a6c7cbff1b1d3a7e5ff8e9e9e2b2ffc78a4e9b97fe3a6a787cbff1e1d3a665ff8e989e1b2ffc7864d0997fe342273fcbff1cfd3a065ff8e809caf2ffc72b4b5997fe2d627e8cbff1fa13f7629686889fb71a842ae4fd983420bca7ebc28701213f5619b83349fa70cdc0544cb7866e041a659ccb3196d3f3e659885a9fa332cc7e84cf999f23f3a72bce5710ad32be65788569fa3395c42e4fcf995e21725acccaf16b13c1e7838b32998f331c5994ca79602329a687cb011a1d33d657f8d0e9e233c4457b4f419e822bda78bcf1719e93cfe79f8cf49f9b3c5c55e4fcb9e7e2af2644ca4b19113cb65258f2c99d329247964cef943e28ca678ca1d14653c7e50f8a349937326c5034f319e62281a792cf251e3d36766ce8f1e9e373c9478d4c839b3a3c6a782c95912dd34164ac8970990f24346434f13921a3c4a65eccbd11e933ee67d8d04996f32dc7824e579cae211a657ccaf108d33de59a8b3899db1e146764f038f0a3c0a74ece9d15e93c6678c8cf699eb3c6455f4b5d9e322ae2750cea1156d33de7508aba995f32bc4184cb3995e32ca72bccaf1cad3c1e5928f06998f2c8c7834e8596423a12653cb09194d343e5838ca699532c146544f1195963c427a0cac91e213c5e53c8f169e7f29dc78b4c8994be3222796ca5d1911347652d8d1c9e57296468e4d1b94ae346a785ca551a3534665298d189e67294468c4ea39d46283a679ccf313fd3a8e67989fa9937279c64d4f3193ca326a652c9e31949327e4f08ca49947277c6514ca193ba328278ecf1d193d32764ec8c9e99e733cc64e4f1d99e6276a78fc9b31e3d3c6e4d88f1e9e4326bc7904f09935a3c82791c9ab1e4536664d48f229e6b269c79a4f37934a3cd26cfcd9f1e6d3cbe4d08f3699e733cc7974d9f99e6268a792c98b1e4936764c48f249e4f261c7934d69930a3c9a794c9831e5136464c08f289e7725fc79d4f3d92fa3cea6c7cd8f1e793ce64bc8f3c99e733cc79c4d8f92f633ce679895c9d3f2584679ccf312993c566798950990f24946434f13924e321a68bc9231a2d365e4908d169a2b247c68a4d9b923a3452689c91b1a25344648c8d129d373a6c6884ea5922a3442679ccf31d493a6e48b8cf399e623ea787c8ff19e733cc4724e9991d233ce67988d09e1b2354679ccf3117d342667988c29a1b22846864d0b913e342a73fce7f1a11341e44d8d0899e733cc6834e7f99e62272682c87b1a093c1643c8d049a0721dc6814d0190ea340a740ce811a0133fe4388d0099e733cc67f4e8190e633ce679885496b333cc42c4cb399662d6267cccf916b133ce4228cf3105d395e679883297ff) (q (ReplayFast.packedGroup 6 0x446e6058c4f18f13b463168cac9e9f08747a78ed10cd534b669682ed22331b3c2588fb6a1ab1b742a690d4a22f36146308d62a22b0bbc33751138d9a3afc7cf51118dca1724887c6811a49443618286e6a21711ac23286eca21301541358dbaa20f351c33c8d36a20b12cc2a34d5797ee355a881c3050da144063278f7aa1ff1b347b1874f1ec943f636583a321f93ea636a8fa70eb63ea287ec3691ebd43ee65c838b1ee943e60e5854f0db93d1651c856f146d2d565bd8f54a1ef0c7c63d4cfb899e3dba5b0cf9d19ba2d8437550e1a1c21b42658c5491e8d2e667998d19195f42b46574b5196a22e643754f4d82923d3436a4cbd996a238c65e4cb3a15632cc436886b196233ea856ca4d215a293a71bca951de62a5a711caf321122bc265accb5214322ec85088bca1571b2c3d683730f5533ee7e78cfaa0b3416485586dc983b0da421a8458a1cf19e469250b1a0ae42c436a4edd8c823b7471c4b858d962e1432586e70dbe0c1469086e51b7a1b74873862d1bb12e165c280810d921b2c60e86cf06d2388c71b86e51f9218b47768dbd1bb23bd463086dd1ac6439c87b4b858d962e1432586e70dbe0c1469086e51b7a1b74873862d1bb1439e2e985d921cd2e163658e23183a1b3c0998e37026242243728fc90c5a36f46f48dd91b8e1b742e985d921ce1b7c3b486471c721b9c6b183070612099c6468ef51c1e403c14f837306d208643648053016e3e947a98cd9177e2d8c5c28bfb03c2078c7fe86eb18f61ba45aa8f44a1ef1da436f4d398b3e34e287ac82b1ca620b27f5cbf51fd5359e6a68d66a1e727dc0e589f8983f117c22d906921421b2402a8c1ea1e3134c6658cd4a1df03fc36a50ed86363762875cd091d49307e1b886dd06d2307a7e8c8431fa143a65ba8dce983f1b240408e5586e60da436481c31ea5406e06a901a9bcf379c3938f5a983b1b9c18286cb0dca1b9c8448c1d1df218b437250899a5a1b9a60ecc1d0dca174c2ec85d50dba439c36f864b0c82191c84486e70d92099c6908e0f054a37ac72a8e5b02e6378c36983691a9a19fc60f845c9cab42243648f6d03823acc1a28e5508624042873c21b04ca0a7a601c3710db9307618286e69cab39543744c1fa14210c477d8c7d0c821b7a60dcc1b183e30742218f6118063eaa872c85307de2142871cfa718263e5a870cf4d19bd437e36a8d5d1f2d43766f187671ac9436e5f08cd4a1b3035466f4eb39c123aca86bccb9213543561b68f50a1a7071436e50d18a121b52702c26b1c093ece3678fb30ea63ec2867c145219b036466f50cb8d9e01647a550c99da2117a601cc030dd9431e77e8d36a18b155c7bd50638daa053483150c39cf23962860c0f51cf942fe0868910a17b282c3948a08a17727dc0e689f8a173064c7b550b783123daa85ac85307d62142830cf371202418479e50b3919e332c4665061a0c2258a858c8f91a6a23da6b5cfa51ad603bc63d50af95662ad4140827f18ed42b651c872d146d35563128d54a15727dc2a889f8a15328e451b81f703e21baa853c61b0c4a31f2852c1930da5428e50581d31411428682684390d9d427e6998efea13b2f645fb8c7aa13736ec38d80b6a13310c421d8c7d1b66186c337509788c211643128d4ca12b11843aa845ca11f258c847509395f233d2848ca3903ea28da843c963210d423e79e8f36a11b323477e508587da4212845c6791bc5422636780531e95332e6658c992015421e79e8f3719413fde64e8a2d148e3cac73f8a2914863fda842cdfd07c6324463c4f598c3219fc6f14bef97de3d62841cd4108bd42067b384811f5141fe6fe8dca9f27353433f8f929d673acc374507988a641e283ecd4d20d1339e51c81f3146d3f762958fdd19cd2ed65da8dce9f9b285c5158a471e5629d47e68f41158a2d745398f0b1482290c51c8a37144e07cc5088c7714160774504507b95662ad4139827718ed41e62288c7ca0ef086436e50758b86172c75f5073828604f47d45071828604f46c1506f99ea41b657d8efd15f141ae1f683e318f141a622f873d08b5419e64a8efca0cb1b540a2906381de39f2830cd1112a5417e7cd8c0f1f25417667a8cc6a0b7042473e505993ee07144fc505791f203dc47b5055838601647a950539c123daa734c4471cd1414671b86ce9c2b1b3470a8f5c97071b4c71e8c79097a3e52669ccd31b9e2d5c5c186eaa09f11dc2398c7ca09b03743684e599cb21b72825c6cd070241261d18f64a08f1b341bd8f6307be0f9c63c504586e63d7a821c6e91c123ef2820ce090dd140fe47c8eff11ed40f636685091d7e37ba81dc6cd0a123afc6db503995f62be418082ff0dd540de51c8a37206a15ac1d583b518f140d651c8a37205a159c3764ec595f6369c57c4ec78a26147c763501984f208641534c658daa03bc0a68fc49cf3073c73c4d4f8bee353a725cf571ca702340448c76974b374c333500b9ada37c2748ce91201631da635d011086210ec6d94fa381d22f7c5f4845b06e63e8a806c0d5201a2f8463d500d82b203546ab8cd49b7f1b7c02c8dbea00f3edc75390069ccb214c04c8850a05b28e42b88a36a05f282c0eb8a089c93373c5f38d809b7f36fc36f4b87970e37c26d2c6d1060a36942578e49205e1b9436186d1083e105c3668267084240b43168435086e10bc3648e650102) (ReplayFast.packedGroup 6 0x259c6c851978a6a465a701ce03196231e28a3cb5d1d422b148a351efa28a3f1c65491ed9d0a2cc282ecb0320b9431e86386e8a28315448a051eb887a3aaa8f4ca6f1ba629b2671cbf919c536c68058db0a3cf33548e38dcea1b3051486c51e58966151a8c5c383223e1b3a8aac6d30d0230d4617915497df2fbc6fb504da09a462c36751cb8d9a3d948e58db6a3c70dd436551e194223c2c5168a409b1336dc7b2809f1b1142de85b86d6a0c31b544cd913b20c146fe2e98ef30baa1b7413191bea3bf37ac1918d82a3bb1724365518f9bd6463a8edc6bd0c5a38e28ecc6d523020c8c0858e0ea3af0b941938e0e9d171b5c6d78f711dae1ba475986d31d16409a7b9c1891ee5378635486a7190a3782764c6bd1d91475636586e50b923d5c6238d249dcb06240c58ee50da5474e37286c123a3174c6ec514f8d16453a658cd611961473e8448e0e96eb2dd46e551cd8642096c70751cb8be23afa8e4c6d319aa402c22f4cd799ae1bf47ce51c79cfa372c6ab8bb706ad437686e86e4a38b422470751c38c5a378a8a5cd7f1c1d31fe63f86ea976f2f0c5db914aa383378c264845ea37f086c14f4fb98a8e3ee482881c0a37b174c77982a4a3771b7c3548e38a37309d415251b7833a382436985270dd140363698e4b1b9d41068c58cde9d9b316462e86cf1a86098c7664faf9a523ebc3b09040a1b7355c86d4ccb89663bbc316843b199641a26f3c6551b66405c310866697fb1ba467b8df520b92fc636f8bf117fa379a7f1c37b1fc53e863748d5f0eda3e826bfcd7f201a1b328dac3bd0da546ce3658e3d1ead46c66b08f64a35f30a437651ad9afe46ae6a182671ec946a67e28bfb1b952f1673e8bc51f89469e51190bd1441469631786dca34705dc25986d6a343354c299919f9d663daa8cec5590d9144be043912e9c831b3c7208eaaa33741442598f6c9aa7354c365518da11246328cccf6d20a312c482851979d663a228cac1732171464e84281891f8946462cc8ef0a31f0c8c86f4e559caa1b728c6c5991b09447e17686de994f1b346bf911298371b2c2e483bb1ead43de7de8f83062643da60bcc171835460e14a91829d3b3a746534d0f9d3a343a65accb511e532ce659911ea31710fc36480e30da1403613786e69aa710846a986d6a1e3351c8784edd8c8e3b726b5cd6b0d9d2f5e5eb900c9dd71d4c7754e9197863a42803d0070d9d36ae6d586d6a29b45343655109a2121b3280dd01b0da1433e86786d0a3130dc43654ba5a1122e927fbcfc91fed3fbe8268fee9cbf1b241d18e5e9ca31b7c36586d1074a413406d8e50a30f154c7bd518584b6383c5e082a4a3071b7405f80c5052e430a8c0c6d503160c8c73e4e518d920e0c7284e5f86d2397a8bfc59d0cd9397e36483831cbd45f6336876d0ccd45ee3168d58a02f191c80b51799de21b92728c5551ca145de1b486caa2d3289c5149169144545d636b84b30d86381a8b9cc431bc545c67c187251f013a5685d8e950dbd45be7508ac6a11b42346d3516d8dd23824697516b92923d344a55169944242f473f516784f21baa8b2c6d31c7a3e42874cb7d21d1458e65c805d1d5545866a6913699570254655515f9a3a44ac539915d9e16346c8568a3ca2b7038c22f515981fe34ca8abceab0e4212728aace3d1f35454e13b9152a04f409c369515384e6400c8a8cc8b18ed453e1e48e8c976b2edc5da4dab8d8636aa8a6c41707463d7a825c6cd082e412a8a5cb7518ed2f9635e86e897cf2f9c5f28d369e2f33a45228f2b14ea29047858a731e2e28f47998a711e323c445638d8d1d4135e67e78cf91af243d28a4c85310a242d46fe86d49a6740fc8948d32a1d73cdc79a899d1e7244ec8754d7990a635e442851479586451674e8afca2431b2467680191e05342e68591209d6f070c0e286c90e7e3ada8a1cb7f1f3945060e686c8a27f2674279899aa27b11f423c845ea27723e423788f6a25729d478b8b5d225544d689a8a0aa2730e9463c513788b61d4c22e51358abe2822899c5d50d9544c612c82710545416609f8cd4a17742ec82c86c8a25f01fc63b512d9e2e3c64895cac51e8141e64679079119944a647c88f7224f11bc08186d4a24b1b54340867f1d7e35747d451238d9638a43a58e7a9a1b005c3644e53958a343c5618e9c9c1b111c2248e0d1a99302680588cc980b30146048eaa9d0f0ec47434e419a8638b277fceff1c813a1e1df8e871ca5321e37286330baa376273bc2e51ced3a8e7b2911b1bdd42ae6b08f669aaf2e246ab4ff78c620c646ec4e638dbe165c7318d3f18aa152463c4b8d9eee2e347ba4e379ba6166414f4e239c4638dc7fb4ff99c4638dc7fc4fcd9c6e388c7e64f199c6e3c62850d0a121563a8a78ed0a121563c726c7d0a12156363a787d0ab21423c3a786d0a121563c3265eccbd190d3c4e65e8f1297ff42ac5ff4cf9a15633e272bd0ab1cad2d668558b589fa342ac7e84f15a156428478a4d07a142341a740d0ab1d0132ce6598d0c9f9f42ac7e74f3f9c6e3cfa78bce371e2d3c467118f1099e742846794f419c463d0274ece231d393f2e71b8fca96bb38dc5ae4ea19c6e3a8274cd0ab21423a626cfd0ab2142367a74dd0ab21423a6a890d0a11189447e85088c6996b32d446f4b8d97e22e3463d511d807a1162736c6c10d861af41528e6d1ed5)))) (q (q (ReplayFast.packedGroup 6 0x47f451388d7245e2842918c62508761162800cfff2001454e559915315692e663658b991ebe173471e5295a52a32f285eca2f217a288a689cd1324613cce7998ca91d09305e71c86dea133413422e4c07895630726d9c62d0d9239cc33386590cb619446d98c072132305c2314b83a2aa2e0a795cf2b243d40de64f9222a003400481b5147942e284450c8a31145649665139258973339ec3a68ddca2bb45745cc9146a4170efc63c4e65921e1b3c8b590eb1cca4912848ca1b145e3cb48368cf5142e42445158c7b148e40bc9055295991e4a4e415882d24860ec463c50ad899e118a8fac62d1b89439642890e523e9322693c8d089caf210c72b522f91d648ba72ec6e90a463972847d08f24453cb67968c89215a2912673c6df149e339a6fbccb91bed4a4648092489e67327474a8a2d148628f48ae8f33228f48849169146a51f18b483e50018772400289ec61d22794a3667a8c8da0da3234762508799de48da878c173027a43c2847cf09193d48be9178901211d4a1e9438f36a2d32be47628653086245a2688cd11210e44aa940cbff25014a2e18386d09943457473f92211732328286cd0d90da14a2669d8c7b065a39f278bc6cf01b63c5a5deca4d177a4a2293fccff24fd3f767ee85289a571b5c6a98d2b0ebe3eb2854c6df149e42a48954fcd949e3cb48368cf50dbe42bc7e64d019a0247f2673cce722554a2651b912aa25b2e645238a4322ba48b47959221243e44b27e6d0911f9a31ea922d24519e54a1e79e9285920249244b150c1864e4302941c0ff18f54a0667f9280a46748cc79752819e5e49fe6799233a4663ce293ed1fd1a02340c436927ba16a2ffa85dd0bb0d9d3c2e7859220a4f333fc679527797e231ea6e0c6df00aa09946e052759e5e342a939c97509a225ca938d05109663a22874cbc321d231da848ca4f0dbe2f3c848906d24c149be791924ea4db20ac743882ca4d73864153526991f203c447b50bb9aba42ea933d0891c1d421e9189087245d495e367905124ae44627e3cb311f8d373677985d31b9932869168e5396ba3a8472951f3a43a23bc9158cf91a0247f446b88eb120e345c913896b1ad247cc91489671b223c8464f92231e2a3c3c689923112c63cf47918ca3244a286c5178f37194248bc50b8a2b148e3cac90f8f131e4a3cc46778f2d1d4a3ce47978e23193a3a545218f0b24422d745628d0f15863a849168b991cfe42845058a0903b248f2932cca1245e285c92d5263a4623444689890f20ae3422930d12b19e9497e63b8e19048a0a9a92ec6c91e0633b400780150dd5496e64e8a2d1d2a49665239258a3ef47dc36450218da6408463c52599912457a92bc7491ed147d68fa8c78a4ab325463d4b8b97122e2c73e52539e6648b2920cf3b248149466cc924f99464892926c8f9209e23da847cd11194248c4847524b90a632ac42852098022459e13d9166a423328c6509225245e4842711ce23193a469c5169208a47b23e447b8101247949266889230a48f366479b923b99463284912923aa48b2ffc67f515991f2456447b524390560efc41652419e6e48fe650922ea47b03f4375523ba45e44aa91cd1f510a148de74f8d112462258c79e8f2319464894895922f194248d679b8f3513363ce482b92339a123a92782ccd7171e3dda66bccd70d913c5e0298f749a1732745168e951482457451e92211e662d749168ac51d422b0c83051699a9a118a830cb031a1d474e372862d23a545ae8b590609d2b3a548b451fda3fa342a8f4d1e91e2d43ae8b590ea9c473a548f48e229f9b47a47e650a1a2d647f474a90a09e3b45ac8fe8f1c9b1f45ac8fe8d8e9e1f47f47874f0da3fa3c3278ad1fd1e293a068fe8e8099ff47f467f4c9b9d2a326a73fce951cfd3cfe8f48f3e993b3a5464e4fcba3d23f2a74cd1fd1d31367e8b591fd1b3d3cc674a8f309d3747f48b58e9a9d4b45ac7524f139e2645ac7824d05a2d63c4c6825231a2d6254a917ce95140148b68f48a70996b32d44844cb399662372915ccb5121548a68b58954a44f45ac4ab52259d2a280a911ce95140948868f48a72a43f47a453a521d9966236a90dc5970c5e19b290cc3050da12ff65818bfca42f28ac5089209948e482290acd531b4a3daa5afc6c906020bfc77e80d716be335a76ec6671dea3b7422d51f590a639948fa5213802e335a6f2c6c916f63792908ca1b1e3e44aa8f0cefd0cd93fe65e98e0ea25747a450d8a17146229147958c8922563fe453991a723c12e1e8268b870966117a907ce0b1f5938167038fad1aa638126fdc6491bf52ee65dc8cd4a41b454c1534c099812233a905ca112413289c8afd1e922bd481e20e86c70a8d2e667ef8b98a40b415c81f86cea2bf290c8af52038daa051c727c6d50126372a722c2751c8932f673790f50da542ee3678c6f0e923eda640cc810da53c4e65a8f1321761b5465e913b122142ee65a8f13197a415c4874cb59966238c65a516ba2d61b4274ace950dba42ec72786de9e27242478952019c32403a8ffcd750dcd32ce65991fd912e354c44a50f399f23404681886b1cca2ffa802c03d177e40147a94e4f9c9e43cc3645055a0aa1b228fdc345201d47e613380b6a3db47b47e351f799da006c78151f587e21b528f9cd9b1a2a47c64879057120142f650d8a2f1462288485e8a149963) (q (ReplayFast.packedGroup 6 0x23ac0ac8efb149a1b7c7e48305201225cc0ad8e8913aa2c7c18382a3165e2b044ad8d590dd23a0c6c682711c32062c1a48cc713362be45818cf51fce40146384fe7a54a275436b86d10dce4adc7b6817312e6256c48886cf11c61b4c735921d243e25ac6b492a104ce4ad4666830924963f3c3658e6f10862ffc68188d711d6241c6cd89671b223c8481b8f131e4a3cc474483051f923564374818b133636649278a1b1e3e2c7c5978e83198e38ac58182a306922be467a90891c3236347b781591df6293436f900902b62b0436e8fe72572165c364912119563d440298cf3096e129c2a48ea9200248da95bc6d10dce1b3c95283051f924ad495082670c5a356437492b702b204447158ccea56f1b4437386cf254a3f24182862d1ab21ba48ca86d3201239ac4b98b1f165e3a0c66392a1256a099c15183091c3209c471f8d8d1a4a2c0c82888e313aa33349258fcf060e2b044ad92b70d96210c65e900517fe116c68184cf11ae448c47590291c76385436f8a4d0d92266c9188ee125194ade36886e7232a1b4c95092b504ce0a8c71f86cf0c5a414436e92b91dda116c26792b7224634e47a852a58c5a1b4437386c31df14666361862d1df14ae61b686c900a62efc05b52b58da24ad436786d701821b2c31692b902b246646e352b98da21b9c18492a1060a4ad436786d701821b2c3168fc91ab21ba413392b90e5646e49258fcf201e38fc6c9821b149a1b7c5819201232a1b4c8048e6f1cd625cc6c68e83165e2c7c663830711c62754560895b200a4a94744818b0692210c36a899b15f249f467a88d711d631c677086c900a634466f280b69dc324444718e6b243a487c4b58d691e1240dc7898f251e62241c6cd89671b2236649278a1b1e3e1b3c6aa90b11dc224047a28d109957116c655866d099e31c48918d4d1c76355436452a58da21b9c95082670d9e4ad436b80c10d964ae4182862d1f923564374872b2372364c8078e3f200a086c36f8309232a1b4c8048f6f1ba6414422d84cf22463aa470a8115254a32aa802c3690d92014c80280b69957116c77a84c3099e132480b91230cda38ec65586c91f56355463a907c96fb1b9c1338e6d19be383c5be811523f14ae636892b50d9e1b5c06086cb0dba0dc495c904d02b23bb47b652b99ba61b4437392b50d9e1b5c060862d0d961b741b88f511f920c146ac86e9232a1b4c804826725723db47448efb02b6065c0c586df21aa152c2a786c900a63c5c73880b71ea633747ce82e516c62dac01f8b8f253e32dc02052b99ba61b4437392b50d9e1b5c060862d0d961b741b88f51060a3f246ac86e9232a1b4c7b7826720a23bb422d84cf256f448c73d8e3b06b21b2295ac6c32569421e81b9086a56b1b9c368862d1df1484667a8d1f998e3a0a5fecbfd1a3d3a0e7418d1e99ef33dc68f4eb19ba63ac2732c95b243a4abc4b58d69120a243c6cd89671b223c8481b8f131e4a3cc467c92a11582340446b88eb120249244b18f3d1e46399490850098c3a4022959c4cf224548a67ef8d1b16ba2b149149060998303046a986d11a563eb436a8e1d028e3302808d04d01b64044364504f981a377292ad255209d4a7e94f86d4a56347dc63d52af920a48aa956c8d7196543161b490c51dc14aae21786e51a82352c8044c81a09a10dc8708c80a42f28646cc8f37145e493c91f8f2d142a485a7c9cb7f19ad4a8636886e725420c1436086e498bf1b4c62f8f92a55319143278d4c9e9323e447b912925053a9e1b88ea7086e10bc6a68f49226d3a9e22c8ea71e914a8636886e725420c1437252a78dae05cc85b4c9d99e648cc64e5195a32a1b5a952cdeb1c1d4a8e734845ea44f489c36752a18da21b9c31686cb0ba63be271ac43b1dc231cc71a529fa09e041294ecb850ccd3d7669791fd97c23e0a7e5d065218d42be5118a1b145e3cb450b90af1f9548a65618caf1d41489e75587571f693c463748f11218d488e28386cea443383c5f58d369d2b327474a4fcb99463f2a76cc8e312023a7c9128c0924f12fc636f8bf105ce3b62947d28f0d91365e36e8a23214639fc7ef5025a18e39ca853d0a7204947468e886e4a41f062490750839a9a420a68bcfe506e234662679136995f494c6578d18a45b382c0d38fac9e230c4c63d4fcb98ee42bc673516f96ba494c8b78fca9e7f3cfc7884fcb9f963c427a0cfcb1e81346668c922ca45748ac68b4cb5996a365a90fd22b1b2d32ce65988f09a0f32cc477521da43a23ba740ce811a0d33fe67f8d0699e73a046794d1d9a3a487a68dcd1b2441329665292229a2f345c9134d979b2e489a68acd152451366e6cd92289a07340c8fe4cab8d9a32ac7ae5117a22e1b928b4d16915f5401680286c89f733ee47b550f1831243c2944d2890da936266c486cca1ef43dc3745185a30a1b9a8c6c6c523192f5e0aa8bd6a2f745ec372529b8ba61b2a86dcbc721b547368e686e6a3af475c37350b9a1721b5a8c8c6c1232141166a99044a53342241785297a0a204da742cdd30b4537965b88de4a2e345c4374522f8c42191c33350f389a64722912c8f901f623da651c6dd1446428c90b529192c623ac9484c9f996a365c913896b1ad23c2464f9223143228bc90e88ef120a366c91489671b2236646519225142a28ac5238f131e363cc46778f2d158249b48a990f322be) (ReplayFast.packedGroup 6 0x3bcc37382670da20a7c1528dd3256a471471f86e90d7a4a728e2d2a11b5a3bcc3738267054a47145e08b0311c631ac4ea92b5053e374c3688ac112b63c4c7e4830706120c1458f8b2f170a05cc0ac86d312e61b2c4218e6b1cde17542e885c9237e487467c86dd14461b7c526929d0d7a1ba47418d8d23720d041918ffd198e2be436a899b191633d493e8c7911ae3ffc4758907200a44ec641922b180e2404798896b0d92344468a8d6900a6259c784890f1b2240dc8b58d9919de48ea802ca4d0dbe4a841338ac112b61b3c802845908b63bd422590170cda3b846ad8dba970b4ad49508dad1de61b9c133829f1ba61b447368b850ccd471658188e318d627549508dad1de61b9c133829f1ba60a943688ac112b63c4c7e4830706120c1458f86cb0baa17442e491bf0dba288c36f8a4d238a199c35e8b2f1c1e1ba47418d8d232a09c48dc8fd11c32331c3698973197a492c6458e6b18f248747ff8ccf02a605644218bff1a06235c4758907245625ac6b48f251e6231a46038e2d224233cc74f8d1512ce3644790903719de344408e890f2492258c79e8f2321d6493c91f912b19ea2be46468349086e473c7274c6999161b443738c6b254236b47798267053e374c33386bd0dd246544b986d323720a941388d8d0cda4ad48df8a4d0dbe175436e85c916062754560895b0d9e401422c845b18d236ec65c811500a63fa474486c918c6062c8b4899b1dc233d26ddcc8b0dbe36ec05b8d611c6a3792667c6d10dce31ac9508dad1de6099c14f8dd30cce1af437491950d16175436e821f237e1b7c7008ccf1b52414c5c986d516fa1b3c94b8e2d0276489c7ec8c8119324a625bec6d118d638046d68ef31b8e2df2635d2b5254236b477986e704ce0a7c6e986d11a521b0c5c252b5a54236b477986e704ce0a7c6e982a50da21b5c95a80811c7e1b2c36486e90d7e31ac33452b5a54236b477986e704ce4ad436b92a5053e374c3688d290d8619a4690910d18da378c6218fed1fea19e437483230daa488c36b91750d86381436f8e3b245e4a3a7f6cc670dae1b2c6d28fad1c161d7c7638fed0d523f7295ac6d7254236b477986e704ce0a7c77dc6c3174a383a694c6c31b094a9636b86e7254a1b2c6d286c31a514a969508dad1de61b9c133829f0d862e947074dad8c5a36b28e7d1cf244d36b63688dad0d9602043648369254a10d477d84589b5b4a942558dac9df712ac9524dad8c5a238c6d68e6b243a1b9c77d92b52542336436b80c113aa4a9413386d11582256c7898fc906120c148048b1f1ab22cbc3748e831b1a46541918cc712e61b544cd913b0a16320c957890510da3cc44b58d691e1240dc8bb890f1b36259c6c88d99249e286c78f8b9d086a10dc21792ab0d92442436f8a4d1e8a3f4468088d711d645ac91f912b1d8a2c0c67a4fd184ce3f3c92591b91766210c4158cf8973b36ec65c86d5244e117c2208dfaa2ef122471d845922ee1b226d6c62d19b21b4437386d701821b4c8ca86e91f920c146ac4efb8c5a3bec3698dad256a336436b80c1254a1b9c13386d11f920c241828d591ede1ba40c58da91d2e054c70c8b9d0a16393a6d6c8e31df61b4c7358973256a336436b80c113aa4a9437382670da21b542858757165e36b47fc8e0f10da36ec7e48309163e3dbc8448cb9023a40246ac8d471f6a243c6a08e83086a10dc2178cc70d92442436f8a4d1e8a266c4ad921d0daa44ec957896b1ad23c2481b8f1319063cc44828d9b12ce36446cc924f14363c7c95086e91b1a099c5608b031d8a33d4895923f22d623ac46b8d011f9e3f4492591f7199a09d46e991e09df7336436b80c10da246543748dad1f9218b46ac52b5a54a1b4495a80810d961b2421a84ab23e94ad695284ab0da21b9c1828fc9256a37ac66c86d701824a94133862d1df61af4374919506461b4c36a90091a4a463c84d8437085e35746fd8fb121ae3ea284dc45f088213242618dfb23be435c755518f8da21b5c06091950da60c8c6f58267231e10d423f86c91f52014c84d518f8da21b5c06091950da6099c22f84410992130c6fd91df231e426c62d916300a61b7c36490c50d953bee31686e71df21b4295ad2a50da218b495a80810d96301c36452b58da21b9c9508cd90dae030495a86bd0dd2465436983051f923494340900912e63a0c58f8b2f198e36341338e0f254a384431684ab16060c2418389d50d96301c73786c91df610dc955903f191a33d47dd8e6508aa0dc460f86dd0dbe403c716827504e23bfa732c8431cd6238c133845b099e3aa4891805510da1b7c5268e649f771b4418292a10dae03048ca86d31f924aac82686c90612099c08e811905da043c71d847f016e426c7b68e89232e1b7c0a9818b23023ea47dd869f097a13147018ea90dba2efc9004efb8d921b4437392a119b21b5c06092a504ce116470b86dd201e480488e827504e23bec7208eab0dbe32e40e18b55016d3bee08d9004a56b1b9c368862d1df1336637391990da134361b48d0d19b13e06374831104ea3e0277fcfb31d5610dc6ae8efea3c338448f08f809c0731e41d28e029ccb3d1473252b78a1a35da952c62d0da21b9c95280c10dae1b0c77c52a58c5a1b4437386cf254a238c36b92b71eda05cc3698e6b2542099c95a8ccd0612492c7e786cb1cde210c5ff8d0311ae))) (q (q (ReplayFast.packedGroup 6 0x40dc92489631e7a3c8c635923a9fcb28b451591a7142148465818bfd191a1ac4908511fa23e383a84fc4f10939454e6c691530dd1360e34d8d82a3832cbc5fe4bbd84ba2ef28c9d1930da9370e6a38d2e9d5f09c47574f598d9a31e42f691129ae31b0c3724d5b8d9a14246ad4c5d98ee44bc866501fa03e1b3c6a090bba17631746b850cd829643328a2cf391e6a48fa919c6d5133a415c91952659e5e3cd49324d1186121b9a6adcd5b0d9a142468891ca9b7f1b7c10d8dbe9d3b3a746fa9144a3fb47f48b64dab9852319c7ee5139874244e272ac3711ca937ce3658d2b0d9a105c3728fc91be61b3c5c28dab036605cc36984a90d863d646e18e5b198637646f191c11de61324217845b1bf60f34758829f235a1b9a6d5cdf30d9e1b2c69586cd082e36ac37250efa1de427a6f9cdf30dcd36ae5c28daa9be712cc6f9522da2a64a026dac2631b6937ce37286c3060e37cc36981531f921b2c69586cd082e48b43168de91d921ba48688fe51b8241949444dc18d9634ac36684170a123702868cd2b0d9a1b2c19190d11b493f965e686e50c5a431c71c91150dbe098c7074cfb8d961b942ea863306e2116c372863319f63f926f9c6e502e637cc36190049ab70e948e54ee19a561b3428486cb082e40f4688c3a1215742ac36650059a561b3428486cb096635da6f9c1731a561b34372917502e6256c0a986e51be613343618fc90dca18b46f14df39be6274c37286c3200a34444888fc90d961b9470586e70d86321c18390c118120c24597882d12ea1b5482b899d11c634ac43586cd10862c7c58191d323322b042e88ee10dd23a0c6c68323198e4a04832906e9dc31ab48a9928117f934467e486e50c5a378a6f9c6e51be61b0c7e486e50c5a378a6f9cd471c161b2c37286e721820c24183862d23320f2c2e88e871f7e12cc6f950c1a1821b52802cd2b0d9a1b2c25492b69b7f1b7c1318dbea3732c0c6cbccf505d641b2687ccb512d635a4784903719f234044718d07120a366c4b38d911b32493c85e8a471e5639ac5119281144e33d45218c8d1e163f845ae91f7158a2d646879279158634247508ea524a63ce47978d96a50333e46808d07120a366c4b38d911b32493c46b88eb120249244b18f3d1e6e48fc50b8cb512d635a478490371e263c6c7988a1b1e3e42f47968ca324b6452494050ab9d7e42aa842d08510a1458621b91609ccf18c47338c2b0ccd30ee1ff8ddd18763d7a825c6cb1a561b3420b904b07020e8c1b490fd1bde377461dcc3b188a446a5c2c50d1e9f34ac3664fb78d9e3aac7db838b1e9e1b7a635cf37246a267493d9278a53b0c143734e3fa09a331466f5041886a410403f86c8a0ff41fc36a516f860a1b9a83dca411e16347451e907b22dd47ae8f586cea17f42fc48751a59ba6086c8d286689d271b3c02c8e92a0931b341c19048a38b0dc477a52778d9a30cc61b83a122252e2e1c083a31bdd427e893909ea1b72fdc86d8c7aa1df11bc87750bd943642f289ad1351c9a1b72853c42f086e429a843cf31210d3a468018d4f0549330670585190a2a418c3695203949e081c5264d85a112361264fc369007a1b226e0c50f23c93bee7ff8d0aa1cb03cc7264d23a0da47ba922c8430d963cf479d89751d4a39bc9228d08a34728547a08a2b23452d461b483710d921b7401e8cc89b7336e45a88d22a4ff32d46828c831e6225ac6b48f09206e33bc7e78d01255a24146cd89671b2236649278a1b145e3cb446b8a4d0dbe210c3658a151456291c795915f1e82289c5628a1116ba48fc7858f3714823cf47ff8963252649245ff9079920249e44764c9b8da6483c8e451ef96062b0436e8a23205e28ac5088a41144e3c2c51e92531e322b1479f8bfd19ea36346638ea123dd36966d28ff50a8d4a0e893928299133cf479d89751d4a39ac6444ca5996a25ac6b48f091a0e24146cd89671b2236646528f131906326c9278a1b1e3e33fc47589012492258c79e8f37247e285c8958a3124b63d14797907924fd4a8606b80df18f536b622a8f909c03380436551a394822b147858b5c9ff73fec3724f599eb21b92700cf570e863772695cd2b0dca1b4418286e69acf359c85352b5a0163352695c62d1a5547be56191ee9a5734ac36b86d1256a414470081730da6030474491a31f923b24374818b0daa36b436886e725424ad48288d2b0d96175451189d512b61b5c70084ab1222238c0b986d31cd6487490f896b1e2625cc6b48f251e62210c7378cf924fa235c47589071b36259c6c88f21206e33bc2e885c921ca0c241838fc90d9e03048df8a4d0dbe1b74779826723462c7c74482a516062b046c6920103160d241a58c8b13362be47418c791b323ffc9278b2f198e33d491b912b19e648fc8908f371aaa3cf485892849a5712cc95a4d27a082472295acdad256a1b2c2ea8a230dba174406089d30dae210c6a986e71a4e3eb46958efb1fea3fc436a86d10da60c8c3748975133a3f241838309060a0ce458f8de3165e1aa45fe8e390dbe37043648c072542256c36886cf1222371c82b805d11c635ac604902f193d3bee9508dad1de61b9c13386d1256a1b2c69380c10dae3bec1538d531f5a382c69592030baa1b747e4830706120c1470c8cc11bc61ba46e58e7d1a8e19e435480ad1d221b4c71c8fa3171649da95ad2a11b5a) (ReplayFast.packedGroup 6 0x36649278a1b1e3e42f494892651b1f3c346848ea51e72363c672ce6b12e948a66c68ac12451333e37286bd1ff52d665ac92791a123a9479c8ccea03b066405f8d62a21f443c3724da39b4640746e74d639ac607027edcfdb19c945ce8b98dd899b71b2c60d8cdaa377384c70c4eef9a8e3aba6b1d2191ed546ae6bf91aaa43348643618d630dc939167e490eca433486472281ab036a06c482886d11dde4a743724eef8da21b9c3168eef23763f6477b51bb8d961b3c3168e250dce46ec8df8ba70dbe4a7471c8fc9060e378c6f48fb70cf21ba48688fca9f6f1b54369813d2182326a8ddd1990dcd2e9e36591bf0ba22dbc36f5189a312116290cc6e724323f245d3864b0dbe1b9c0da86e50d8618b46ec91bf0d952e9e7228b850dce06d48288ba723761b0c316845f1ac63f248768dd91fb234ac3668fb71de2374c2ff829f235a105c3654fb79d563edc94d8d449ac74a7436851bb8da24a743724ba79dde1b9494e86d09c8b39145d391bb1ac606d482886d10dca1b0c3738d290c5a374c60c8c6d25364662636c29f1de63bda60cc6cf086e1b9431686c31ce61b3c6a18c191f92319c6f14ba7a3761b3c72281b50da2192c36f86e50dce1b2c8df9198a4431ba4373831f2441391694e86d0a35f30ac8d75131a26239128ddd051036206d40d58d6323762e9c3728c6d0d8618b43658fc923a131b636a8c6d0dce1b94361862d1f92310c36f8263053e374c10d91170dba462477a4c438dca1b0c3168fc91bb2378c6218de9209a1b2c6958e251b8217447dc86d3207614546628fd90dd23abc73a8dd11db92dbe69586cb1c4a172481d4c6d8dca1b0c3168ef31f9237625d3d29d0da1332e39e8ccaa37746ec94e86d09f272dcc7c951bba0a206c40da81ab1ac646ec37286c30c5a1b9c82686d11a561b345d386e91f9237646f48de31d923bcc369813d19be373c636830916de31da636c6e7065231b49039185174a2eea636c6e70a2a1aa46e591151752383a5d3c6d120a206c40da81ab1ac646ec8268d111f921b9c19186e50d8618b46ec8de91de62e9c63b929b1b252e9e69586cd0da2051c3658cdf082e2dbc5b88fb9233e372a8ddc6e50d861b9c5cd8b9f23761ba41918fc91bd2386469751bb8dce3f2437286c30c5a37646f186cb1c4a46fc8dd8fb89ac71b9c6b191030dc9358e5c286cf026204cc63485390a7606ac0da81b120a23f246b1862d0da21b3c36a86e721da0cec5d3929d1df20c1c6f48c6d0dd23b24369813d1c7e39f46e58cd51b9e03cc69d8bdf176e334c3658dcd054237b483b4c6d8da21b5463686d3027a479a636c6d10d9e3b247e58e390dbe46fc3654d63836a2e1436786d10c5a31a436a86e70a5e413436181ab03624144876929d1df20c1c6b186c925360a9414f8dd3174a19a4778918523fe318463686e9197e3b2466f8bb5225d358e3168de30dce41a4218843b21e2358c3698dd30cf20a7c3748dc91ae943b677990ec9c0b0c6c6ac51a385d639dc836902f234633d2911ca431fbd3fb67958d0aa54b2c7c5fe4dc98d8218b46e44dad9b5a377294cc8cd1ada233a640ca171fc9467e287919e9d4f3a9c3674c5d98ba1b428ecd1d90dcd4ade25792b6a0972e148255239986248e27ecc3cd0d952df636986cb077a023a672c6df0d9207346724d0f9cde343a91dd27b247536ce35e8db29f9b42f47e64e539ca61b7268bcd170d9538b60298e2c972731743684dab8d5236aa5f8cbf10d9d3abe75786e89b6b36d43734c5f860e1b42764cec90dc9402680486e498b3316462f4c3b87f230ea93eccf924f948e661a9238a0a739ac9564e359d6614547b850338d961a0489c91b297ab32e436f821b1d6a0e045ea86c9038603645f7862d095631ec88e90331991495607d9254a2d3386463b832f1d2d33f636f8a4d1ffe48ea91cd23925121b32681ccf91a02340c67e886ca10f3c848434b65876e0ecc7f150799b223ca44ba89631cd641e492450a9996a341467f8cb3120a366c4b68f1b1e6223ac480924912d23c9c784903719de4a444b18f371e5248fc6cc924f142e42a47f28b651c9a4962644c6e50cf2470a7b9c6d702e63dca948ccff2522322267ed28917fd359e1b492311acd376e36886d51a7631ec0a290d91f8a2eb46ed4b998d962e6467e85c522713fa67f28a2320ae32d4682896b1e363cc467786dd1c9e496493c8e4d17fe214c05188509df71b7c5268efa9ca70bec73c8bd91cb139167228c76a5674acc22d4e5f8d9210ec2ab8e5e995f008400f8d6e9a371b5c0c981731ee1346636585d50c660dc47b78d192245471631791c49fbf3f7c68d8caf1ca5495607892549c9f3f9492d92591e5e3ce47528d0911f223dc07c80ed1c99473e6a980c121fa1b32716ccb900b242ac36f4b75986230bc36591391ebd2de65bc8b7498d314247a74df79bde36dc6fb4ccf9e5e367c85a899ca4973f247b751b18d9a0e2c8d84e258d9634ac7124d5f98f2314c62b8d5ea10b42144294fd1a53a1b426ddc1751be5462e80283812315401665c83811ee9489673588e3250144a689492250d9d470e8e186e4a513214c8358850a4f733e468088d711d6240474f905724f249ec36a52859b323c8c4cd8f3d20ae4a1292cca19142228bc92c523ba43a33e468088d711d6241c915896b1ad234544b38d911e42)) (q (ReplayFast.packedGroup 6 0x4c409983231b6a29347798bcd1a5e3a5c7c18de917c22ea44b98f3d1e46493c60b91ff1afe43647b5815323023d3c27484eb09ca3e94746914f19720f147b150d9a3fa1b5c8ff8d7f160604c409990511a5621ac6c686e706462b0447186cb1cde210c4ea90571aa602fc0d790d918f641b464c8bf505ea33d46b38a3724ba451489550d99a56419486c8f4f198a3e9465c90fe982f41443738d2b0d9a47f436b8db50dbe2f34844833d1cee403c153814520ca354c0d7917f09d213947618cdf0cc2197c7468d61198a2d9487f4ba99a221b9c19186cb0baa1b742e88ef323fa1b5c0b9813d254e058c18a901d19be46040c38d53198a13a42758b71175231dc70790191926028473b8cdb1c7a1bac7e0801d1f0d471e8fe8b031b1a1b9c19188e313aa415c0778d3b217e042c836902f252247fc67a8f23249e28545159259247e48d44b992a70626488e1468d2ea1b71b2c8db8d7915821b943168b1f20ae39ac8fe86e70dae238c90e92af1a0a24147378843179a27545978cd10dd23a0c1918d8d1a22331c6da8a4d1f92256c18391111ede34ac4b591071d2e1b34435827b04ea386493d9149028e34545ff896724f23c9c9318f2512c63cc47948f21206e436c8ff8289051a0a2c9538e8924e225cc581813302624acc79e836906e23c8c36491210dba288c9278e9b19de42f479c8f35247e32045238f2b244603cc7298d3aa447384c0c38f4f013a24447268b591cfe496474a9222a1b7344470c81470d9a1b9c19186cb1cde39ac86d9051238d436e3738b0323fa275482b88e3243a4abc4b58905108621ac366927b1a2a259c7938d1104ea45245ff927924c6258c7948f21206e34147928f311c32322c13d83231b6a293436f8d8d15821b2c36b8ed71d123a3c4b980c5239e0a3c1488f3d0d9244847918e9b249e3ce450d90bd1e6a3c7c796923f1902285c5238f2b1c4603bc0798d3b021e41b4729891119ea33f47014e238d9a1b7c6458d6110d62934373832310861b2c7098f4f09d624447bb8b591972388c7b18efb2271471e085811525662efc0c34d798dca18b437386c10ba63be28dbc6d3027a47f436b817312ea210c3658bcd13aa2cbc37390571ed63ae47b888e31aa604cc09891b70dca2c7c3168fc912b60c1c18491d31a56337c7898ac10d9a21ac66280bf1af247546f68d010dba288c68392af120a25ac6b48f251e62471c7a784eb1222366c4b38d911e4240dc67790db0d7a45ec7228de91bc617446e78cd524da454c7438ddd06d2327c1b3836f0d92305c5fe91d705da332402c8bdf1ad5475e43586cd12ea1b4c36f8a4d1c723784823902d1afe48ec8eb8c08982f1b9c19186ab1b6a305a86dc6d30dce1ba419190db030e2dc470c8d2f1a8e0c4c18a8d2518ee2ea477991cd0142406473b86eb01ca3f045a98d80a1b71ba436980ef1a76436c1898d36a38f46dc37291fd0dae1b4c0b98f6b1aa604f45e686e719be33146f68d2b10d61b347e48309060e256c7b888e31d7227548e386e9064646048ec90651b9634ec86d8f811751471e36986e7218230244ce86cb23a62b04372862d163e25d44218b2f20ae1af48bd91751bd217442448dcf19aa49b48a9891125022ff419191c6a36f0c143734bcd8dce2f3418286e4979b2f3418286e6979b2f3469586cc979b47f436b8bcd0d7a46dc0c486d31f9232228dbc62d236d45d66f48c89239146de8fe86d702b23ae46e386ca979b1ba464d862d23fa1b5c0ac8eb91b8e1b2a8fed29d0dca47f480886caa3fb1b9c69586cd0ea231a48fe918d85da1b7c19c833d21124a7437286c31a561b3418483071f9212cc8cc862d231a2e9477982a7053e2f3473b9065236e06b48ba4bcd8dca1b0c6f484b31be62f349078c890dd2326c812520f8da604f49078e49176e372a8fed1fd170a3de407a86e7060e34f47ba8d2b0d9a1d44634929d0dca1b0c3738d2b0d9a0c1c7e484b31bd246643168ef31f6e322437483231b6a1b7c71c8fcb193746dc0c591749f6f1b943618de9096637cc3698fb7027a483c64d8cd517d22f7c66586c91c4e32ba8fed1fd1a561b328fed1fd253a31a45c287511792244437390511f920c1c37286c31f6e1b4c09e9219133a415c7d6920f218231ec4ba86d30dce0c241838fc91be62c7c3728d2b10d6256c90c89d320a22cbc471862d233237a46048e4519aa47245ef8be919961b247138e590d96210c6e991d30ba2199c3348ac122a649b4630928124213ede369813d1be61b9466f904d0c5a37a49078fb6a3fb1b9c94e86e518d21d445e486c31be648648288fad23fa382c7fa8e0720b6337a703d21920a21b943618fad0a323fd470583091f92051c7038e972385381e70c86e8a3fb055c3738307243241447d68e0b0a323fd48608e7d1b9631ec08586e91c1e47f413a8ba897932f2494e86e497931b0c0a280d501de2f345e78bc9243231a45c2875120a21b9c70386e91f5a382c28c851f19822f143698dbb22de376c7e4833917723e946b6862d1922382c6f190691b561b2402c8e390dbd381e1919065236e381a8a2ce9b22892e9e4768e6b24f13f666bf8e1098ff384c5bc8b6316f631fa7a7c50b1e9d2dde5bb8170a4cb32d47e78d0117fe33fc65989051b3625b478688ed120249244b48f271e1240dc6828f1b1e62342475289651e52) (ReplayFast.packedGroup 6 0xc1c184862d1f92378c6f485d50dba17442e485d31de63c0433386a91ba61ba47579223054e497c6338e1b191643346b08c79218e1b7c6278da50672070c3698eb51bee050471f8eaaa4470cec9114c679a56471c7e48de9170a31a420b84b30a8e1b9c705862d1bc63c043548eaf0dd2199c6e98c6718521b445d48e670d9e412c36483070612175436e85d10b92174c77982a724be386c86690c71b4a0ce47638eb51daa3f72634c6d10dce31a48cc86e498d34a7436850598da62e2482c4b85970a31a43674c0b9826302c8134e6789661b4494e8c691cce35c471285469ccf14d42988e67229a18c47e48de31a8e1b445d48eb31fa21b2c6b18ff71b6a383c36f828d1c721aa48b64ff7a29a18c429a85311cce3f243728ff70ba2378c6a391730da20c245e88ba90a663acc7e8921918d23fc47fa86d3208633548e48bdf1fde31ec5c48e3f1a56471c6f7903d2325410e70e813f02821ba463d8e1917b2410a733d29d0da12ea60bb8df29fa33f445d48df30da12ea636591c71fa21b948a6863109660bb436f8ba91c720b941758c69082e151c7598e6706ce463428a850f0da63f8c662901b06723c427f1cd2b238e36dc1f48cea9ccf471c8a68631096631a45d484170a8e0bb436f8e3918523f448448e67231a34ac8e384170a263f8c6ad8fc922e546368e384170daa46343684ba98d8635f43724f05a38e32e41c58f04a29b45345d486e4a29b2ea436886c31c4a31a46f9914d0d9612cc8f28dc11b4a3acc36a8d63231a383c1468fc91d2e384a8a6d1c70da637cc361862d1c4a486463486cb229a1b2406d8fed198a0e94945901b1dee337c7e485c91c4604f470986dd0daa351c89a8ee10966441487d8eb31c3a422419c90249fdb34ac8e38e251be6453436480db0d961b4c361862d1fda31a46f686dd226a12cc8828db71d6630546b180bf018a38e461d836f06ce46bc7b285f11a423764709917316de36aa8d7d1c724320dec87d91af1b0930ee69591c718d21b7489a8db70d9648646ee8f5f19d630ec6228c0b0ba22dbc1f68f6523621b546328cb921f63ddc07980eb1cee2e94861514d9a56471c365921918d20e8c1b4914d1bba17242e88ea32022462a60bcc870d953fb67f68fd10d861b927f6cfd10dca18b47224e138c5a378a76dc6751db631625d4d29d0da14416361910498d331a436a91a3a3fa1b428ddd1bb0dd1388e36585d5253a1b926d7cd2b10d5471e69586cca42f487490f89051b3625b44b48f271e1240dc6828f1b1e6233c44b18f29248a485a902d21f1a0a25ac6b48c831e123cc481b8d9b19de259c6c89251240938267048f9a99431b7451190a319412d9e65a8d051f9e340468389051b3625b478d8f3117fe33fc4758901249225a47938f09206e33bc932929120f2497479b8d9916ce48fc9278e4d228d41ee65a896b1f9e340468389051b36259c7938f09206e28645178a451e263c6c7988cef1e5a32f45ff8cff252241e479b8d99247e493c5088c81144e41ea5e6c1891ac538167798e049a0705dc36850db81ea387a6bcc6bd1ce546ee8dd8d2ea26b1b7c1768dbea40b42f479686df149a3ffc8958a45247e3cac79b8f411e7a2b144b18b5d24923c2c4808a4111f223dc9028a2b01fa040489a8a14a3e3366c8f88d14a4170ec49054b8b97161b3295bd2b70dad46de36b818b1ee144c66cd8d15122244ec48051dfa3be36d2721c21b1c86097c89851fda3fa1b5c37391b70312062c36986e91f920c147648c890ed61b928dbc6e7060a46dc372862d1af21ba47e48ec89af31b9c8fe86d70d9646dc6bc83231b6a293436f8d111b1a415c73588e3243a4abc48288430dca436c2e48e6f0ba2340c46b88eb120234544b685d514461b74560862d163e34145e689d5165e3f244ad83071d9234ac4b38e830d9a21ac7938cc725123c945ff8f3124f2498c4b18f291e4240dc67791c71dae36bc7448e8f12e6054c05f80c51e7a3c8c92790bd1e5a388c07780eb01e634ec7268a151456291c7958f5d1c320a346458e0f18f23ffc58191a29c471b2c2ea8a2320ae39ac90e92af120a210c2e48e6f0ba2340c46b88eb120234544b68d0512ce3c9c7928f3110d61b349448bff24f2498c4b18f291e4240dc67789731e7a3c8c92790bd1e5a1b9c1918db5149a1b7c6c691811e9e13a427584e512223ddc6358cb9247e320450b8a471e56388c70c8e971d1a3b0c1e28d6121fd388e36686df0d96322c7118d6122420e8c7b151c78d961b9486d85d5144647f44ea9057236e39ac37386d711c6487495789051086172473785d11a06235c47589011a2a25b4682895b12ce3c9c7928f311a5621ac366928917fe49e493189631e523c8481b8cef165e2c7c3168fc91d923a0c66383071af20c8c6da8a4d0dbe34446c686dd15822f3482881330262471c5d4827b04f209f470c8c8b028e384c6b08c79030e3d3c27584ed1ffe3e345b8809d122215a466f8e4d2522359c0b98a191e4649744b98a2f249e2d6491d8c6b148a285491f8fec97531b9c8fe86d70d9646dc6bc8ac10dca436c2ea86dd1446210c2e48e6f0ba2340c4ad83070c5a3f247648d2b10d62cbc58f8e83198e1b349448bff1cd649e482b88e3243a241446b88eb120234544b3926312c63ca44ea92af12da3c9c79090371a0a3c947988cef238e))))) (q (q (q (ReplayFast.packedGroup 6 0x484436f8bdf203e3eb46e38cc5229a3b547829138a42336340bb86e50c5a301c3648459216a2ffc93c88e302e625cc7a78c61121e489c6bb900721d6325491f909101b2056c6c24c6182b6415272cc1770dca1b046614fad9836472a8ecd0bd17fe49e46848ea51e723cbc50b925b19023a545218a4f148e3cac84891d91fbd2f2694e8f70a4833a949205097a12e48fa657cf4f07760ebc8e5914d2339389e2e88ebe999723ac4834be98d7a476c3558de29f97313c6f7510b9d7e442a777cd591dde3dba7dbce890e463db263ecc81225649647ff8f451416282463c856118f934f665c8eac9c931b5437386e51de635647b786e91a8e3b941918d2f05120a3c8ff8e8902162e8c8dd4b739afe3e3a5bfcb7f16e636828d3d27b24913aee7638ebb19dd41561b483710d921b7406d8c9f20a933be6628cde9e3f3c7c67791a71431483e75f8dee9f034a0467a509792e645aa853d0a7212d485e90b8dee9d4f3a9c3694bb7976e05c2949d2930d9547668fb90a0a1a733148288e3f19be044c7555141a282434a5a9cec70d9236f46b5d1350db9365e3538f8c9e0b30d480a86df233a43648558f05122243ec67e8d96a3af33f467a8efb20da49a48fb8d9ea28b0bb48654bf58dca148c81383c519a132665608bff24f2393c67a906d24d247dc5ac90a11d2a48a28a7cb591df546767a78bdf21553d7e3658f5f1c52311c89c50f9a1f2467286cc6cf17be3d3c80f518ba53a1b5a7a9c11702263d4a808cd991e46267479e8d1312c53a8e954849c9be3233c46692991be1430e63286e69eef319437352138d9203649094c658c5a1b9418286d0a16739ac8594ef7a2a6238c77b922c96eb17445ba4b998d9635c42e98b9922463fc434f84c71961492e881924a988b31143ad8f90988b2e0c0b990e109c1361665c8bdf1caa1b7a7c4c6cb229a38f47c491389b571b2c63485d11ebd3e262e49122985b3fc42258e691a9a35742b98f8d185a3e225b7c45b22b639528d7ced5229a4082658c4c10a09345667c8d0111ae49ec4758907250a34546584c3b9416077c50450879e263a7c68a89671e4e3c9492489631e52421a882c65f0dd946d604591b49dc33cac8ae50159b1a40543744e23a25e39d277bd225216742cc3694d139d3e344a78cce951e313fb668c86dc9c273f247025039801a40e294ec6d1253a1b943618b850d95309618f8e0e9e67266c9124fc791c6499278cca3d24a63c645628f3f19ea331c67b8fc71b1a3cca885cd611f1d4a869508e771ee94326864866ea31318cc8c44deb9bd61b9a704c6e91f0645c47044c158caa476a6c1c6d51fe2360a600c6d508b2117c6008c1522163e5a60acc15184a1bb25c5d0fd0d91471e8358fc4a42f45cc3644daf9b5e485a5b3cdaf16cd41ee6d7907a96b336bc5ac91c69937326c8e352b7a56e471a932cdaf24c9363e6d78d8ea44b471c6d79224974f36bc5d34d2b9a562e2a948cdaf252140ce81991c6a5674acc8e34b6596ca471a802d005238d2dd65ba91c697332e648e35085a10a471a68ccd19238d2f565ea91c69cbf397c8e34df79a5637da83ccdaf20f142a66d790a89fd336bc7f451b19a5646c267ed1c71b5e33f2835d06b238d44e689c91c6997732ec8e352779a5649da824cd2b209148b68e38daf2459343e8e38daf1a1d42ae69590aaa477471c6d7923aa0ff41fc8e34c6ba38e36bc635527ba38e36bc93d4f599a563d62940d1c71b5e4a028c9d193238d4a2694491c6a48b36bc9224ca59b5e329293fcdaf24fd3b666d78ed8a4f336bc93c4cff9b5e33fa680cdaf1a0147ce6d791f29c07380c8e351cb9a56472a6c4cd2b1b11394672891c6994f34ac6535123a246471a75bceb7238d449689291c6a29345248e350fba1f6471a889cd2b222543f687e91c6a1ff34ac87f50b5a16a471a840cd2b2101411e6959046a0eb41d48e350a19b5e428278ecdaf1e393c3e6d78f0e9e1b36bc7864f159b5e3c5274ccdaf1d31367e6d78d9e9d3736bc74d4ee39dc6471a760cec1238d3ad675a91c69d7f3afc8e34dfd9bfa471a6dbcd2b1b6d361e6958d869b830df48e351e586f2471a6adc37f238d3f8e2f891c69f3f34ac7cf4d619ac2471a7c7cd2b1f1d46362f791c6a07b1d1c8e34bdf8716471a821c5ed238d3fd61c191c6a2e70e048e3516d882a471a7fbc413238d3f4620091c6a29b0e948e34e258e8a471a6b8c419238d466620b91c69fbb1d2c8e34ed58742471a763c3a3238d30a669580a6a18f0f948e34c6787ba471a7fdc3fb238d38761f691c6970f0fdc8e34ff187d2471a6d2c3e1238d2f063a791c69e030ff48e34def9a5637ba7b3cd2b1ecd3d966958f649ec734ac7b1504b9e563f7a634c6cb1c7a3772705cd2b21fe3d948fe86d4a23f471c6178c331afe358488f4e679cce3dc26bbd1c70d9e192c1c592269753429c22c4df39be61b5a689d2491a26244489d8d08970b471c5c28ba9096635da5d4c6d117524a743724ba98da24a748e386d117522e1420b84b30a8e382c63485d50dba18b42e98ef31f9237a43738e6706120c1c367904b0d923c0432586430dbe098c10d82a71c222f046d28ff1170e1ba470e8ffb1a8245d25c3c6d30da2386c13a8e191cea05045c38cd49e03471c69586d117522e1420b84b30a8e382c6348d630dce399c367904b0d92) (q (ReplayFast.packedGroup 6 0x408485a8c8317fe49f46498fff1e6233fc5d39053120e44c490f896d12ce35a46c88f09250a40dc9278f1f217a33a45228f2b16061dac62f8f6f1a8e19fc7358b8d22563d0491f8ac51e6e2d7479e8f0b12c6290492489011e2a23e447b926922423c0c676925d24aa386463b8ce1001e076c0a88a091fae28545be8a2b1f0a09145104b8d92221b2436880db12b633d457d8af920da0bfc17e9269172647dc5c689011d3201349248ea50dd6258c79d8f3918763cdc7978a15247e342a62fc6cf0d821b4c368929d13aa256c36b8ec70d92036c7598ed5229a4054662868d078a1a2c58f88431d1a3d3466f8c5f034645144718e6b0d7a1ba47418d15165e331a68ac6cf12e63f3c68086d320a639bc4888d15249e49ec92489631e7a31ac91f8a17149a1b242ea86dd226a3ffc90f896b1ad22ffc67f8ba7120e366c4b38d911e4240dc85e8a451e563c4c7928f311e3e2b0458191d69b071b4437383050dca1af489c86d1253a1b5c0c48d830dce1b547a783050dca3f248a68b2f2512321c31691d0990f1b4494e89d512b63c4c36b8189133605cc3678ebb02c225d46418f3112223f3c680815f119a4ab490f896b1ad23c2481b8f1f1f920c143728c871446324c6628ec70d92036c73a86dd214628645178f2d11ae4534184926d163e4a2c36a81931daa405456091350c5a3ffc77c8a4510862ffc93c88ed120e44c44b38d911b32493c50a8a2b1482347473d9145149a3c2c5ae8ac51e7e2ff273dc193035246fc5fe88e31db233f28cccd5323323db2908d2110dca39ec94e86d69cf705dc368521189561b2c908919913aa2f2436b87230da625cc3738d03163e2cbc6a98e7b237e442c3688e5b12b6301c66886c90dd23a0c82d818b1b1a331c487899b16063c141748fc91cb1442e5e486cb2422466436b87230da61b9c6b88f4f1cf6354c8df8d031d663f745ef86d10c96396c8858fe31f1e407c6308fc92566349280fd01f1f6213c462c4e7b8d9648448cc86d717921c8c3738d711fba354c7a786df17be1b4472d8e7b0baa17441e485c90dba3afc7c78d7f1ac2409c8074e7b8d963f748cc86d70e461b7c6b8895b17be1b4c6818b1f1d6627548b68ff71aa6442c7f18e7b078e11649599161226e10dc7b786451c1a31047c54e7b9e9e1b7c5ef8fe31f1e1b2c5268b2f0da639bc4218e7b20223e5495484551e863f248c38d4ca02325cc89d90b51f9e34043699053255e24145ff8cff174e44c44b68d6912ce3644790903711c639ac93c9011249e344c4b18f3d1a0a3c947988f1f15823d3c25d84f1227e3cdc91f8ea3086e11547cd867f0cf235043748e831e8a3634663912b1d8a2c0c67a4ea397be3a8c22f510b8d961c8c5ef8f4f0da61b9c759910b1cf63ebc7f88da5170640849548455213d3ebe39186d106e21b747a786d317be442c7598f8f1afe46348078b83204e4084261924aa04f1b4c7598c8b097a409c37483091c31442e1dd83af221548465e48f4f24221b5c2578faea4232f2437386cb1e9e1c8c36986d10956396c90886df17be31147d68459229a3b541e690ab0d02492a908c4ab17921c8c36986d11e9e069437386cb237e48443258bdf195e31148918c611c8148465e486e70e461b4c36881a50d9646fc2558e5b1a0633443748b030316266c58f8b2f1d06331c6c68c1d0d924a744ea895b12e6416c4878f0505d23f2472cc8e3216a3f3c6808e6b11ae210c3658e6f17fe2e9c93c8d1312c63cf4875923f2276341c957896b1a0a35a47928f31120a44c44b48d911e4240dc78f9011249e346472c86dd14462b048ec4bc997924a7436b92110da605cc3685211a53a3a246a986cb13aa1b5c5e48f4f0da2256c0bb81730dca1b9c908904d086e1d4c21a842f0d92396c62286df04c62c0c762905b121e3c148448e07197237048f2847b1f6636145b7916117322dd47e88ffb1f121a7c61685210766448c6428ef3226617e436e86e9043609f41534b758d962dd460d8ee718d237748898ebf189a32c27d9cbc902b61b42703c6d112b605dc37286e71e9e1b2482d890f1e0a42240b98e07198a37bc7d984ef09e231646ae505b8dca44d47e48fec9c0f293c36f86c91e9e1b440bb86e5165e44ec85a8fcf1a02414c957890510861b2c7378bff19fe2e9c898896d1a0a256c4b38f271e4a3cc40b989731b223c8481b8f1f11c639ac93c9011249e42f47968d1312c63cf43738b1f121e43ac91f8a171902291c7958f0521120b8c1748fb308da35746a68c970cfe2dbc63d81fd23ee28dc6cf8a411e16492c78c85d315813c16471817312e642d47e78d0110861b2c7378bff19fe2e9c73592791a26258c79e90eb247e05dc37286e70dbe098c597913b20a6241489889671b22404492792af12da34147938f251e623c8481b8f1f163e3f241838d191cb23b2436e8a2315821ba47418d8d23fe331c4cd91d8988b41343658f4f17be32bc7d68cc5229a3b548558c350d023e2422a8c44a4234a7436b8bc91d12354c36881770dca3d3c7e48d1914461b74597817312e6256c85a8fcf1a02210c3658e6f17fe33fc5d388e31cd649e468989631e7a275489d9053120a44c44b38d912022493c957896d1a0a3c9c7928f311e4240dc78f86e7163e240458184ab222218b46038ec908be1ba474184410896331c6fd8e591582) (ReplayFast.packedGroup 6 0x5cc3678c351872358494d86c91fea382c6a991a1179a466c36a869b1b660c143724db39fee1b241b48e5f0c5a36ca94dc8430d961b9c368929d18aa34cc4ea895b1e261b3c62f8a4d1ffe30d461c8d6124723f3c6808c31202a324c06d8e2317362e7c87a8bff19fe2edc92086bd253632cc4838d53243e366c6f6896b12ce1b745118f2721463c947988cf119d239a434d911323fa266c7849037143228bc5228f2b20f623e42718d4f15823d045628b5d1e1629045158a15249e36646c889751cba19e432c8fa118a2356a6a7c6bd186a30e46b08c310b32353c2e98600a0f74a744ea92391926238c83d4e6993aa48e464986d5133a415c471907a9ab73ffc91c8fcf1a0233fc659921f12d63c4c7938f251e6233c46748c35187235847058d5b1862411c80a8ff10d36444c7c691fd0bf2266c7849037143228bc5228f2b1e822b145ae8f0b148228ac50a924f1b32364483c897511f2397429186791cd2308c2738b6509c14a6e37386d1192634cc36780db1c46490491c8fcf1a02210c5cd90f517fe33fc5db8b9f0d964a7436b817313aa256c7898c5f149a3ffc61c8c31202a2f346b1919b0daa266c4718eb30d36341c90f896b1e363cc4483913112ce3c9c78490371e3e30548698dd30b2e288c36e90a320f644a49268c951be24a6c5608e611f4219e44ba923aa1a7476c35e90d31bce428c8e286dca4830c1437250d391c62e7c5cd8fff2472324c35e8c1523b648bc6f3924d238a288c83d4e238da24a7436b81731c454a6e35e8c351872358461885991a9e35c494d86009b6730546d98ef5202d315637386d1253a1b5c69986cf1926338436a8c5502e6331480d8e770672434c3748d1b062604446eb8e74a1a73ffc5268c5f1a661b3c37386d112b64a2c670899b0612238c8694dd78dd2064c6eb4ce18da24a7436b8173027a3aec3654c5598aa3f743654c558dce1b4494e86d71a661b3c0b98cc52516406c62a8cb91fea1b247a580db19be04f44cd81310266238c4ad8c5f149a3ffc670924098ab1b9c368929d0dae34cc0b986cf198a406c945895b18be29347ff8c39186230d485591fd13363154099813111c633849204f8b9f920c148e95241a53a1b5c374819313aa3c4c91c8fcf1a02238c683921f12d63c6c7988173187230c480a8c93203a0c2487a86cb10863aec7638bff1f920c140a08cff176e3b648e98c771c32241c898924915820c5487b896712c62fcc7938f291be231ec7848d9905f240dc927925d1e3e44ac787924099c31b9c3688d330d9e4a2c4ad8c5f149a3ffc18490d29b073aec7a68d82a1a7324c87a92391f9e3404683921f12d64a7436b817313aa30e461890150d96210c75d8bff1f920c140a08cff176e1b948e9917b18ee241c35e8ac10baa322436e8a2312ea428c843907b24f244a46f84c558da21b3c61a929d0dae05cc7338d1b1d661ba43658ebb1e9a360a699cd33253a1b5a699cd331fe21b5461a8bdf187235843258c550da24a7409e92a71dae05cc6a990d31ec9315661a8c391ac234cc62a8ce11fe21b540c48c57186241ac5ef864b1f16398c36e8e311f921b9c94e89d512b6374c87c8a23158226746298c5f24723f3c6809015170e3c043688e0b027a4a9c76b830509560c1c6e591a91f8a02fc06286e51be20c8c5c892ad11ae1ba45db89071c6625d4902862118c6155c7da86c902024a0c88e8e791af63bcc8bd4e338dca1ba435e86791c66198c6f14c3b860a1b427c2c8e325212ede47188ea9a674a744ad86d117be317c61a8c391ac2324c36b89d502e61b2c42191c70daa26740c4813d254e3b5c6a980bf018a41447b386e71ec647f46628ec71c7e0c2418283070d9243d437290cf11c6385c36e8a2316fa1ba48c083231722372c699864f0c423ed422f9283224e402c1898bb71eb934ce5ef8c391862405491c8d3321de2d9c7da8ac10532499a5bec6e520a23f243168fd788b20f346ac51c797be30d461c8d61186246747a791c699c32f7c32585991c61471e7ee8f8e9ee70c143724c5f8da224445ef890f186a30e46b08c5f027a3dcc70586cb253a3aec0b986d69ee71b44487891118be04f48fe8bdf186a30e46b08c311aa61b2c94e8fdd0dae3dcc7c78189217e3fc48e34c5f97be30d461c8d6118621b547f8919d1e9e3e3c7ee86caa4eb331476386d11afa3f248e98ac111c62c0c9458b1f1daa45347ee8e830dd24a744ea86d312e644447358ced22721b7c5268fff165e331c93a8c5f122242fc8ce8bdf0daa47f40c583231b0e3f0a93ac95b243a4a247e78d0111ae23ac483922b12d635a480a86c919ea41b493490cf23ee1b544cd8e57233a49e448892859a12366c4b38d911e424a1481b924f217a29147959291246a3a9491f8f39142e49d2676cfc9222244e464991d320a21b441848ebb1d8e1b2406d8fdd04c6016467d86dd1f262e3610d925e98bf4a744ea895b11c61b4c735921d243e25ac78989731ad23c94798914d1f9235f488892891f9e340446b88eb120e366c4b38d911e4240dc78f91391cde474c5608ed5202a1b7c5268fff108648ea93ece831d8e1b243688d7d163e4a7494586e5165e331c48886e90d8240745608ebb1e9a0c247e4895b1e263b548a6901513aa451468d8f71236e3db442186df149a1b4c4b98eb3032e1b544cd80c51cde))) (q (q (ReplayFast.packedGroup 6 0x2f443728fc90dce2d4c6a986cb237e45ea5a9cdb90da22f447e486cb16a630ec7058cb917a21b2c3688db90dbe1b9c94e86d71e9e30ec4ea92391f9e3404649830921ea210c5ff8cff19662edc483922b226225b44ad8f1312ce3c9c7928f3123fa266c78490371e3e24446da8b2f060e1b9435e92391f9e340467f8bb70d9636e436f8fc90dce098c1768ac1163e30e4618901511c63b64644862d22f637b492489751c8a46fc36e8a2312c6364405f80c504363cf46cc8f5b054e3cdc9278bf9068e48fc85e8df117fa285c93c8e4e98771b947e486e70dbe098c1768ec70d923af436e85d522f52d4e37286e71b7230c461a91130d7a2d4a5e8c6d1060a1b9a6dcc6d1186a30e46b08db917be2f4461d86d5027a36e45ef8c35187235845e88c3b16fa1b5261dcff11e9e3e3a5bed29d0dae2f4459786e716fa36e45ef8c35187235846188189254e354c8ce8f6320d6372c1918bfd18762c7a5e8cb2f0dce2df494e86d71b722f7c6628bd10daa1b2c7638fc90d921b4461d81731dae04f418386e5163e433c8288ebb1c7e192c7da8ce10c4e3f5c3748e8320da4172670c6e521de4604374862d1fad2f466dc91c70d9536e66dc929d0dad36e6373929d0da236e46a99195060a2f426dcc6e70da21b3c5be8c35187235846188db9031247f4670813d222636dc8358dcb18760c8c58f91c09b731b443738db9060a2c7a6dcc6cb165e1b3c3738db91a464144368817316fa4a945fe86e50c5a2c0c662901b25163f248368cf517d14a963738b7d17fa1b3c42186d102e640746dc86d51a461b9431690511b8e266c4ad891124723f3c68088e31a0e487c4b5813302624a744ea92a5149a3ffc61a8c391ac230c480a8c9321fe37b47fa86dd14461b247118b9b048a428c87a8bff19fe2edc483913112ce3c9c7849037143228bc5228f2b1f920c1c8e98ed9158249244b18f291b32493c50a8a2b14823c2c5ae8ac523b60cec18f90191be249747878ea51e763cdc91f8a11144e28f49298ea1158641845f4ccc717d23a0a8edc31504ea064c6eb83570cba476a691c3050da136e636886e7253a346c1828bd196fa2c7c5978bfca5431b3c73b86dd21b64a8463d804d1c3e07245e880eb1b712f1e5e38d22a1b71b3c17290daa54b4a9494e86d6a54b1b3c952929b0d954a965be81930da22cbc88692a496fb1b9c5be915b03261ba469986d10d7a0c14372515ba53a1b5a699cb7d1a66062494e86d69a6734cc94e86d69a671b547f886e716fa34cc61a8c391ac230c40c986e90d36456c2c085851f1a400c8558f8f1fba1b2a801c1930dd2098c94e8f4f1a421b4436783052006354c8a28e0aa00717d461c8c3120063edc1518e9120a2469477986a71ac945168a286cea2b71b545be81930dd21a6c7f886e71a66456c7a786d10d9e45e47d19031228b06a48a286cb1d8e1b227d1cc35187235847b18d5320632df40c986e90dce4a746998c35187235846188263221a3edc372905123223bc481885791f460a8a8bcc6cf05da3fd42c186c9221a45e4865515b8daa1b9c7f88d33186a30e46b08c3122b642ac7c78fdd0d95456e3688bdf1fea160c36786c9228a3bc488186e496fb2df43654fa3a0063e325bec6d11a664a6c36791c70daa4a745be92a6a38f3fc48e34b7d8da21b9c5be83050dc92df636886e7060a1b4494e8d3325361b3c61a8c391862354c8ce86d509563b5c09e864b17be35845be8f6320d63f148d48dcb06461ba435e90310da204f46f6862d0d7a4a7436b81731f920c1c7028de91912416466a8fa318f52df636886d5027a4a7436b86cf02e633bc7638e3f1f920c1c3648fb516fa18b4374915b08b246041e69283224e3dbc18990f2a5371b4494e86d702e630d461c8d61192631547b88d5320a21b9c17680bf25361b943168dc7248233146708f8b1d8e4a2c80d8e7520aa1b547e486c91fe2471c7498ced0d361af48ed8edd1bc615e46cb4ced9d8e1b2402c8cc504c604c409986e919da0c5413a90f717e631ec6d182f917662d8410082a6a48318b413190510da2382c6f68ff50b0a160c36e86c9232245f410d8e230dd22e6c5cf824524d54a6e18286d098ab358c36b52459be2235a672cf3d19ca491262fd0b3247534ce3738d330d9e317c5268fff186a30e46b092391f9e3404618901519261b444ad929d1e261b5c4ea817318aa4a6c37491950326346c80e8d53018a41440988e0b1086238c7fa8d070d92487c06d8e2312d62e6c18a8275248243d46eb8fbd0c5a37b45ff83230dba288c67f8bb70daa266c851890722623c6c4b38f311e4e33c47848ce9206e28645178a451e5647a471c86c115823d045628b5d1e1629045158a15249e36646c88f2912ea258c73591a6a3d33ffc91c8fcf1a02341c90f896b120e44c44b38f271e1240dc50c8a2f148a3cac7898f1b1e6233c46748bff187230c480a865705fe49747868d1312c63ca46cc924f142a28ac52091e91e16289c5ae8a111e7e48fc5628f3715824a442cc86c1245e493294dc6e70da24a7436b8c551a6605cc4ea86cf12b6317c5268fff186a30e46b08c930d96210c94d91950326354c75c8e0b1fea1b2406d8e2317362e7c18a8275248237b48ed86dd1446197435286af21460d5c73483231fe2266c7c6857721a54a6e36586e70da24a7436b8c551a66) (ReplayFast.packedGroup 6 0x3d6456090f713364a7436b8c93061243d47d4913b163e1b944ea890f12b6405491c88e317de3edc7b880bf018a063c4218ded0dba288c5b38bfc97df1b446f98bd10d9e3d3c7f891751bde45cc36483071f923ea437486e5253a1b5c6dc86df20a21b2c5f781a9237e45ea8bad1750da237cc5e8929d0dae3f247d486e90d361b3c7a78ff120e641c471a90510d962f44367846d08ce3ea437486e51a963f5c6678d40a2eb2f4436784ab1f921b446f98e3f1f521ba436586e50c5a3f5a87bc6d11be64a747e48fa90dd21b9409e8ed720a21b2c87b8e3f0c5a3f5a87bc6d11be62f4494e86cf0dae062487b86c91dae414409e83071f923ea43748f4f1fe236e46f78bef99721b7c13186e51bda1b7410d81c31d6a2fbc84486bd0c5a3bac8ba4fa98da22f443678f4f1fe21b9494e86d71b721b7c6498c31186a30e40c98fa9027a31346a98d1b0d9643dc82886c90dce0c8c184830704c647fc6129089219e3d646f78cb91ed24134696846f16aa061a7b4c6d11be64a7436b8d1b1926388c66f83151ed2375a5aac6c90c5a37b436e81c3171a447403f8b54a19f3f24368813d03261b946f98cc51c7e433c63d83130c5a116422f91c9079a134c6924c4d8dae37cc5e64fa98dce1b445e8929d0dae064c8ca8d5321ee1b243678bc920a23ea423684671e9e3fc43728db90dbe3134826921701c203646a582630d96309422f8e1718f6402c36e8c97062644746ae8b770c92489a5bbc6c91b721b7c36e81c304c641343688df317a24a7436b919503261b3c6498cb91eaa2f5414e8247171a05045bb4c2585c6309287bc6cf1fe23f543655217998a1c1c90b4c4d8da22f4494e91951aa61b3c7a78ff10dca36e436f8c391862324c61a8c4d198a3d646538def22e61b2403f8087171a37b436e4f699c3641440c983570cba1af47394c4d989a2cbc3688df317a24a7436b81930d9e2f248ca8d531f523d3c7f886e519be3d3409f90711f920c1c7b486a30d621ab487b90510d9e3d3c7ec866f1a6218846ae4fd99fb2420287bc6e50d9e0c7c63d8c971aba18846f14f6999261b446f98bd1253a1b5c18490f51cea0c541838cdf027e05048ca81930d9e2f245b690511aa63ea423389d512b6243c89d8cb512d63c4c4cd8f1b1e623d3c7f88b1f0dca36e491c8fcf1a023a0c6638f6906760c7c6f88c7b255a235c64b89051aba366c31089671e4e3c2481b8f1f017e09d4365884321ee34ac5ca8efd05f22c0c5db925d1bf6240474c866f0cda492475286c11ba6258c79d8ac124be3ca47918f371442493c91f8fcc9ed34a746eb86d6989b1b446f98bd1253a1b5c36791951aa63d3c6498c31186a37ac626869b2226331473a83151bad3ea63688bd1253a1b5c0c986cf1e9e30c461a8fa91bd6313434d91951792354c8898cc50da237cc94e86d70dce36e436f8c9304c6383c696904d1cea0c546eb4fa98da237cc5e8929d0d9e1b5c0c98f4f1fe21b946dc86df192630c461a8c391f4e3ea483986e723423da466f8309198a3d646538def22e61b24711807f062a373c5d9926b043637b436e4f6997a24a7436b81930dce1b3c5e490511e9e1b946dc86df209a34b47b486cf1b721b7c36582631d6a404a6f9c17302ea37ca5e8cfc917a22d4c8e986ca96a73f243688ac116a61b9c1838309192643d46dc86df17a21b9436886e90d964a7436b8d1b0dce098c176862d02e6064c62a8d5311c62c0c82889d510863a0c58f895b187230c480a8b2f1b6a47fc663831f133637c475e89111c521b7489a86c906d23b1c91890691bba323485892731f0138a637286cb1aa60dc48998cfb08b638a47b7900b1d0e351c6ca4ebd8dd236e436f8db5063e098c17686d10d964a7436b8d1b17a21b9431690511b8e05cc0c98c931862045c60e86c91d7a388c82d86dd04ea0c541b891331f7a3aa47438da296a71b2c5e886e51f921b9c6dc86df16a646fc8bd4b5397a22c7c3688b2f0dca3f24373929d187230c480a8db912b60c1c36b89d519260c2487a86df1b6a2d4c6258a39108648e47e78d0117fe33fc5db8cb3120e0bb41318c4f1aa602fc06290a92262259c915896b1e4e3c4c7928f311c8a346c67b8cc702e6399c0c78ed7133638d46248ac1186a18b46c18e051bda1b74511821b226a0a9c3648f5b1faa24446dc8a4f24723f3c6808cff19662edc483922b12d63c9c7849037143228bc5228f2b0dca18b47898f251e623c7c6748c391862405476c924912c63ca46cc924f142a28ac5208f0b16ba2b1479f8e9d15863a849298a3d144e284491f8f371e7a3b244ba4fd59e9e34aa7adcdeb0dbe282c50490a31c9a0744141804f050a3d6c7ea8ce29c8b1b7c3728fc90dce098c5608b1f149e414447186bd0c5a32246de8e4512ea1b746c8821b226a3c8415386c9206e0d1c1b48c0724623c7c5fe891118bd42a659786d10dae05cc4ea8ac1163e1b944ad8db924723f3c6808c391862405436a899d1dae47fc82b813d23fa04c45fe8ebb11c637bc6f686dd14463ad448890a896a71b445e88b2f0dca3f24373929d0dae05cc649830921ea27546dc86df04c60bb45608b1f12b648e47e78d01187230c480a8b530daa267476b91ff20ae04f495391fd026604c45fe8d53017e238c36588431d762ffc35e8c171f3e1b745119193217e42a25a9cdb90dbe)) (q (ReplayFast.packedGroup 6 0xa3c74b8193031625cc4cd916b1b3248fc92788e323b1391e36e86c915824a744ea91951c8e25cc03f92131d5a41b40ac8cf51b523cca5d8c24724bd358e94e86d71b163a247b68d630da933be36986d11de604fc06c8b9319de2ec48064c97a39643646488c9718ba31ea6c5cd8b0dad333e13a83091725444637386190cfe422432586df060a098c8888ccf1ede1ba48df85d1226647fc6a986dd0daa3ad49075173a2e619248f54c6fa2e631ba768c4ab1da131be63784331abb3d3c6ae8dfb1f61449634f9124a56f4adc8c58f4f0d861dac35e86d70dce1ba45e492111d66064c0c58f6d0da61b2c6a986d11f5a1b7c1768263221a36d47e48deb22223d347e584831d6a3e9c7cb90e30dba3fc466d8ff31c013f2e36591111e9e3f2c6f78e0b1b4a3afc66d8c3f1eae349433f84c51f2e437c23f84851ef53d360c986d31e9a46727d6c6cb0da63d3c8e38bdf1f5a3d348d752b78da2462c36592b7170a1b9c5e4921123323acc7ea8d1b0da636f461b8c2f186a306c7a690209b7b1b2c8c586e7242246648e5910d1f9236f467586dd1fe244d47d451cba38e472a7eac6cb23161b9c90891990dd23f246618ceb17a2471c7f886d31faa19e488686c921ba35aa675c6cb23161b9c90891991e9e44e48e591ab0dbe44341768dbd0dba44d475a86c91bde0da46754cc38b9219dc3168698a3973d3c89c91caa317462c3738cc323be414436886cb1fba36fc36e8e17091a3bac68186e89dd71af47754dbf823218b460386c91b7e192c5ef8cc31fee3f7436891df20a23d3c6338ef11ce6165468186e91dd6196c776849d08d63ba2633ccc31fba1b448ef86bd1a061ba2661c62d20a23d3c3738cc31afe098c6a18f670dbe319c863864b24321af48be8eeb0b2a166c24e84f509ee13c460052199f921b9c6618f4f1a8635fc7b38ff123561b4490c91df0dd235f48ca86d30d96444489c4cc39f921b9c368862d2432477c8288cc30d7a443437491950da61b2c6818cfb180e444489c86dd0d92471c89a4cc399863f2436891df0d961b9c31690ed1ba63b7c3258ef9237e1b7a876c62d21da0a7a661c6e70232045c82886c11da21b7c1318cc30b3e17fc6fc86dd03862e2a661cfc90dce41443608ed10dbe098c8ef92190da2330c7b58eb30c5a3d3c76f848f1c22121483a8deb02f2408c62650758d8237bc83a910d1bb1477e368918b1eca354c31681130d963f2460386e70d9235f48ef91d517a206a43168cc5227235f47e48c9123ba3bbc73a51df9eca18b406d86d323be331493a90e11afa2fd28efcd531836477a681c6cb1a064a7485c910f0d96414463286c923be04643658d0320a23194364929d21723f243698d711ea601fc70d91030d963194364862d1e9e346436e8dbf201e390c7238bdf0c9635fc6e9917f1f1e34fc7188c731d7e154c61e8db8a21f1b4c2e48fc92206443a7a9d051253a35f43728fc918ca1b247a986d3232a354c8ead1d523bd3d4e82881131a0635f43728c650d9218b41848fc919be046408b8f4f1a32444436e91df1f2636fc6a98bdf240235fc7c78f531d7d340e6818df30dca1b4c72d905b0b921a04925505ba42241447b28df30da6340c3728f4f18ca1b2482d864b2322056c5ef91c70612396c7a98c791d7e322c7c78e191afe34848078fec9ea71b948288c650d92416c2e88fc91fc61b2482886e51a323d1c69286dd21f24acc01e8f529b7340248414f4d8da23d3425e8f4f189a340c3658ec7229a1b247e4905b22222f7c7ee90aa989b3aec3654d63834648428efcf4f239637b46b5519d9e9e3acc8a68ed5233a3afc8ef86dea3972f7c8e55265a4d247dc9324fa99faa1b227b2c1af24213f2e7e58f64a3c7478c01e86dc97a31b9c5e883050da12f4637386d11be62f4494e86d70d9e3ea436a8d630dd231340c4813d1b721b7c64991b7064646045b68dcb172238745b18b8104c638445d6904d22324a5c09c8fd318522de4183928306262f9c0b84bad8da237cc94e86d71f521b540c4813d1ac61ba41918dcb1926337c5d68b7118ee0c546eb4d638dca1af46b14ecf9d9e39f26b1cd6320861b445e8929d1f521b5437290f10dce1b2c76b90510d9e36e46188c651dd635e431691a92232116432c90c922fa0dbc7e48e851ef63f6c2d24d638da237cc5e8929d0dae3ea436a8ed720a243c437281890dce358c6a986cb027a1b3c6188fc906120c1c775862d19123f5c22f8de91f3e33548c980e9171146a67e48dbd0d95446682891190d9d2e2682886d50d9e2e249418c7b235238747cf8e3f223344647128fb4a07f40fc64a8f48a1e31b445e886cf253a1b5c7d486d51f921b9c18387590c86192437286bd0c5a378c66790f11a82117a632c43518ca37127cfcf9f1c4a3d8a7d4c6e70da237cc5e886cf1f521ba434d8ff11e9e4a7436b90f51aa62f348d08fa708da119c6dc86df1f921b946a586cb0dca46fc6ac50f58da22f4494e8c93061243d47d486e90d36256c48786cf227632d44b58f4f1fe22c7c4ea8f131b72293c91c8fcf1a0230e46189015186a43dc4cd8f1b1e6245d48898f5918962b045978a3917de41c42918975108635a45ff8f0919fe2edc81b8cb3120e44c48b58f1f12ce48fc6c88d99249e44ac5fe4bef986a30c43688df317a21b3c7a79175165e3fc46f791731872) (ReplayFast.packedGroup 6 0x1ba46c68d9906463a0c656897312b6238c3698e6b243a243c90f896b1ad2210c3658e6f19f2235c475890723e2259c6c8915f133a494485e80bf018a3c4c6ce8f1f198a453489c86d125123ffc5ff8a4524f23a7c93189631e7a43ac91f8c81142e290468e8b2f1a22383c6638ef902a6056470c91bb0baa372c5bd9121172e1b745118b6319ae3934729820b24b240fc8a7507f8dd209d468881531c3241fc6458d611f3d44de3168fc91a0936ae78c8cad0da6062c6d54d199a3244da6a0c42f1a82352c33f8f6e9da31b047684cad8da232b47b950c3a1861162656d29d0da23b5c95386cb20a232b471f8d5323922f7c7a792b7239642ec2e4861d16d9472694e8f191c7e32b43688ed720a206241838fc9027a37cc5ef864b0c5a1af4682908b1a8e47245e58bcf21823b3c7da4e3f995a192c7754b6d9f923dbc3b78ef8995b4a7478c86d11dae41440c486cb18ca1b2418492a71aa604f46f986e91b320c8c325862d23b632b45b6904d1c7e410421784372012350c9358f831b4e45fa5b6d29d1e321ba419186d11dae41448ed862d0c9636640c486cb18ca1b2418383091f924a9c05f8d5316da04f46f98bd117be385c7988ebb1a8635d408c8d771f6a499c8c08d2f1a6e4a0c08082911ca53aee37491391d760f346fe8d771ede372c6a390e92149499e94e8f1906461b4476b9051060e4a9c6a9813d17be0c4c18a8d4324ce3ed4913928323013cc631684589abf3dcc3684dfd8b921a047b74bf79aa23cfc4ce90851d062cbc66386e906463634560895b028a051c8368e1919ea35647ae8f8318f63d245fb8beb24fe3f0c70790a31bf93b3e9418ece98171ba46058d5ea2b3456482b86ce9b571ba43168fc92115429678c8d470d0242946974de38da22e4c1838c7a9aeb35d43734d059a0a378a7cccd051f3137666828dd89edf34147b74bd586061b9263ed01518f9350e6a18bd4a2cb45943694f899f1236aa8f6c3090dcd433686686d09d033f3c7404f079e0e35448f64f259e7e3c947984f1b9e7e3c6c7984d9d9e7e36747984c839e7e320c7984cf999f234027e7cfcf1a01457e79f915ea11f3cfc847526f9e7e49ba928cf3f24a13df636f8f7d207a3dfa64fcc9f0d953c8679f914917fe49e46848ea51e72285c90e921f12d624146cd89671e4e36447909037217a3c4c7928f311e3e1b9c92d8f2f16b2266c890832318ee2ef47074d1987963e6a923cf3f248d2ebe2bb857f0ccd450e63c85c90d95422e682908a995b1b046564d519a0a2c7a736c6c904c60c243608e6d1aa20a7c7078e1b1c32080c0ff914319bd3bbe9008c8b1ac1439e68290e69bfb35fc1308dfd1f3d39260a3807f19bd402670c8e1b028e337a6acc26304360a9a68fc3231d2d31be0a3907ea2e73d3c95b917318dd418667f8bb6a1cb03ac8724f3fa53a275278cd29d0dad4a565e892950d953a8636a899d20ae4a1a7f2ca171902291c79592539b1a3a5451e92531fca290c7858ea115862c0c5ae8f19158a37d479f90611a3d452e8a58e0a9dc3290c7704fdfa4f633f28afcf21206d332e683921f12d635a4793897512ce39ac6cd88d719954a467e78d0124d247dc72b92909f5732e487f4bc197823eaa682c6e7060a1b426e2c43b1b892f5694e86d71afe098412d8f9f21fe31dc36a809f0646062c0a38dca9d9b1b748268f4f1aee489c8038ecd17a9483e7a7920ea2cb2e0c3ad9164975312ac5d44d259a4a1b42927c6d11a4b0c146924d9986363492784ccb51f9e340468389051b3625b44b38f271e1240dc6c88d99249e42f450a8a2b148e290c68e8d051e363cc478f8f2d22be3f7c67a8e7f15f62be479782ff1e7249747528f0d1a11349658f86e516063634779862d09561b444ad929d0dae27545978fc91a4a35646ec8d471d061b046638ac120121b544ce8e4903160c8c688890f1dde34bc5d786cb10860a3c13d82791c32452465e91951b52362c0a386d312e6056c0ac8e6b1b96238c9598d1918ca2dec5df86dd14461b248908b69007a47cc6d08a4ca0133bcc368929d0dae1b947e48d251a8e18b46ac84ab256e40243698bd1232a064c6f98d53051e0a5414d91cf1dde2fcc3658f5f1a5e3ef43648ba3060e0dc48f1833919de325c36e8e2118f63fac36f81c317b235ca804c95b22761b9495b890f196a25ac85a8fcf1a023bcc368929d0dae18b47e48dd90d822b0458f8b2f1ab23a0c6638d2513aa3c4c2558b031b1a39ac804905311ae436448286df1b36098c4b38f271e4a3cc464a904d086a10dc21786c91aba3b1465c8cf50d96210c7378bff174e41e479090371e3e420c36e8245048e070c8b4899b1b32493c7e38eef19ce064c84b4fc78e562b044ad8d8d176244847e351698d924a7436b818b064645a45e48e97220e01fc7568b951f3a337401d9208a1073f2468c86e4992b1b9495b84ab1de63f248048f4f0c5a325480386432105325637292b709563bcc7e4900921b21b7c7a78b1f165e18b46ac8e83198e37643608d25192a45cc32492271ef6450488e86cb06e242b4891511d974632e436486d1253a27544ad913b256e243c65a896b1e2642d47e78d0120a624146cd89671e4e3c9479886df04c639ac46b8ac10dae12ac3168b031b1a1b74511872b223a3ad43658843067239bc5ff8ba720f23c8481b8f1f1c8e)))) (q (q (ReplayFast.packedGroup 6 0x3a0c6cc8d8d1b26331c67a8dd50baa17448df9085149a2ffc93c926312c63cf49378c7d247e3cdc875899d256e243a6eac64b1dd61ba46c68d9906463b44560862d195a25cc4ad8f1311c61b4c735921d255e25ac6b48d9d0d9639bc4218cf911ae23ac48391f112ce36448af8f1f120210dc217913720a231946a08f6f1e8a351c74b8dd51c3209d43369121229238dc6798e9b04c6498c4b28f3b1e7229349378f35247e44aa63eca17144642f47968ca322a231f2724ceeb0dd131161848cad0da6192c77586e91b52354c622899d1b1a36641918c111d063b445608437085e3b143168b03209a44dc82886cb18ca1b247248e6f1086256c4b98bdf20123e0c6d3866d2436374c9358b2f1afe096c6638c7719ea32441839159244a243c85f91a31c163f0c6c39138a31b331c74151378da21b2c89b8cad0da646347c48fe50c5a36ac5ef8f6718360f349254c1b97be32b43698dab226e3f948c68f671f120c2495b91a31c16306c8d88d891b6e3f8c88d8c131f2236b47458e8d2552115c759915702a63f127b3c6cb0d161a0481991391fc6382a8c6cfe5234644dc6d58bdf231a361c772876f0da21ba47b88fe5256e0c8c0a98dcaa31b2f7c89b8d87231a3d9c6298c571f423dc43688fe5256e3e6c374832302a6372a7cdc6bd1b553e867598c111f413f9689b8cad1fca3d3c5e48eb31dca3e6c8e386ca9fcb18b482f4d519aa23f92929cd5124a53cfe79f8fde9e333c6494e8fb6a4cb3cfc932527da4fa3c6262ad29d18a9326679f8c98978f35445e351d79e7e475a784cf3f1e11476679f91d8a50b3cfc94251dba3b63c627b2cf651e31362e94e8d8aa16f4a7485b52a7a53a4a9a622cc451e31421e79f90869dcb3b9478c4ef79e7e3bda744d29d1d113b6e76d8f189ccf399c78c4daf9e7e36ba5b3cf3f16cd2d6679f8b58a03b407478c52259e7e489268dd29d1a35473e8e78f189c9f3cfc7274fe99e7e3fa267ecf3f19f9346694e8d1aa33f467c78c4eb99d723c62916cf3f2459343e79f8d0ea4773cfc91d52339e7e48ca940cf3f250147be6a891ee994b3cfc652527f9e7e49fa8cad29d232948fe79f923e97fb35445fe51f39e7e47ca91bcf3f246d465e8cb8f189d174a747455181a3023c628c1d1831e313ace7598f18a1433cfc8504cc79aa2331a64ecf3f1939367e79f8d9e9e5f3cfc7974ed7a53a3b5a65dceb91e313a3e94e8e8e9b534a746d44c1183163c62958c1331e312fae0988f189a8706bc78c4cdb818a3c62637c0bf1e312ea60c78f1898e7062478c4f4983223c6277dc1a91e3138c60cc8f189a23069478c4e1d83463c628dbc1931e31455694e8e889ee34a747b84f6da53a3db27b5d29d1ed5417e6d586bd1e324a7448786d120be031405f9155226e1ba48db8d511e323cfc36586d11c3a453476386e91b1a0c8c0c58e83195a25cc4ad88e30da639ac90e890f243e25ac6b4899d211e210c7378cf911ae23ac48391f112ce364492890bd1e26367478f8b2f1a22331c8428bff24f23a7c93189631e7a3cdc91f8c81142e291c7188293051a386456091ff028e44847e481591b963c3c6fe8ea522723ce47ff8f2f1482496c68e8efb041608246ef4e319e32354465686d30da21b2c3748e311c3a3a0c5978cc70646062c7ae8f491f0538c66b08fc91bf93d2678c84ab0c963b44191818b195a1b4c74b8e6b10861b2c737914d0da234448428bff24f236644878bdf1e9247fc1538fc91ba608148bf8f6f1c6231cc1e68ba89e933cfc78c8ed115822c0c4ce8cad12e6256c47186d31cd6210c3658e6f19f2235c4758e9f24c6258c79e8f37247e3634191818b017e031490e890723e2259c6c892510da2098c5268fc902a60c1c7b791811b963d242ea8b9716c6342436e8a231c9a412a70ec6e9064632b43698c1b1a2235847cf8e1d1e32062c13a8c6f1c31387678c8cad0da6306c6b08f9f0dd20c8c0c58e971f92054c7b78dcb1c3a336a8aacd511e323cfc4ce8cad12e6256c47186d31cd6487442186cb1cde33e446b88eb120e47c44b38d9124a244dc6198c371872322c76a91b325123e246f68ef30ba62ffc1b486dd14462cbc56092791d3e498c4b18f3d1e6e48fc8aa86e91d06062c1918d8d1a22331c70c8d591eba3e0c5268b031a8640648ff8ff923e62fac9584d439b1a30cc61b928919f2256c3698e6b12e6238c6bf8d431f3e428c608904b1e063c3a8aac6bd1b55417e94e8dab1b161af43744f9b8d961b4c7c48ed31f36417c8aa8cbb23613b4e5ef92a908ae11547555137a53a36ac6a98d8b0d7a1ba2825cf3f142a28ac5088a2714863c4c6418cf111c6332c752908f1e7242f492c8f2f148e39fc8254daba53a3c6465686d317be18b43658dab226e3b4c6a98d7123323f747478d8b1d663b947cc8ef30ba2346460592a90da23ac48fe8b73053d3b4e78c929d195a1b4c31686cb226e36ac95b8ed3220e3b9433c8f710dd241fc68f51079f92341289bc5c90d023e62769cf191b5632b4369862d0d961b448fe8ed517be44e46b08d871ece314c62b8ed3226e1ba47e4908aa26f4a747b88dab256e0c8c0a98dca9b574a7465686d30c5a1b2c6d58f711d123a3c5e491371a8e19e4340867f0dd20c8c8838e9720fe3b1c66b86c8a0ff1ba4191907f0da1335e78c8d511e7e0a4c560828d0522) (q (ReplayFast.packedGroup 6 0xb8c5b686e91a5e386c70c81471a2e2f446f990331a4d345e61b8cad149e42d47e788e312b63f243688f73256e243c665913b10860c243168b6d1a8e3b946ec86c11d5e32f487e83391a5e1ba470c91211d02341c4828d9b12ce2ffc83c915f1f0a49bc85e8d8f1e6a48fc6408a471e5632d44b58f131e4a3c7c7968a171a4a1b2470d8ac10dbe12ac59790890da625cc735867f2566345c6cf8ecd24a639540fe8a36986f12ac7e486d11ee643f4421895b256e243c89d88e3216a3f3c68389051b36259c65a896b1e26332c7928f4f0612323c5978bd32112266c8478f1f186e30e46498bd1238e405465e86d312e62ffc73586790cfe44946c88cff174e1ba47418e17200e4944581916b198e1b745118627247e47646a08dd8986f256c89d8fc90da23dcc95b890f196a25ac78990b51f9e238c6658f251336423c78f84ab21fa210c68389051b36259c1848c8f165e2f4c94990331ebe2ffc369897506e233fc5db90790dba288c8b59251247e42f46408a47186e472c63c91390dbe293c6458f5705c63cac6068df11e0618b464e90a11bb22db451386c10dd23a0c5218ac1215e48a46634c3792b642d47e78bff19fe243c68389051b36259c83c9251196a25ac7898ccb1e4a423c78f8d471ee62cbc5e9833d1f9230dc33b867d202a1ba474190d9236e331c31692211bb237c458191d91a831b0456051258daa3d3c21b91251a81436e95b90d90cfe19f436991cb1aa64652647cc8f0da218b47b94c8f991e0ce419e8fc921b617446da905118621b547b78dd91a8e3b943b78d2f1a6e488437486c123763abc13a8e1902161b3c6568c1d0da2349436f86c9028e41146e5829103fe080c6ef81591ed530c66da905121b617447e4908918621b3c7a786d11d823be45b68f6f0dd230bc77d8e1d236e1b4c33f90d90dbe3494736904d23123b32617d0db0ba23f2461886cf1ede351c7a786d116da1ba46da905121123b043648ef906722f4c19e8d2f1a6e48843608d251d5e09d461786df208a374c148821b0cda465436e86531d4d41162e8914d191e0a7c6a98d43208a37b46f18bd9199130be6928c2f1fc6472c8468d5322fe0a7a618d0b51f9e36d482890db0ba245346478c31185e30cc597895b1e260ce45e98fc921120bb488f8e5102324ac45f5810b022a1b7c5268b031e8e24446e488e311ee380c7f185551ede37645608d07199632d436e90b31a8e1dbc482896b11ae1ba47418d9b1e4a23ac6468d8d198e259c4808cf52492258c794915f1e3e2f246978d3704f609e470c908d24ba37947c9866d1cae061c2ba8f85133628e49234bc99582256c4218bc89b6b436c2e8914d165e0ce45e9895b1f9242246da921105da447c72886df16063d1c7f190f90aaa3dbc6ec90b11a8e1dbc36086e91d062b046468d8d198e33d4747884317913a3e374914d191e45547478d2f208a43fc69e8e1897934adc4888c331f9230c46178e03191e3b948db899b0da625cc7379224a42317448a68c8f185e30cc7e486cf1e9e48445e486d11eda466477c8b6d208a46c47b786e90dbe46dc369867f0d8212ac760924f0d9237b436e8ecd1ab2386470d8b7f19bd36d686d85d1229a323c19c833d1f921b547b78dd91a8e3b943b78f7122aa1ba46978d53208a43f46f686dd1b6a1b3c82f86d10dbe054c0ac815b1b42372c5bd8bc30d822e326dac6e90daa0ce436091bb01d636d286dcf730da138de6a991991c6e41448be4fe3a29a3f8c7e485531e8e1b442e88f72a0c731cc8314db58d920c8c6da86df195a362c6378cdb1822210c36580f321b60a5414682971a76460c7298bdb06ad34ee0778c11064634ec7e48bd5254218b47c183570d7a351c68250db81e60c8c6da86df195a1b2486d8d8b18223fe469d8f27236a43947358c090da546d66378cdb105620b473791b50da61bac8b3831305f20d5a793c9731dae1b42872c3231b6a29345118c6f0dba336c872899d12b6415c36f8cad122232d44b588e3243a24146cd89671e4e423c50c8a2f24f649244b18f2924a228545158a471e5633e446b88eb1e263c6c6788f2d1ff234ec077906d23fe2c0c5978d8d15823a8491f8a111fd22f1c51391b9147228dc5218f071952457473f8b5924ba448480c81f904322ec2833d0671b4d32b66568f730da132b63688cad0da644dc8f890e720a2430c5ef8f4f256e3aac92b90d91da644f2873d13720a247c4873906b0c5a117a835c6e90646304483583071f9244dc82886cb18ca1b2465686d323e2385c36e83092186478c7bb92a9089a3dbc6a38e972376386c70c827b021a051c88c8dcb230243bc5bd8b69220243e47aa50e7995a1b4c8358fc921cd41ae36585c9226e414465686d323e2430c1e791cb079a17442e98ef3060e3f2463286c91c2e1b741848a2323c639ac4b9864b0c5a117c2268f9f0dd23044191906b19b631bc8a5890f223246045818bf6a3031ba41918c112302372c5c88b6325063d7473c8e1904f231fa8a5cbdf0232452a835cc111b52054c8354f9f8c5a1af4845506b8646372c8358f9f1afe3bba622cc8b240147c6656897312b6238c3698e6b243a1b2c737884319f2235c475890723e2259c6c891371e2610bc21b8c451c3a350c7e48309060e4564957890112d635a46ce915f1e3e2c0c768864b1d8a2b047758b2f0dd2) (ReplayFast.packedGroup 6 0x34bc70c88e3191623ac6b08c79120e44c44b38d9122be3c7c42190ab1e7e266c67a91b923fa051c077818715f6323406a8b710cca397c9598ee31a1947d63748bd1236e31e46978c8b1c320c243685089991e3afc87e86cf05da1b7c31682e512222cbc5e9833d12b63f248448ef30baa174c56086d1061247d48a986e917fa1af48458d050da625d433a8bd11be649b46f891391c6e36dc8fe899b19763d2442188e3216a3f3c956921f12d635a484788d711d6241c89889671b22494485e8f131e363c7c8a98a230dba2ffc93d922d24f2492447c88f712c6042c92a8f3d1eda40bc91a8cdb142a48fc7274cbb9ee2238c421810b11ee4a028facfc90da218b484491f50d7a422c68286d30d5637cc8db8cbb1ce547d65978e83198e43f436782ed0dbe36342e98ac10baa288c36e8ef3216a3f3c5818911191e256c7898bd3067a3f2418491f5237a46546c9920111c61b4c4b98cbd1916332c6838e6b1b3a31e446b8fff11d6241c89889671b22457c78f8e1b1aaa42c4646890119ea210c67e4e1b9f9e238c68388d711d6241c90f896b232a25cc6c68b0305da293436491211c36395c93c908719ea46e457c9213069204548aa51f5a1fa1b3c17686df1086354c1848b2f1d06331c6c685d3158242d47e78b03149a2444647895b1e260ce45e988e31996341c90f896b1e4a47d48288d190da625cc7358e6f11ae49ec4759249120e44c44b489631b223cf48af926f18d63c7c85e923f1902285c5238f2b1872358463c90ab23ae266c8fe904898731b4c6a98c3919160ebc25e8f891c32115c8b28f951d663a5a8fac8e321fa1b3c17686df1086354c1848b2f1d06331c6c685d315823bcc6478ebf216a18b4172833917a60cf484491f51daa0f141e58db71dea116c8fe899b215631e49058e3d19161b4c70c926b1be646dc805917122fe360409f9066a1573f3c87e89110d9e256c6498cbd17fe3c3276ac95b21fa244485a8fcf1a0e487c4b586cf05da1b7c4218cdb18de354c5978e83198e36342e98ac10baa288c36e8c8f1d7e2c0c526833917a620b45ff8cff11d6241c76a8d6118f22f447ff8f0d0da625cc4cd8e6b193647f493c90ab1b6e41248438cb9198a33d48dc8afb15f203bc0a28b5f030d3b564ad90b51f9e341c87e86cf05da1b7c421882d17fe33fc47589072262259c3168dc71222332c789921f12d63c9466d8c6f1aa60c245978e83198e36342e98ac10baa288c36e8ef3149a0b94647833917a60cf48448c3919163b5470c926b1b6e37746e9917f174a47f41b484550d16266c36491651c12423c8db8f1123b6388c84683011e3e49a494891f724ca318c83c8d8f24de3cdc7be8f2f217a48fc74a8f2d190235445218a47146e347491481fb1c9a39fa8fad0fd0d9e18b46e388e305da1b7c4218cdb18de354c1848b2f1d06331c6c685d31582175451186dd1de6323c75f90b51f9e2c0c52682e512220ce45e9833d12b642248fa845908be1b241b3836f079a0f2c6db882d23fa2ffc4cd9115174238649358f0d18f245fc85a8fcf1a0e2ffc67f88eb120e332c789921f12d63c948fe899b211e3c7c6138fc10da625cc76191051cd6138c816927911f248ec9424fc18d9234648db8f112016042c09f92651f8233d40099038a20b1b4c7618eb30a4244147c14f0d9a0e33fc475890719963c4c90f896b1e4a423c78f82ed149a1b7c5e88fff0da625cc7358f3f24f24a1493491b8974342d47e78d0717fe33fc47589070d92487c4b582ed149a1b7c6458b9f1742448403f8d6118f2388c78690ff1ffe25cc65c9087242646e288acef305da1b7c844868b222a2e943338c2b054e49ac13a827d04e2322c7118d610da6411c2648c85254543f66478b2f067a3f2484486d11ee60c2487e85d50b92174c36e90250c5a3afc8e386df237e354c8be86e91d064abc663517d89564adc7a786bd22fa3bac6bc8d051e62489c6028367079647946f051c789564adc8e38e491aed471e8e391cb18f2354c62252af92b61b447b99025256e243c4718c8f21fa17249448fcf1a0e44ec4828d9b12ce332c78992af12d63c9431683090ba6454c56085d514461b747798bd3067a0b8c8df821b1ab22c0c6a98f6524d637fc13a8c072396210c8908cbd0d92395c7408d8f1c3643346f18f8520f23cd4817926f22be48fc6789090a04b3f243688309191e3dcc87e85d322a62b042e492890baa288c36e8ef311c62cbc19c8bd3067a256c84486d5133a32b458186df149e18b460382ed05c646fc10d890f18de336c42190251a0a1af43748e83203249ac6ff8cc71916448465e914317a21b4c4b98e6b23e540963168c07095632b452786df1606238c6a3868b1dca39cc81286e90cf23bac369845f1be604f495a50259dca1a2c6a385d3237e210c66d8c6f0baa1b7410d9153158217249448a231de640649358dff0d56322c8908cbd1d0640948a18cc725322f444b991f2a1fb3f243688f7306120ce45e990fd0daa32b436f862d0956301c7b78b6d0d92351c77286e91a5e34dc70d8e191a4a46ec5bc81471aae372c7df8b7b2566478c5a88da101b2427287ecfc90da23dcc19e862d1ede2db487e86e91aa635c46b1919520a21b4c69290db053e4acc36f821b180543f66a386d11ee60c24647833917a643f436484ab186e32b477286df0c5a))) (q (q (ReplayFast.packedGroup 6 0x366c4b38d8d1cde332c8478f13243e25ac7928f1f25622fac560862d1de617542e886dd144640648c2897317a237cc8db8e3d227231e480e921510863774645927b06d23d1463b924924ba293485189631e1e28647948ea5145e494479d8a151e6e28ac91f8a4724b228447958cf5144e41b452192691942363c79751858baa288c36e8ef31f9e238c68388d711d6241c6cd8967063e363473792b120a22b046c89251217a46146a18c6f10862ffc93d92792492258c79e8f37247e320450b8e4f19ea2bec57c8c8d20da0d0417e8fe124d247dc6ac86c9193a29346878de2a30b17447798d8d158246f48df8ffd0682322c57c8c7910863cfc67a4c55965e414476b899b1f921b447b9862d188e2b0495b8911060e0c244ad90fd0da625d462a8efb236e1ba45fe8e1316da1af414f91850baa17448df8dd3197a1b7c91790b110863bda62ac6d10da637cc5e889751f923dcc3168c4721fa383c5978ed71336256c95b8911216a3f3c4718ccb211e3c4c683921f12d63c9478f90511b8e4ac45608b03060e0c2462a9215108631bc93686bd0dd23a0c8e68d8d063e331c65e8df117fe235c93d9279176e492448389631b363cf44b38f371b2248fc92892611ede473c6a386c91c46324413a91391f7a392c6d15261a17a285c3698bd112ea238c2ea85c90ba21b745118c791c9e322c67a8f4518ee41b452690a324d24982936cfc90da23dcc3168c470da637cc62a8c6f108643f4707921517a225d45978ed71336256c95b8911216a3f3c4718ccb211e3c4c683921f12d63c9478f90511b8e4ac45f58ac1060e0c246ec8d050baa17242e88d470dba288c89c915324da31e45ff8c8b19fe2edc4838ed91b3649244b389631b223cf49288f37217a48fc6408a1717a643fc5fd88f724be1ba45fe8ef71b8a2d9a92fc5d50dba351c87e91cd24be38647a28dd30dbe48bc334908d0d563ef25fdca471e5a17243698bd10ba231e464591530baa288c36e8df318aa31bc4ba90fd1c1e2cbc47192b115822fec82c8df118f649e48178e4f14222ff451391cd24be3d148368a431ba61b7c5268d1d1de23e5c8f74bd3948e3cb42e486d317a2174463c8c8b22a6175451186dd1be63154637897521fa383c5978ac1122232e47d28bfb20b237c463d9279205e393c5088bfd144e3d148368a430dbe293468e8baf147247ba76bcfc90da23dcc31692b721fa47f476b90511b8e383c8ff817902f61ba47d28f9f16da1af47cc8cb90da6389c5e88df3227248546f74ed79dae1b4c7cf91ff0dd13e5e2be8a3897832f047cb4c8f9fea43fa713c5c91c4d4986684904a9e8b3bcc2e9821b24d5329664690b1194a33d26b3cd8d1ace37147a28c8d24c12d665ac8ca0a44b48949424f998b9219dc7cc50fda1fa3dcc36850fda1fa1b3c1768a4d05ca24446478b2f12b63c4c19c8bd31f9218b484486d5133a415c4718cb512d63c6c6238ac124861ba45fe86bd2116376466186d312ea17549448bd11be2418c6b486dd14463f3c949921d11ae39dc421908f120a23ac8178bff1e3e366c7508a1924f2259c91f8a2f246636447968e951cfe4944640912ca4873f2487e86cf0c5a311c56090890daa238c82b899d05da2c0c52682e51222323c597833917a6256c6c6924325123f3c6658d07211e24146cd89671a5e1af46fa908b1bb21b4c4ba85d517a237c48318d910dba288c94988d71cee210c672925111d640bc5ff8cf5217a3a8450a92791e0e48fc51592331952291c74a8e7f1dc134be84486d521fa1b3c19c8d2f19361b4c83183131ced326e7e490fd0d9e18b46238d2f1a8e3dbc2ea8b2f1d06331c6479243251242246c68ac11606244419c895b1cd639bc64d8af919ea33964ce86d511c63f3c665908f20ae341c4828d9b12ce235c47589012492258c7949251217a288c36e8f13196a25ac78d8f1f108633946d78bff1e6e40bc93c923f1cee285c92d906312e648ca64dd0fd0d9e34bc84486d519360ce45f08e7720ca1b42697cb2f1d06331c4ad90fd12221b3c84486d511c6323c92192891f9e2674665908f193636347e4862d188e2b0419c8bd31a6e3abc69792951cde210c5ff8f0d18f2322c70c83090da14a5636a905711c63f3c68389051b36259c4ce8f13196a25ac78d8f1f1b1a0b9436989751be2418c94a8d9111ae39dc8dc884324a223ac5f18bff217a3a845049279247e2854919925a988f174c3608dd8a48743f436790890daa326c6c688e320ae26743168b0305ca2444597833917a6256c7e492430b9237f47b78dd90da625d46a38677188e1b046f890631a6e3a0c5608e7720da210c8918cc717b22f8c67a837125021b745d18bab193e35ba844d0fd0d9e18b417283391f92422464885c91bfa3dbc3698d470cee311c37490a5236e09c469b912306d21b2436886d317ae388a7a8cc631ea142267e48339191e18b48448f6f1a8e37643b791f50da61b4418486e90d820cf46b08c79227246cc71e8c8b1aa6448c9008c029ac318b47e490891ede37643b790b510863584772899b0dd21b441848b2f1d06331c6c686c11582238c8554d618672323c87e86cf05da1b7c3168fc921123dbc6a38dd90ede47d44b9895b1e26244485a8fcf0da6414c90f896b1ad2367436883091cd6235c7378b2f1d06331c3748d8d0d822b0475f8b0317a6) (ReplayFast.packedGroup 6 0x36448af8f1f246e4a125c1c6d314723ffc2bd8e3d17063dec22a83daa563210c5ff4c8f9d8e323a7eecf6d20a21b447b9862d16da1ba477d919512e6256c78992b7122242d47e78fc9188e238c6658d9d1a0e1b4c73588d711d6241c6cd89671b22457c78f8ed7165e3a0c6638f6f0612096c65e8263149a1b7c19d8d7f15822c0c18390fd1fba3d1c6d4899b24a24ac47f08d6721624a1c91f52b18dd24ac45f5905112e6238c3698e6b1d06331c560862d1606465c959523b9e263f3c6658d9d1a0e235c47589071b36259c6c8915f1e3e2ffc91d92792509465e7898fcf1996367468388d711d6241c6cd89671b22457c78f8cbd06e21b74511884320393d1e8288f131f9e238c6658d9d1a0e39ac46b88eb120e366c4b38d9122be3c7c3168dfd188e36347b78a4d0dbe2b0470e884325663a5c93d83691c3209d49248c8b12c63cf4635926f247e42f46408a17148e3cac8eb8c791e8e154c8588c8d1e4233d27b6c6d11ee618b45b686e91df646544b9895b1e264adc48890b51f9e3f2462388e31996367468386d31cd6235c47589071b36259c6c8915f1e3e3b5c5978e83198e36347b78dd90612096c65e8263149a1b7c5608b03060e43f47b691971d12362c42181591c62266c5ff927b1eea329492892491aaa397c85e89631fc6014479e8f37247e320450b8a471e56475c71e90331706448c7fb916d088e11241b890350dba288c5208c989df71b447b9862d1f923dbc6a38dd916da3b5c6bf92b721fa354c91191cf1df63444364927d1f563d2a76bcfc90da23dcc3168c4715822c0c95b8911060e0c244ad8f13216a3f3c87e8ed7133631544218b2f1c1e37ac77985d506e22db47b791230dd23a0c68d91cd1b1a331c3698973197a414c73584cb098a133c641921f178242644b58f791ad203c469a908f20da3c7c67a8e2b1aa6473c7c486c92196238c79f4e2b9c1e3a24715834508ba374c8078f509de71b447e48f730c5a311c87e8c551c1e2cbc76b899b15822c0c183830912b61b747798b6d1bb23dbc3748e83239a331c65e913523f63a2289acf130dd2346c4b98c83256e244485a8fcf0da6414c90f896b1ad2423c78f884317fe39ac46b8ba7120e49e46c690fd1aa6473c3648f4b219644d465c8a4d1ece3ffc471927b19fa4a169428cf524d241b2779c6dd0da23f247b9862d188e43f462a8e0f165e210c76b899b15824adc488830912b642d47e785c90ba2389c8a98ef3227231e49498e1f19162ffc35e868b19fe1ba47418d1b237a3d1466386d312e645947618d530dbe29348298e6b174e111c22485211bde3e2490f9279120e138c1b7896b11c623e481a8d6924493bce36883091f923dcc3168c470ba2454c7798a230dba43f462a8e0f165e210c76b899b15822c0c95b8911060e256c78990b51f9e324c5e88cbd0da625cc5ff90531cd63e7c6418cff243e49e43748e83174e25ac66389071ad2366c84789671e3e364492890bd237a31bc66d8f191ee205644718f791eea344c5ad89631e7a3cdc91f8a171c9e33d457d8af920da0c041a092691c9a0a9c684920320953c665e88973216a3f3c36990531e26320c90f896b1ad2423c78f8ac1068a0d0c6ac8af919ea238c79f51bd9d120d148de4e1f8da23dcc2e885c91de63f243168c4718aa0c2463c8c8b1c3e354c78c8ffd0da63e7c3744e1f8da23dcc2e485d118f244e43168fc91a0a351c36e90fd18aa383c6f58ed7256e0c1c70f8369181e3e246ee8cb91fde3fd480286d307622fc484a815902aa36c270fc6d11ee63f243168c4718aa1b7471385c92272174463c8def216a3f3c421929317fe33fc6458d051a8e0c248a98ef3144643f47078deb165e3b5c4cd8ac116064adc488830712b61b247a580db1c3e432c0289135009a2fb45268c0d1cce3e1c7b891551be631bc47186d312e6341c4758e6b1f3e241c93c86e91d063abc6cd8d13203238646638c7712ce258c7de90a31b223cf45cb92511e6e497491f8f0f20953e1e2e491390ba231e471383cb1f0e0d9c1b78c8b1de63acc5e08edb184211d469a90171bc2346c9358b831ba6115c9174de18dd237847178ecb2419399e51186dd216a12f427386d312ea23e46f98d191e3237c47338bfd18de2ea4726927e981b3f3c4218bff19fe288c36e8f131f1237743698975181a37cc68c8f19176e37c46418f031cce2ff463792ad1e2a2ea4726921f120e4924678896b1b36258c6b489671e7a3ca48478f3724a248fc8a34c0fa56e43f41b48f891bba1b4c6078c0d1be6399c7598bc11a92387c89a8d551a6935266a48f6118c641348154defa1fa36dc6f786df226a3fbc10d86c91bee0da48278eb698ab1b447b9862d1dae266c7e48c4716064adc48883070612256c85a90fd165e383c62a8f9f1bfa1ba474191cd198e46147b7921512e63f3c4718ccb211e341c73588d711d6241c6cd89671b22494485e8d8d1cde3c4c90f896b1e4a3c7c9588beb20a22b0442192b317fe49ec1b4837124f2492436e8a2312c63cf479b923f142e40746a1900f04f60d047279092a03b3f3c68388d711d6241c6cd89671b22494493d924912c63cf479b923f142e1b245ff9279217a363480e8e4f19ea41b493491f717263c748518e951e1148565e88df3236e135489c92151ead46167e788e31a0e39ac46b88eb120e)) (q (ReplayFast.packedGroup 6 0x238c4ce90fd1bb22b0459791ed20ae47fc70786e9060e0c9c1948cbd17fa18b47cf86bd16da384c3698d051f3217542e88bd11be64a9c09e8c731be2351c36e8a232512454c63c8c6f19b6373c66a8bb510863f3c5ff8c8b16ae3564153927920c231dc36f82191d3e498c8518cad247a24446d74bb58da62f446f9813d18f22ed48a850579d8e1b5431690571dca30445f28d04a0af0cec4ad8ec70daa098c36f8cad12221b3c82b88e321fa1b448f6825b197a210c67c8d07120a366c4b3899d1e2632d44b58f1b1996423c78f8b030c5a29345978dd91582419418391fd1be6054c3698973218239ac7cf8d9118f6235c3748e8324a23d744758d8d20da331c14682751d4233d4938923f1ace3c828fec6d11d8e1b5418382630dbe32b4367906510862c0c31691fd20ae24448f6825b197a35fc5978dd91582256c471899d1ed63dc475c8d5318de336c1468beb1b8e41245598dc30d9217542e485d10dba288c9448b6717fa41b48ed8cf5231a1b4a6ecc62d1bb13b1e76386e91f921b447b992b71f3e1b4a95bcec70dd24adc36786d11ee62f443168b6d1e9e354c8df84ab0dbe305486c4ec78da23dcc31692b70d9e3f243688f731d8e2f448ca8d531e9e346482891cd1ede436c36f8fc90da23dcc7b78d4716da46546a991b71be62f44183830921fa36648e792231ebe1b241b891e316a21b7410d81c31c4235ec5ee8dd9171a35645cf8ccf1bc63fac18f8d369e9f3d3c87e85d50b92174436e9139241e46ac75a4dc39ee63f245b68dc31edd473687e91cc9d8f43f48e686d31f921b447b98f9f1d063b1c5978cc69d8f3f2495b86cf0da23dcc3698ec7227642d47358e6f18ca238c6b4927910862ffa6b4c95b121e32d44b589731ad23f3c3699053120a366c4b38d9122be39ac46b88eb120249244b18f3d24de42f47e486cf0da23dcc3168dd904ea2e7c5608d9916063c4c7928f1f1cde0c1c18490eb1a1248fc7528c811e72367c79791f7133632b436f8fcd1ab22882640c62d1bb22b046c686cf09562c0c6408a171d2a291c92d8a4319ea34746468ca1086e17541b884631ede133c8914c659f924adc36786d11ee618b46ec8ac11606256c89d90b5060e0c247a78c6518ed3b1e36784ab0da23d3c763917322223b02632cd8d0d9e12ac4878cb512d63c4c4b98d691e4a3f3c3699053120a366c4b38d9122be3c7c7358e6f11c631943649121225e395c7c2927924de43ac85e923f142e429c67a925b1b3f210c6cf4dd98ba61b046ec50a78d9e12ac57d8af9191a41b432984370c9203648538d851d554ade4ad8f131f9242d47e786d11ee60c2418392b712222c0c3168c4715823b5c131825b165e1b7c5268cbd1df617542e485d122a6323c6a988e31086341c6658bff243e33fc4b588eb1e4a241c6cd8967216e465436989731cd63e7c6c8927b1d06457c9248cc71e3e258c79e926f18d642f491f8f2d1902285c5238f2b194631dc6458c791e7e475c67a8d551919328e93d924912c63cf4635923f14461b748518ca3142233d45138c8d20da290c6aa926923ee2d6285bc6dd060e0c247b9895b1f921ba45fe8f9f0da625d45e88df3216e3b646c88c79133649248af92511916258c78f90bd18ee3cf479690a31e6e285491f8ca2991f1b441848fc91ee618b46238efb0ba2454c2ea8a230dba172476b8263149a1b7c597825b1afe2b0495b8911060e256c78990b51f9e43f464786c901b636743748bfd1f3e1af4369897517a2388c89c90a321fe329c87d91fd20a2266c4718baf1906341c6658a3919e2423c6748a19145e29147958f41158a2d747858a41145628549288d9112ce366c4828907225249144754d9d8da23b5c6bf8fc91ee6098c36f8c8f0d92036c597825b0676476c3698d9d231b3e7c8c651db9a32388c82891da9b3b1b441848fc91ee618b46238ed704b636746bf82631df617442ea8a230dba389c2e48ac116064adc183895b21fa238c4b98911216a3f3c3699053243e25ac6b48f131e4a32f44218bff19fe2e9c4838d9b12ce36448af8f1f1cd6336c36f8c8f0d92036c8a98a4d1b6e266c93b90ff21f62fac6a1901c9b3b1b4476b8d7f1f923dcc3168c4704c61b7c64786c901b60c2477d85d122a6389c2e4825b197a29345608b03256e2444183895b1e2642d47e790fd232a238c36989731a0e332c7358d9d11ae23ac4838d9b12ce36448af8f1f1b6e266c93b90ff21f641444218bff2476329451c8fff0c8e2ebc2bd8c791c7a1a2c7bd84bd1b5949de89c88431ffe48ea6dbc6df191e1b2406d891123fa36dc93b8e2d108644e47d28f3f01de41ba77dc6d106123f247b9862d188e3b5c12d8cbd04c6293436f8b2f067635fc5608b03256e2444183895b1e2642d47e790fd16da3dbc3748e831b1a331c77d919511c61b4c4b98d07199639ac6fe8d9d11ae23ac4838d9b12ce36448af8f1f1eda41446e38fdd191e1b246d48e1d02b63d1c42192b31d2e453489c8e191d7e3cfc7ff8cf5247641b44cd8d0d23fa3b8a6d4ced71afe3f243688f730c5a311c13186df1fba3bec47190b51f9e2db437491950da639ac46b88eb1bfa25cc5978e83198e3634184825b197a29345608b03256e2444183895b1b52467c4cd92b124f232943238fe3246e3ffc89c8b8321fd48de7898ccb1b3a341c4838d9b12ce) (ReplayFast.packedGroup 0 0x1b2c3738d5f1f92256c3688ec70daa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000000000000011002000000000100210002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000000000000011002000000000100210002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000000000000011002000000000100210002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 117, 128, 169, 180, 184, 241, 252] 0x1002000000000000011002000000000100210002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

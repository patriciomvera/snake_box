import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xbf57723a)) (leaf 0x1ea1d439865)) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13b8c6)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf55e3258)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x161ebc576)) (leaf 0x1ee3cc6b877)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xdc5b1360)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x141e7c284)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x10d613424)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ce1a433827) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xce595242)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x136e6627e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1025fd260)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a6ed2a4)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xe6dc638a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x14d69328a)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x11862926c)) (leaf 0x1762cc5589b)) (.fork (leaf 0xf61ac3182b) (leaf 0x1ee39c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 58 [57, 50, 122] (by decide))⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 41 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 26 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 23 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 15 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 29 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xc6d8623e)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13065927a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xfc5f13e0)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14e8ec)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x12789e)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x144858)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13583a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1d21c434867) (leaf 0x1da3345688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xd5da4246)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13b66f4dc)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x132834)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1887092ac)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xeddd4254)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x157ea8290)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x139842)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde1ac3384f) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 36 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 10 6 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 39 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 17 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc357f23c)) (leaf 0xf21dc33837)) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12be50278)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf95eb25a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x165ec4298)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdf5b736c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x144e82286)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x110619268)) (leaf 0x1e62d459893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd219c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd1d9c336)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xca13424845) (leaf 0x140850)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x131832)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1816fb2a8)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe9dcc252)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1478de)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11c63126e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 5 4 (by decide))⟩,(up h 59 [60, 51, 27] (by decide))⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 20 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 13 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 42 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 9 5 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 16 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xca58d240)) (leaf 0x20220438841)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x133e6027c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xff5f725e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1508f0)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xe45c124e)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x149e8c288)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11562326a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1d21a432849) (leaf 0x1de39c578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xd95ab248)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e675282)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10a60d418)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x2b5)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xf15db256)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x15e6b5294)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a8c4)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021c434851) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 64 [56, 32, 128] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 37 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 43 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 28 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 11 6 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 40 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(start h 2 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xc157b2f4)) (leaf 0xfa1d432835)) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x129e4c276)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xf75e725a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x14c8e8)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xdd5b3364)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x142e7e284)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x10e615428)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ce19c23827) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x122894)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xca12422843) (leaf 0x137e6827e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1035ff260)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x17def42a6)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xe7dc838e)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x14fe9828c)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11a62d26e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 58 [62, 50, 26] (by decide))⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 34 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 12 7 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 41 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 23 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 15 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 30 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xc8589310)) (leaf 0x1021fc3b85f)) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e8cc)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x12f8ae)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14f8ee)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xe35bf24e)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x148e8a288)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11462126a)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x124898)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1418d2)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x10960b414)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda19422825) (leaf 0x18bf102ae)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12b826)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15aeae292)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12263d272)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 63 [64, 59, 47] (by decide))⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 14 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 43 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 28 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 25 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 32 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc4d82302)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12de54278)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xfb5ef25c)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x168eca592)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe05b9370)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x145e84286)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11161b268)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21a433865) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x123896)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13a66d4d8)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x105e04406)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1857032aa)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12a824)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x148860)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11e635270)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 5 7 (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 35 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 21 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 42 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 27 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 39 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 24 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x121812)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x134e6227c)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1005f93f0)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x176ee62a2)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xe5dc4250)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14c69128a)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x116e2626c)) (leaf 0x1722d454839)) (.fork (leaf 0xf61b435863) (leaf 0x17a2ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xdb5af24a)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xd212422809) (leaf 0x1428d4)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10c611266)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2bd)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12c8a8)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14b866)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x125e44274)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 37 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 22 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 15 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 44 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 33 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xc05792f0)) (leaf 0xf21d432835)) (.fork (.fork (leaf 0x820e41b829) (leaf 0x128e4a276)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12d82a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x108159) (leaf 0x1626bd578)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xdcdb2362)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14267d284)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x10de14426)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ce19c31827) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xcf597242)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13766727e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x102dfe260)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xce19431823) (leaf 0x153876)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xe75c738c)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xb615429843) (leaf 0x14685c)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13783e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe21b435865) (leaf 0x1ea3cc6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 4 5 (by decide))⟩,(up h 58 [60, 50, 26] (by decide))⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 12 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 41 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 38 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 15 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xc758730c)) (leaf 0x104a07)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13165b27a)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfcdf23e2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x16ced229c)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe2dbe24e)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x148689288)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x113e2026a)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xe21a432849) (leaf 0x17a2d44e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xd65a5348)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13be704de)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x108e0a264)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd219422825) (leaf 0x15787e)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xee5d53a8)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12163b272)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 6 5 (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 36 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 21 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 14 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 43 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 28 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 10 7 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 39 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 25 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 17 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 32 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xc3d802fe)) (leaf 0x1021e43b859)) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12ce52278)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12e8ac)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14d8ea)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xdfdb836e)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x145683286)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x110e1a268)) (leaf 0x1762dc59893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xd2d9e33a)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0xca15426845) (leaf 0x139e6c280)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x105603262)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xd219431845) (leaf 0x1558fa)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xeadce252)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x153ea028e)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1388c0)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21bc35867) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 5 5 (by decide))⟩,(up h 60 [59, 64, 44] (by decide))⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 13 5 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 42 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 27 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 9 7 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 39 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 16 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xcb58f240)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13466127c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xffdf825e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x173ee02a0)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x128820)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x14585a)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13683c)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf61bc3686b) (leaf 0x17a2ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x12581a)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13f677282)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10ae0e41a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x2b9)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xf25dd256)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15eeb6294)) (leaf 0x1ea3cc5a875))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x125643274)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 22 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 55 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 40 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 25 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(start h 4 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 18 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 33 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11e88c)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13c848)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xf85e925a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1656c3298)) (leaf 0x2023f47c881)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xdedb624c)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x143856)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1348b8)) (leaf 0x1762d459833)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf61cc2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd159b244)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xca15422843) (leaf 0x13866927e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x103e00260)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x154878)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1298a2)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x150e9a28c)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11b62f26e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3282d) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [126, 124, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 9 4 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 38 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 23 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 30 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x120890)) (leaf 0x2022043e841)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13365f27c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfedf625e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1706d929e)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe3dc024e)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14968b288)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x114e2226a)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xf21a432829) (leaf 0x17a2ec4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xd85a9248)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13de74282)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x109e0c416)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x18ff1862e)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf05d9256)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14a8e4)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12363f272)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde19c2782f) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 64 [62, 32, 128] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 37 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 22 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 43 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 28 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 11 4 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 40 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 25 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 32 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11f88e)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12f65727a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xfbdf025c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1696cb594)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe0dba372)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x146685286)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x111e1c268)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xd219c32829) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xd4da2246)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x103145) (leaf 0x13ae6e4da)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x106e06262)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x15687c)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xecdd2254)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x156ea6290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11f637270)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc3382f) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 13 7 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 42 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 10 4 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 39 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 24 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 17 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 31 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0xcd593242)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xa611421803) (leaf 0x13f8ce)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1308b0)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x152874)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xe65c5388)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x14ce9228a)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x11762744c)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf61bc35863) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xdbdb035e)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xd214424809) (leaf 0x14167b284)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x10ce12422)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x63e)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xf45e1258)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1616bb296)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x126e46274)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1cc32855) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 8 3 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 15 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 44 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 29 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 12 4 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 41 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(finish h)⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 19 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xbfd782ee)) (leaf 0xf21d432855)) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x128649276)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf5de4258)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x104159) (leaf 0x1626bd296)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xdcdb224a)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x141e7c4f6)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10de14266)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xced96242)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x136e664ca)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1025fd3f8)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x17aeee2a4)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xe75c7250)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14d693524)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x118e2a26c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 4 4 (by decide))⟩,(up h 58 [60, 50, 42] (by decide))⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 34 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 19 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 12 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 41 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 26 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 38 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 23 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 15 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 29 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xc758723e)) (leaf 0x102a03)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x130e5a27a)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xfcdf225c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x16c6d129c)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe25bd24e)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1448d8)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11361f26a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1d21e434867) (leaf 0x17e2bc4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xd5da4346)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13be70280)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1328b4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x188f0a2ac)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee5d5254)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x149862)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1398c2)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde1ac3382f) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 6 5 (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 36 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 14 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 28 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 10 6 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 39 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 17 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xc357f2fc)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12c651278)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12e82c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x165ec4586)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xdfdb824c)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x144e82502)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x110619430)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xda1ac32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xd259d338)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0xca15424845) (leaf 0x1408d0)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1318b2)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x181efc2a8)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xea5cd252)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x15369f28e)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x138840)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xda1942682d) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 5 4 (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 35 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 13 5 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 42 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 27 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 9 6 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 46 5 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xcad8e240)) (leaf 0x20220430841)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x133e604be)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xff5f73ec)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1736df2a0)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xe45c1380)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x149e8c516)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x115623444)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1d21a432829) (leaf 0x1622bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd9dac248)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13ee76282)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10ae0e264)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x2b7)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xf1ddc256)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x15e6b5568)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x124e42274)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021c428831) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 37 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 22 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 14 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 43 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 28 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 11 7 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 40 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(start h 3 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 18 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 33 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11e80c)) (leaf 0xea1942a835)) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12a64d276)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xf7de825a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x164ec2298)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x12681c)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x142e7e4fa)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x134838)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xd0d9a244)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xca13422843) (leaf 0x137e684ce)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1035ff3fc)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xd619431823) (leaf 0x17e6f52a6)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x129822)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15069928c)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11ae2e26e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1ac3284d) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 34 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 51 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 41 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 23 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 30 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x120810)) (leaf 0x2022043f841)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x132e5e27c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xfe5f525e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x16fed829e)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe35bf37c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x148e8a512)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x114621440)) (leaf 0x17e2dc53837)) (.fork (leaf 0xf21a432849) (leaf 0x14227c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xd7da8248)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x101147) (leaf 0x13d673282)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x109e0c264)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x18c7112ae)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12b8a6)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15b6af292)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x122e3e272)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 64 [63, 32, 128] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 37 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 22 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 14 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 43 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 11 3 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 40 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 25 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 32 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11f80e)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13d84a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xfb5ef3dc)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1696cb29a)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe0dba24c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x145e84506)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11161b434)) (leaf 0x1e62dc59893)) (.fork (leaf 0xd219c32849) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xd45a1246)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13ae6e280)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x106605262)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x185703604)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12a8a4)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1488e0)) (leaf 0x1ee3cc718b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11ee36270)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 13 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 27 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 10 3 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 39 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 24 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 31 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x121892)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x134e624c2)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x130830)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1776e72a2)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xe65c5250)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xc214427811) (leaf 0x14c691520)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11762726c)) (leaf 0x1722d44c839)) (.fork (leaf 0xf61b43582b) (leaf 0x1ea3cc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xdbdb024a)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xb214424809) (leaf 0x140e7a284)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10ce12266)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x2bf)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xf3de0258)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x14b8e6)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x126645274)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1e61cc31833) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 44 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 29 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 41 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 33 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xc0d7a2f2)) (leaf 0xf21d42a835)) (.fork (.fork (leaf 0x1721041c837) (leaf 0x12964b276)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12d8aa)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x14c868)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xdd5b324a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14267d4f8)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x10e615266)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x122814)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1376674cc)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x102dfe3fa)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1538f6)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xe7dc8250)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1468dc)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1378be)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee3cc6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 58 [60, 42, 26] (by decide))⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 34 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 41 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 26 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 38 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 23 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 15 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xc7d8830e)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13e84c)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x12f82e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14f86e)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe2dbe37a)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x148689510)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x113e2043e)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x124818)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x141852)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x10960b264)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1578fe)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xeedd63aa)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x121e3c272)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1ac2782f) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 6 6 (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 14 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 43 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 28 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 25 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 17 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 32 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xc4581300)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12d653278)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xfadee25c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x168eca29a)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe05b924c)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x145683504)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x110e1a432)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe21a433865) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x123816)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13a66d280)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x105e04262)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd219431825) (leaf 0x184f022aa)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xeb5cf252)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1546a128e)) (leaf 0x1ee3d4798b3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11de34270)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 5 6 (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 35 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 42 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 27 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 39 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 24 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 31 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xcbd9031e)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1346614c0)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xffdf83ee)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x151872)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1288a0)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xe214427849) (leaf 0x1458da)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1368bc)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xde1b43582b) (leaf 0x17e2ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12589a)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xb212422809) (leaf 0x142854)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1338b6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2bb)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12c828)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x15eeb656a)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x125643484)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 37 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 22 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 33 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xc2d7e23c)) (leaf 0x1ea1d432835)) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13c8c8)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xf8dea25a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1656c3584)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdf5b724c)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x144681286)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10fe18268)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd1d9c244)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1386694d0)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x103e003fe)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1548f8)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xe95cb252)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14785e)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11be3026e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1da1b435865) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 5 3 (by decide))⟩,(up h 58 [50, 26, 122] (by decide))⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 13 4 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 42 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 27 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 38 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 23 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 16 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 30 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc9d8c240)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13365f4bc)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfedf63ea)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x150870)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xe3dc037e)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14968b514)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x114e22442)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1d21e434865) (leaf 0x17e2ec4f89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xd8daa248)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xa212423809) (leaf 0x13de744e6)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x10a60d264)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x2b3)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf0dda256)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15deb4294)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a844)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x108a0f) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 7 3 (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 37 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 43 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 28 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 11 5 (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 40 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 25 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 18 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xc658523e)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12fe5827a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xfbdf03de)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14e86c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x12781e)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x146685508)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x111e1c436)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xd55a3246)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13b66f280)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x107607262)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1568fc)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xed5d3254)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1576a7290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11fe38270)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfe1bc35867) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 6 3 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 36 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 21 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 42 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 27 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 10 5 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 39 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 24 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 17 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 31 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xcdd94242)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xc611421803) (leaf 0x13666527e)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x101dfc260)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1528f4)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xe6dc6250)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe214427811) (leaf 0x14ce92522)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x117e2826c)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61bc3582b) (leaf 0x1ba354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xdc5b124a)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xd216424809) (leaf 0x14167b4f4)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x10d613266)) (leaf 0x1622b448831)) (.fork (leaf 0x1ce1a433847) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf4de2258)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x161ebc296)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13b846)) (leaf 0x2023045e8b1)) (.fork (leaf 0xea1cc32835) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 23 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 15 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 29 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 12 5 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 41 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 26 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 19 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19aa693c18f0e35349635186a518fd348e16582c70cd6348637d872e9a3f19e468f4c6f98de199468fc67d1905347628c86a50a0d346e38d855d0f62155a68cc0e701d2320268bc1f90eea07d2637c7250cc231bc3324d1585920b1463e4d1385560ac46404d11990e0b7c16a80769a1f2db45be4ccd999a27b2686cccd13d5342e66689e89a1333344f34d07999a2792652cca51205341665289009a07329447f4d01994a23f267fcca511f532c665888f499fb32c44794cfb996223c267cccb111dd33de65888ec9947328c46b4cf599462352679cca311a533c665188d099df328c4674ced998a231a675ccaf10e133a6657886e99cf32bc4364ce5995e21aa671ccbb109d32d665a883e99c332d441e4cb7996e20c2655ccb7105d32fe4108cbf1956204a66fccbf101d3376389826899b71c4c02b4cd98e1e00ea66bc2570e51335628a855a99a7157c286854499a3037438b4ccf93fe184c5004ccd93c2322c4f14ccb91b2143c46d4cc983161c6a663c71701b22e6406f4c3b8e420a345d18294994f211c4248ca18926125438e808b0e49328e4658c89119932c647488eb195b32b428f813b0e5532b609c871a995323643b788da994b23dc64888f8996712b438f4cc3916e22d43b3888a9873227c06a88a0998b3314458889f114232e46628cbd195e22c461c886110e2220c6628caf197622c461c88b3112e2264445887f10de330c42f4cb990ea1d9443b4c399142227c42b875f10b133166628c39195e21cc65e88651972215465a8845196632946548cad1962328c6508b7b16f21f52650cca10fc5328e65187f0996332c43fd4cad995a2022654cca9103132966528828996732cc41b4c39995e32f465d8cb5196e221c444887510ee21c4430886310ae2164428883f106230e46558ca71022204c406880118761ffa61cc8211036207406b8c38998b32bc65e8cbb113622744458cc1110621c44318cc3909e211c3ac88489983222c43a876310ed32fe65f87fd190a1ffa65fcca7100130e626a8716995f219c6478868997b32ec65c8852997732ec65e8caf1956329c4118825103a2044409880d100230e43ff4cbd996e20ca65dccb5108132e665c8cb7196620d265cccb5108532de4158c8d105932d641c8c87107532ce6528caf104d32966548ca5102d32a66568ca9100d32b66588cad0ff132c66588cb316f22ddc3e94cb399421f82658cca30fdd32be6528cab102932966548ca5100932a66568ca90fed32b66568caf16ee2dd43e84caf99421f7a656cca30fd932ae6528ca7100532966548ca50fe932a66548cab16ea2dcc3e74cab99421f72654cca30fd5329e65287f3194e32a45b88b6f0f9532a665087d8994f328c3f34ca5994a329c5b98b710f99329e65087da994b1fa4651c7130fc9328638787d6993f00243cd800a993b00243cc800a993700243cb800a993300243ca800a992f00243c7800a992b00243c1800a992700143a58006992300143a48006991f00143a38006991b00143a28006991700043a18002991300043a08002990f000439f8002990b000439e800299071c54388873699031c4c387873498ff1c4438a873298fb1c3c389873098f7002c386800898f31b540054c778da6002a63ac6d1001531ce30f800698e318740034c6f8c36001a636c619000d31ae30b800698d318540034c678c0a000a632c6030005318e300800a98c317fc0054c5f8a4e001a62ec525000d316e291800698b314840034c578a0a000a62ac5030005314e280800298a313fc0014c4f8946001a626c4830005312e2408002989311fc0014c4788fa001a622c47b000d310e23c8006988311540014c3f88a6000a61ec451000530ee2278002987311340014c37800e112c0024c35800e11240024c33800e111c0024c31800e11140024c2f800e110c0024c2d800e11040024c2b800610fc0004c29800610f40004c27800610ec0004c25800610e40004c23800610dc0004c21800610d40004c1f801210cc0054c1d801210c40054c1b801210bc0054c19801210b40054c17801210ac0054c1588520022609c4270011304620c8008981f105c0044c0d882a0022605c3f3001130261f88008980f0cf40044c0586760022601c3390011300613f800497ff09f40024bfd84f600125fdc27900092fe613b800497ef09d40024bf584e600125f9c27100092fc6137800497df09b40024bed848600025f5c24100012fa611f800097cf08f40004be5847600025f1c23700112f8611a800897bf052c0024bdd829200125edc14700092f660a2800497af050c0024bd5828200125e9c13f00092f4609e8004979f04440004bcd821e00025e5c10d00012f260858000978f04240004bc5815200125e1c0a700092f060528004977f028c0024bbd814200125ddc09f00092ee604e8004976f026c0024bb5813200125d9c09700092ec603a8000975f01cc0004bad80e200025d5c06f00012ea60358004974f01a40024ba580ce00125d1c06500092e860318004973f01840024b9d80be00125cdc05d00092e6602d8004972f00940004b95804600025c9c02100012e46002801f000d2e3e002801d000d2e36002801b000d2e2e0028019000d2e260028017000d2e1e0028015000d2e16000801300052e0e000801100052e06000800f00052dfe000800d0005) (ReplayFast.packedGroup 6 0x24f272ec34b18f9396e06f871699ab1c6c2af8cd498b31c6c68d8c590ac6320a72cc6890d161cea72bc3c30e59389e713881e996b32d44544d679ace2d0a72acd671681394e65a88aa994f329c4254e179c2e216a728c71d03961dc40e74e4f87d60f6c39c4e4d94a20acc5294e11990e0b247084e4b931616cc4c64e49954219fc5514e478e4e345418f83129c8b1c6c2f884710ab9390e2b881b3190639066498c809c7f271c65d89c49c7b26644cd898b131a25fc3c089769c770a443904e398e021bec3958263072538de2f885c29c6b175c2e24e3387d21c8a718c721052a1d3c1484e2f84aa1c92716c1f703de0e445db8ddc9c57064c38d4cbf997617b42f7871b0e2e0fb40288cc89be71c8c1988df299db1ca412a840b06d930e633d86770e7533063718caf8c7a1c9265ec1fb03ed32ee38f8cbb046617d438d4cbb8bf21c5a662c33106661c5c24f84e099d31c7469f8dce99d70bdc33f872499470a8c3914cb1871a1caa652cc8508ad32a652882c314a538967128ca9194a32c467a88e7194633ac6748cc5197632f465788c7116a232443a8cc1187221dc45b84b3109130e64278863187221dc43a88b7116a215c42c80d309961c5a61cc87110be21bc4428897187222b2674cce910fe33b4661889299d733b46618ceb112e22bc66288c89953386c4884e25924a248c712891319522452712ccf511c633f46828cb79c36243a67accf5196e32d44578e2519d6226265bc8c5196a22a444f88a1118622dc3b488b4996b389444a8893198238a6673887a9c4b339c674888099cf339c7128e29196a32dc7138cbe9c53329c4264e259c2e2172713c7231c4e389438b881d08ee206a713c71b103a015440d4e259036371c40e4e2393a632544ea4e21941a324c5074e1f8e4e387c38b8acf066a2b4270fcacf0d3e2b426fac729163e37345904d678e52359c59f8df51679359e6b3872e99c72d7464e8b5e9c3b2d9464f8b6699d733a44428ceb1c2e32f44304ce999d238746538ce29c3b385c42f4e1b920a386c482871f0a62241a70dc719120e05643964ccf8e4628044ff8ccf04ce1caa70cc729068234e270bc8571b0a216270ac8b5116e384e27e84f71905384604080769c1f116c25f4bd38e36062c5e9818e9c1b323c6404e0b88c2151a704c5150ab1381e348868d0e7536ae192831b1b56130a702cb0707522c22701cb0707422c22700cc47190537fe3928dff0f8a199a6ffc65f0e49316638d8dc918b2155a6fec71b0bf6145c6e44dfb8e5e1b743e286e49bf31c745d98bb7039137de38e8bc5177e07226fac4010e5137ce3918d131902011c6a34df18a861c626f7c5310e3d37b62758c829bd706d40db8c7c9bd31c8414a8c3b0e520dd41b68bff17b632026f3c5df04421c626f2c1fd023e073a6f1c0d10bb600dc38c4de1836e01da6efc729079a0d241b64ddd87360e746404ddb8e460a8c15387530d3e1c5a6ecc6330c72320a6ebcd13051d3756330872497ab07bc0fa8bd51ba707fc6404dd1844a17126e7c71d03921d5c0e64dcd879e1cb26e5c1211a9937262a9871a9b8f014c3914dc594ee193c53c4dc3891212fa6e0c57d0af21cea6dfc57b0b021cea6c8c71b0e4635f41f38d6d053e062c5f88bd319012e4e38f852d0b3a17125cbc6fb1a6e1caa5cac029172a1c645cb8db58e3e176c6da4b978e5a1c6c5cb8ba3172635f26b3cb3d167e359c37987249b7716dc2da873a972b2e545c98b9f172e367c38b875d01b9352638f85db1a912e5e5c98b97174200a438c8dbb0e3e176c6da8d910e4536f638f85ef0b2e17226ddc7170e4e0cc43914db98bb617126dbc6870d06320a6dac71f0a56129c2f885c69b67102c1714db18ee606426d7c4a70b9136b66ac86dc9b5712343924da985421c8a6d3c94112ad36964c582031319368e37d86470c22368633a87a90cdd367e07087169b3b1c7c29585cc9b3719a43924c4b8936312c6954d99875e1ce26cbc3410e51365639586fb1a4a1ae26c9cb2f19322cc26c8c71b1b221dcc0c883e70e5936466b6872c9b1f2c1c58486c30d8a320a6c6c717045a038a6c5c0e30e2d3626641860b0cd1361e38b875d01b9361604a84a10e2d360e53a8a889b032b6464b8ada9af72d246bd4d7f9a3e19ba6bec72307ce0a8264dcc9b16a535ee64d8b509adf35bc3924d798a52146469a4d778bb6129c2604c698e4231a4635862e9aeb09643944c5b8e32150c62d85409ae71cac35b87c90d7535c625284849adf0b9c3c482e89adb1c6c1f38d269ad332646b44d6b960e0e7c5844d69878a0e5c1ea83f49acf2cf42068b3e99372d3464d8b4e9acb147435a4d6387c21caa6b0c59f0b3a31fa6afcd250db935663248d589abb176c25384be9a9314ac6a44d5b88421c9a6acc64718fd355e0ca871a9aab154c3d985549aa712fc3d584bc99bb33746a8c6130e55353e38c85410f6614fa6a6c3710f120dca6a5c6730f8e19b269dc6cb1a761ca2637cc6f0e4935262cb85ca9a8f1c8c6a2878b0541351615287229a87165c3974d419936106a69fc1290e5134f664d82fb083534ee1a083c29a731ca41b6837517b60e6c6404d378e3604dc1f18cc898db19ac63686709a6b32242c7850b0a0d34ce09b838a9a6304b40fc4d2f8ae615e468f4d2d8c2219aa695c6730f8219c2694c6fb0c7a)) (q (ReplayFast.packedGroup 6 0x3dae71f8a409ed328b45204e21945a291a711ce231c41389e4c889a49e5b26444d54d0999be25ea683c96712f5340e4b3898099df33bc4ab4e1b9c3624ca795c91912653cbe70d892c9e6724644964f379e6a3cdc5534f359e623cd45494f319e623ccc53f4f31999e3cc45374ccf999e3cbc52c4ccf9c7e333c5214e3f9c7e3cac6818d0713ed38fe71f8a2e9e573cac6848f2d13793cae7948f2b134d3ca67938f2913253c9e66f8f2712f9337e66f8e2712d1337e6778cdf12b133be67b8cef128533de70d8cf7125d386e67f8e1b123538d638f815102be38d438c4f67990a01340134d3b9a761cb2721c56d0362390a6b3c71f0a6a17c425885c29ae319242438c870b22126c6b84ce387de01626fac4250605339e211803c99fb33f46734e1799fa229470b8df5117933fe67e8cff19c6229a6c9cd931acd3ce679c8d669ecb2c145894f6396062c4a7b0cb0516213d7e5818b109ebb2bac57b4f5b95d62bd27accac119c13d5e54f8ab29eab2a745594f53953e2ac27a8ca9d15613d3e53a8a8a9e9b29345314f4b949e298a7a4ca4f14c93d1e6788a38999b26c46664f45936633327a1c98913393d064c3899c9e7f26244cf4cf592be25ca712ce25129d33ce712894c99cf229467f4cfd99fa339c43e4cfd90f22242687cb551a1d34165aa8b589e7b3cf449b4cb79e7a24d2712cf3d1c4a24e2680cd0112393cf679e8cb71a0a33f46798cf511c93cf668089209e77340448f4d0f96ae343a64dcb4b1935359e59d8d669cab2ce472a4d93963a364a79ccb1b1b2532ae58c8caa9c3f2c5c6554ce1959a3382653cacb194d36065648d811c3e2b4a6c0cd8115b93cde5478f3594f63cce5358f3194aa3cbe51f8ccf9c7e28aa678c9fd19e133e64fd8cf899f727e467d4e2193ea340a71fcd071c7e38844f98ccf140538867108a109c7f286c50e4ccd93863332686c9c11a19342e4df8d0a9c4726ec6844d079e5a341c71189b91c7e2722711ce2313ad3cb64d18f2b931e3ca64bc8f2792ca389e4aa8cdf927e33be4958cf79c36245a67fc8bb1c2d386e6fa8e1b19fe33dc46e88b919dd386e70d89089beb228c671c879111933964068ce49c3b202c6724d0f9a1e38746718b629c3b38745b54d0f9a1e37d46718b609beb38745b44d939b262cb46fa8b249b27364c59a4cab99562cac6fa8b229957364c5994ce199c2387c56b4ce19b022b82653cca71c3e2b52653cd8115bd33c66788ca7199e282a653ce21143133c650d8a2499f333e46788ccf141133c67108a1699f3286c5114cfb99f633e46678a0699f3388450a4cfb94362882681cd0319f6333c5024cfb9c42284a681ca1b143d33366668d031c7e2742681ce2313bd34366868d031c7e273a681ce2313b9342e6858d031c7e2732681ce2313b534266848d031c7e272a681ce2313b134066808d0319e6238467d4d019c36243270bce171a0233e467888de9c2f386c4854ce599ca385c6538ce11956337c7134f259a7e1c72791c34d0e513c865938e3316513c7e34f8717066e1c8a660c3ff081e102c6604daf997636ba6f0cc870126378278ecc8902b604cc0894e098e36157c7044f1b990e01f403b4e2f8e521bd43788e2f06e9382e38c85631c153c6664380ad012601da6f2cde50e393c5e6438de09b971ca41ce8dca9b8712a46e14f15990e35c2699c6fb0e561c046994cd399a61c6268ecc891a393c4e26087a7098d3c463948bf717fe0dc2787c71902ea1dac0bb4d879b0e367a6a6cd4d0e5135e63528d789e1b171c38f4f0b991e02aa784c5570e353c1e2ae871a9e0b0e2c3954f038b521c72780c5590e353bfe2ad871a9dfb151c38c4efb85c61c9277ccc8b0c0d3bde35e872a9deb1ae43954ef399261882778c6b50e553bbe18987269ddb172438f4eeb8b8a1c7a774c6670e493b9e33187249dcb322c1224ee38cca1c92770cc970d413b7e0e4871c9dbb0db43944edb9912044a76cc1c70e393b5e17087249dab0b943924ed385ce1c92768c2eb0e493b3e64b833e9d9b321c03b4ecb851a1c82764cc85004d3b1e64982809d8b0dd43944ec386d61ca2760c3710e513afe1b787289d7b0dcc3944ebb87261caa75cc3910e553ade1c7872a9d6b32440a64eb399320fd2758c18d0e353abe646806c9d5b05c438c4eab82ee1c62754c1790e313a9e1e1872c9d4b32242834c95992a08e2751c1c50e393a860e7871c9d3f073438e4e9d83961c7274dc2950e413a6614987209d2f0a3c3904e958a8a1c62749c62f0e413a462a087189d1f18c43904c9d993a1c22746c2a70e453a2e14f87229d131b843974e878dca1cba64fcc9f0e153a1636e872e9d07172c38f4e818b4e1c7273fc6e70e5d39f6371872e9cf71b7c3974e7981b61c5a73bc0d90e2d39d627287169ce7321c2424e7189ce1c5a65cc5cd0e3d32d627187169c53171c38f4e538b861c7a679ccf31ca622fc66188b5116e230427888a1114a223c7148875196621da729ce53196a228444f8cb9196a227c7298e711c52224443c8ce51c2e329c6708cab1c4e337c4058751101932e6445888f197238a2738c875016621da6dbcaa11b6e2a8a737c71f0b8a1edc2e44e6d8e3e176c5c94e6b82e61c62734c72f0dfa165c6fd4e67817602e463e4e658afe347a731c71b02b604cc6644e6188ce35da72fc93b0ace) (ReplayFast.packedGroup 6 0x3b4a855ccd1176a39da854c1270e51429e2108726a14b1c5c72d8d870122011c6ee50a3927624f40d881b3190137b62748deca1431c8412a83cb1d95427e07580ed0e7142761e587289f8b17c47e2509b80aa1c8a84cc729079633b284bc2511d85357e39786fd1abd425613387229eb3070c0e08edc9dcf1a3c34b873aa0771c94378903aa0731c9481c8ee69973129c65c4d0199ca24a438d8719122a404c68089311289415682a8f589b0341546c04f3b99ca3cea711cff11c4538fe6728ff11fea38fc5234cfb9fe233ea794cce51fea3ca44d54cf99fe233e27a3cff11e8d32de6728cb69ebb33946804e1b9fea339470d4f3d99ca3cf27b5cff519ca3fc47b54d0999ca3fd46844f2799ca3fd47934f359fea3fc46728f34999f3fd46728ff1199e29b2797cff519ca3cba79ccff519ca3ca44d24cef99ca3fd46774cf799ca3fd467b4cff99ca3fd467f4cfd99ca3fd467e4cdf99ca3fd466f898099eb33cc67a4f3199ca3fc47fa8f309e433c8479c4d939e42364a655cf211955387e7908e1e9a7f34fc7ae4f5b9a7e3d6a653d055194d338682a8ac319c1424e69f8ae6a12334fc574508f895212ac63f4d758d2e327266bccd71aea1c92846c1351db5422e3948c811bba094c75f4ba19cd62e847544e379c6e1c7a844c72b026e07da843c72518fe41fc3048dd4a10b266471e8da512c225aa841c5bb0b72320a840cee70f7e3b8a83fc6430c8a31fa83ec7170162396a83dceb10ef2355a83cc98b042e263274cc721056200cc74c50778e4a021c2058ed6a0eb1cbc2cb86ff1d0941ce45b84f1116941c638f85970e3e36f42f787b50b8541be7fa8ce519ee369c6778e5f125141b615682af0e7141ae68982611d1941a666b82df19423752833c08701123752832c72d07a2054475350638e3a020c0ff8ea0a0c304948304ffd8e3a102c7fe5061806e0f4c0bd505f8e3e38a474184b11ac1417651e872314be298482dce4d20b3291482bca271461389669f905515da1ca451e8723146629145308a73150a2a645568abd194e2ba45788e1d15de2b9c6c08ab915522a545408a7120a3296c52e8e4d144e3da270ecf211602407c7b28d931c3e414e64d8e551af6414a679cce519e638744938ccb20a2389270eccb71c49332e80989129a7f1cb45718f2315c9339639488d911b6339469f8ccb0e39339609387189e433c843964ff59fea33942348e1c9feb1c647fa8ce508d638727fac7211c3a00e46724ff19fe23fd43925055958e40bc562505396b6343a828cd011e793f5e7eb8724a09f397c48a504d87c23c12825c71900560f34824c1251cd5411e0218b951d913e460cc8f90a08b0134821c02b1d91410631c8d46a07f1e94260503d89da13bc39d503b8e4a335c2488dd4a0731e9c6cd5037972a0104764503589323c526e6cdcd0e5140ce126903184c63b92638cc7118d619ba817d02f0d320ca4390502f8d2a1c92816c02f1d9135566aa871aa0572f7464050298df64042813c2b91901409638c855f0a1a334c3d08efc9fcb023c7f25023878a1ce2810c55f1905407e5868b0f1ad62be457e4ffd8e3a021c7fe501d95fa2c2a70bc93b035a24f2661ce5f12523cca67eccfd1986385a80dc1a9020a325280cca5b202f28c45225015927615dc49e50139276068449e50119a3e3684695860f092e320a69fc8db1a7e2362658c72b19621e2c75c500f8e3214342bb8e94a01b19f424b8670a0172bbc57e50098e4a335c387825aa00f1c74041820f1ca1401649d85711279400e34e90018d361cea7ffc96312d53ff60928ed89ff7049475e4ff981223c2a7fbc93b0ada24f27fac9ef1aea27c27f9c6fb08261caa7f8c9ef19ae27c27eec3991fb93fbe2848ea49fdb3a9463f4feb83563aca7f4ca851fcf2a645564fe580f23b327c9c04f1f253f8e1328ee49fc32bc457f8b0c9fbf33ac6404fdd872e1ce27eccfd90e553f6e4b5897e9fb30e5c1ee8eb8996b121c7394ca588b23292738ce710f5232d26c4c72518de347c2478d889faf347c641860b1dd139d638b84e9092e39d27eac49b1ce53f4e34984670922178c25f4fc38bb63f0a7e8c40f0e513e0637b8f810e4936ae19184e91b553f3e05a80b718f93f362eb8fb30b9d3f2e39083d1006e3b2a7e4c1f30ee607d27e3cc7f1f6e32927e2c5d71f8714ac2e74f9d87fa3e727e0c59f1f663ec46b04fbf8a6e394a7dece530f6a3bb27ddc71907a204947dd81571cd53eee38c83d1024a092c7da8e6a9f73379c7764fb78a6a14cc63f4fb582aa31f27d9c52f0a5a31fa7d8c45f19493ebe1a2834318f93eb674b87871d313eae24684e909853ea67c083fd1cf93e9e0a887191bde36e27d2c3410e513e8e38d8f991a6d3e8665d8eec9f3f1c640ce80351e1d36c638d8db11a4d3e767c08e7a9f3702dc7bd4e5d869239727ccc227045e1ce27cbc729024a0f4c12a8ced0f223b0a7cac5eb0ba63c327c9c02b016e053c7644f9182423aa27c7c721005e3e127c6c5eb0ba23bb27c5cead0eee39aa7c4c199033a32027c3c0871df53e16390825507a63b2a7c1c07d1e2d3e0620687289eff08846de4f7d87961ca27bdc02d02ba3b227bcc4af1ce5335e66b860d0e413dde38f852b0bae3a0a7bac63305661c827b9c3cb1d4d3cc67988a969ee329f454b4f6f94fa2a427b6ca5714d9))) (q (q (ReplayFast.packedGroup 6 0xf347fd51b18e3a04948b451af9a26083c83651ad82463b7a67fccff19fa41cc4504b9f973e2e9c71d514d862e45325cdc71900622e6c75651ab8e5232041298d389e6f1c7c2ec8e6e9feb1c7c2c58e6e9fe3342c4ca89a8a34b46947424ce582363b725dfcefb177e3b428d3c7250922469a6c0cf3d1b0233947f88ff51e6e2aea685cf3d1a15388e79e8e229a1b3cf46864f459e7a3d12666cf3d19993dae79e8f6a999f3cf466751a98e52102c0928ec30f223b728d3c7250de237528d2c7bb1cfd3ebe3948faf1bba35328d1c0bb00963b228d0c72d0682467e1e68ea6a33b07a40f38cc8a33707740eb8e50a3331a4c23384be9d131cbc378863d1d11465e525905ca32b1ca4091839d1d793ffe4cc8e3d1c963ffa8c9c71d08163b62791cf230e59464649d857f1279463e4ca89971b4a2584683518d95f20de457d4f258bf614742d85171960e2c243629170a04f29445298ca9204d3a5677e87a11d2942a68548f249faf30c461a8fd6a1c34384392518b9d3e3b7c6f38ca1097d31be5ed8ec4a1c3438463751638e3e165c8b14ff981063fe2826d04d0e552f065e081f4a3131cac09b90dca30f08040fd8738a30b02446c5518383fa04c485f51818e463a343a98ca2a03b2bbc80e517f94a23764529517d8e460fb40288e8a9d4b146c752517b8e5e192c74251799f020ff4743517789e613e46c751758e2e0cc40268ec9017e334279ec9b71bce26d269fcd3f1e7a45cc4984f3d9e7a25228b9c93b127a24a43be8926a2e32c1c8618b08a2df049438e858b0de2124485485d91d012f8676c8be11dbd45b61298ec2a2d706d41a8908ca2d31c74043821d22cf3b648b2c77f1d45458e38f85ed0a6e394a8b0c58b08421cba822c1572089457e0dd858d0e39457625784b118fd456e391805106623a2a8acc19f03361ce28abc4891ce52ece33587c30cd92eee5dd911b17663c2a5d2c7210636095461d4b9997322e947584dc7922a3cac38c8945128e404c4938f329a5b191c6964d979b2e1caa84dd09b1b8e1c5a8aad0951d15454e68f8c830c1e19d28a8c4751d15453e23a8da8a29b0c8439c514b891a13a426251499d3e1d6c75051479316084c4c64f3f8bde394a7a1cf431e7e262c4c689830f0225da627c4c1189e12fa67dccb31dd542465288a531c9a18dc3904e2d9c5a1caa82ad0552121338667090909eb733847ad4d0b9a1633ea65bccb7129134fe79e894aa123424469f5145a1222bca678cd81154a2aea67cccf91fe233c451d4d5199f228da849ccf9146936066c09092994f2afc6534de79bce08842f2871c9bcf179c38c4fcd9f663f342e78de70e3936468688d90a0670b1481950dfa1be1cb27c3c72508163e1a65cc71f0be232e2844c6ff0df63fcc8444f919f221c62830c21d20c1411605790449f1b3e3438f4f959f2a1c7a7b9cf730e59449e02591269c072c1c5848e031aa1430e1d990c2a1034204392507ba0f61c6a7decfbd0e3d450e2c4850b0a5a3a927d6cfad0e413cae79d8f2a9cb71c5c0488e5aa2831bec73f513f8de239f289ec6ff1cf944ee1a88c7ca273162c73d5031869e40c289bcabd194d44d60278ec8a26718f437f8670a263119c2348ecaa25f18f4397512da0da3a6a78ac4891e29367e0268d9ea25714447f75129a0aa3d6a893c0af029e410a892d109220e1ce25dbccf719de369c8098926a227444c7248724a137426c23b871a9b171c5c72d87531b152ece5d98bb71d39448e8368ddaa2432aa488fd093157236026dfc93b1b7e24f288ec0f309e21c5a88dcbbf178a3a725ddcbbb17823a7288cc4c30f3a1312810c5632041399649d893d202a399288bc5950b2631fa88acdc119053fe65c78b8d170e374c7fc511395420bf45515111916e22d407990730e2d43f65dd90fca21f17bc38b510d9c521ef4775510b9ad6363c395510794a2441c529510994a6294415e8722a20f0b0439151058e3e14ac881c5ed1d05440639683d11d4e419429b871aa1ff2bb457750fd97823b7a87dc31b0e493f4638f8e530f5a3a0a7c0cf811fa21c7287cc72b073a04c465850f78b0a127465a50f59fba04040838ddca1e72ff46404bbd9db22ef474f50f192fe2652877c40b010e07427f0ce1f21223f8275cc1250e393fe668c8ff89ba707f46e94f059e0a2fd475c4cbf826a32fa876c02d1d9543ae394840b04a63862811c3c9204535461d187389b332c1c5848e051b31420e4c590831319425684a8d509d2f1c8471d87851d2d43a633f8d409baf1c841e58dd6a15342a42878718a1cf02b40578c7ca1870e7c1d8872b19021b0c86150e5a1222bc2871c3e7199143862468c82a1bf0f9c7b950dd8e560f8c78250db8e560f8c75c50d99cee1d8473c50d78ace346a86ac58b218943265fb82bb190136e638f8fb31b7130866128c2121921c7a869c0511af93bde3958ef70f623bd285dc71b21764346391871b00920f9c6d48ba91ad9433e1e68edca19b011c6c350cb8bb2124425f50c78e320f4486350c98bae3ecc77550c7806e39aa6ebcdd70e41431638e811503fa373a861cc8d190537a6390872904aa37a2860c6111df142fe0fb875d03e542f610e8ed8a17701446c850b99bde3a9a85bc71f0b16175c73750b58e3a089476c50afa15e1c7a859c45b1ac142c61168cc8a15f17b47bb50ad810a) (ReplayFast.packedGroup 6 0x49e458352d18d7e2c22906c4d10bee133461c8d2aa4b744a4556925aa23b1c5c88e920c993f1c0c64f5205a40a1c5a95ed2bd23694b3e5468a949a1736146954f299e52342a78ac49b1e2948ce2fe92329dd319f477452cd9b4e340a964d11f2591389e6848f391c4e4b2e6d28960a4c32a0c9304dc988e637227f4d2171fd244da755cea90e9a3aaa680cd012431371e6e39218a43b297490e52c995de45148fb52c7894e17bc94452c58bb23a0a961ccbb1d054b062f68fd0a57f08a47ee52bda552265295dc323052d4ae618d8eeea56f369c64991cb21454ad645b80f911694ace3948ec50eda3afa79fd15d1e7d4ac645a8f0f81f63c3a957c6f10e5d4ab66489026a55740f48f752a99c9625da94ed29d1c4538365838b091b1e0ecc1d88e0ca54f38547b55237931626341049236a54b08b473b529992ee26548c7929921054a8e1d88ec4a543388c713929f93162634841820b0412390294ed2711c4d4a6e51487210e4628f4726924ea53340146d350c38d8a430a94bc9150e321c6c494901325014a565229282a4c349848fb52939b4a2652948ccb31ca547f638c803723f94a3e49e8da6a51b32446404cbd844e32f2945c9ad1a19463657d918d070647a2944c5830bb23bb2943c94524314a16721893ca507296c90e52819e66369a93fc227192949f65408a949d8f0aac763527b8efe07c293cd257161149de76f876b1d3949d66d3896ca4e704b41d68eb4a4e3369c683509194a2294c84886350e75475e8eb8f6ca4df28cc522526d9a0e4752935ca9524d3296c90e8a80a4cf294415c8a52a0a3414490e52658bb23fd2916c93b127a428c647922ca4c7324c70a526195de497e54a9120a4bb26a4685525ba26e3d7c8728aff161a387c8294f0f81fa1ce25d1c719033a2e8c787525988121ce266dd09b19b544b68968720a033406490e525787620ecc6404f7b809602bc7bd525584563342929c5d70e393dae7b58ccf1eda49467268a26a49f3da47b6524d8c124302765c72106463b2a911d2230e51436686c8716a2731cbc3789138a49734646c352499316082c4c64c9f8be6327a923c71f0b2e44126e0cdc10aea320a922c0911901490e37c8e7ea483047476d521388c213ac789514d840207ec390914d242547a68f4872898b3335438d8c8308e2316291fc31b1bd13a067628ec11f023a0291ec60f1b4148ee6f68f12a2af16548ab52398e32158c2308df09de71b0c7795235924e48d438d5019947a1c8c3908a291c9a40628abc49d22ad48d67979234995732ac8294f798912126c7bc52378416320291acda7209e47aa828ca3d0e4628cc5229050a4671a7464f523183f607e281ac489206948be7f18da0a45b15b42b88c82a45704648b55221a44247bc39051ed931647b44c6522993162652784c1191db5310e6218c451e11489e6478c82a44b04c475a52238de23ae48db52219e26474c905d1ef2416130a90fc693210d446688c84c508d639aa908cb95242138fe7b58f6c9c3b1afc360873a9b032a0c54a501d955240726bdc8b522222e7c6404e559caa35ea5dbc3e520d946de7c08edca3d747ac8db8bb6a3eb47d48f591b71b0147de8fb8e1c9c4b47dc8fa8e24a0df47ac8db906e9edb47d47b64f3da3d646dc79e8e3e9e5346dc8f58f289e9f47d47a74d83a3ea360a70dd1b71c353dae8db91eb1ed534268db91eb1a113c9e8db91eb1e4d3cd68fa91eb236e3cf479a4f2fa36e3cba79cd1b723d63ce2677d1b723d633ba67bd1b719ed33f68db8cfc9b4f47ac6d34cdfa3d646dc66f4cf5a3d633d2679d1eb19e6257c4ba4f31a3ea47ac8db8f3d1e61326e8fb8c9a9af747dc6bd521da3ea29c290dd1eb12b948668f5895aa42f47d453952159f020ffc73d52139d3630ec5ff8dd2a42300fc764520f894e37b4264512da29a44b2906c0911cf1482e8178ecaa413046c76d4f67805e02ec7b35207805e468a740d0a91d01481611480ef1cb5480e0958eda981f3b746078ec0a4031c841918fca999f47ac8fa91b7147a333a829d1f71b26414a8ffd1eb236e3cbc6d38ccb19dd32962368ca49e5b3cb468551fd87a639aa8c9c71d023a464a8fdcc0117be3202879cbc3174e43ca8fcc71d024a464a8fbd1f70e562d143838b46a3ef2d142098b46a3eb1c9c53391f514ce190453451f58e4a0b2c53451f3930a38f2869d0d30e4547c665d8eec9f3b0ff43978f811f3a1f2473e51ef89861e7c26351ed842e084c64051eb92a2457c4a9508592ee260c8424f7594a23dd452951e99d8a1dc476051e781f239e28f2cdd31ca1478e3938323238947867218d1aa3bf17c482f4e97806a0ac474b4fe1955a3f828eed0e515fd476e8e98ecaa1db0c9c87651d9864e31ca7dac1571f69475e7b491d59c4e388a6ebc721190200cc6eb51d388d200e438c501d9956447c80e51d184aa3a6a639c033052d31ae6358c731ded473e4c582091319472e5c38dd3041625844c691caa39b1c744b18da5239725ac87851c78e3a04948e351c9868e0ffc7fd51c78e3a087483151c58e4e0cc40588eeea387108439651c18cde361473b50fb8c9618f487d8eeea37f047478e51bd8e460f9c74551bba36e1c5c44f907319ed46e66e981f899ff33fc8dbc875196621da8dac96d12fe463a8afd15f0e3d46ce8498a489fc344dc7f04ffb8e52)) (q (ReplayFast.packedGroup 6 0x2ab454c92ef250645fc2ed8c5aa013335c5d98d851e3631f41268c709c034dbc638c7210bb61a4c2338ee9188e3a4c6f88c5b0f5231c4700532ba6561c72623c7210d26119c7498df118b6311c8a950418e524a3c8af93570e5e162c38e91bf0b2e1c9c20f841d07ce1cac5f78137208234cc7f98be5266a32c465e836507320d8c87a8fdd1b9e0cac18c81ff26de43248048ecf04ba19fc6fa82fea0831cac1f38bef0e524a3c8af93570e5e162c38e91bf0b2e25dc5768ab70c7a1c9c4d08a271c922a3459b8cd70bb641049bc8cd726ae1cbc31e8727251e162c38e872b07ce2fbc820872922be46fc2cb897715da2adc4d08a271c922a3459b937526de4dda9bcce7f251a29dc9b78729049a0b741f3872b26e22fbc9ab872f0b161c748af8721083e18f478f832b061e4c9c8ca8ea7265a34446c2808f0ce22ecc6408c65191a358468f845f18b54dde53b928ca0831c8467e889f0d26119c82053759f02457c9ab872f0b161c748df859712ee2bb431e87271342107c5138e49151a2cdc1f38f1f06620cac187889f264e33f49468ea714ee0574126865718fa19c49b9cd851a214a3638e8da512c63cec69f896f1306266494590930e5635ac57d8cf51e82341458a93711226330c7fcd1cd24ba496e51891971496486c7a48a99242e3d5c92d528f8bb64c8263cca271e7634fc4b7898313324a2c8498a311496457458a87211c922a3435893711b42244c32686550cae30e47998fd514ee31fc22f8e251d26475463c928f1a0d406e80d8c80a16b459485a50418662014439083e71d26456c8699041212a0b0c6d0867f1a3e3fe4946537182a2468296fcd8325bd4dbe16a82d9049a4db67e78eeea6d7104496a9255034a065a5f7cbfb17de4d8a9b4c67b0d921b1c39d4c9d8dda32726cbc6fb1b2d47968f2871ca6cf473492e53658e3a1ce48c3821b1d394d8e39581371d6d4d869618e76980b1cac5f28be705523adc7778c051fb94d7e2ed84a71e194d765f28e8aa6b73204689935980920aa29abc4210e4d4d561168d36a33f05448cf532d82ba4cb29a9cdcd1d4d4d46656854f19914d3e10a821119014d36661934b99964a1a994d32902b636429a4c0ed1d9d4d1e58a8e1ea68b04bc86d5343834e41ea79fccbb1c51445e88b8f3e9777020c5dd514f850a453c7d85341a12a328a99fc123190143c64b590f124b9330e79592871986486299ecbef17ee3a3296bc717266e4b5a99dc7290246373c5ef8ebca6731c5c925933797de2fdc15451858e2e039c8c253358e5604bc1ce8cb0a65707f49954fef8a263fba999cbef17ee4602994d3291d154cbe09b81f7265e34da968d2d1160d4cc65f78dd2a65f01246e952d58e2e05740ad8c7d1cce4b52996c15b18f94cae0918dce9f37013c7cd532997ca31f40ae8d90a64f0f241e28369230e373a992c58b0bae4c82991ce7d0f9239ea990ceeb0f5e3a0a98fc9951a194b7e7a8921b25bd4b4e45b88b501f24b4a958ccfd258e2282969d11125a64ac28dacd07236a49746a88a4914be486c54c8aad226e43948fb8aff15de3d9488f8f211552326c54a8e551502387c9418b0d148a49e4519907923a93fa684990e514923fa298ec46309d61302865c4ab21954c6e5de8c80a63303e4640530f99fe4c3a98bd19724354c560c08cd09c6738cc396531394be485a988d1d51c96463a987cf2b250d431e38c821d218d4c368138c8f22fd4c2698490e0a52b1c8c51e8e4d25294c2e68f856f18714c263059038a09308748244d0fa11e3cda8d3c693234d326e64d8d0e992b081c64a52fda5fa1c7a958d2b1116d3ca63498ee8a5770f4495d52a99e5a4aa479452bb806e4aea983caa9194d372638d85f11b914c166a88a489fd3297c7f453039556329a956d2ad22fd3fb67db8fec9e1305547844ee9891a3ba293bd2770e3948ae0aa922aa60337647495229947a1c8c5198cf9148a289c7269282a5334a6491452ff8ad215ac39d50cb8d26117486552fd99fa228465cc5d919714bee67e8f32a5f3297c90d52f781263b3297ad1d525e729dc71252f1944e33e282cd05925054a4e0238eae9a07258c4b5871d1a064a4a7a7ca9b155933e6710921d147a3da28c7c9631e4e1c746d291d4a56f3e0481c51afa35e08348364bd581222f5294cc97725324adc8c751578952455a942d285127545d605b91749e8b3d1467c4ccd999a33e27a3cf451e8d34166668f469937326c6825217a42e3d3a977d217150d486e90b8a84996f32dc90d4d3f9a7e486a686c9af1a1948664a392189e7f3cfc38f4e81a3d23a026f1cde71bc54a26944871e9d2f3a5c39050eda1da1c827ebcc371fad4bb621087269c470cc439350eb971e2e2c87550d5a2be4352963d2c70e3d46368c68af8a3972e3c8e551f1996647c28e4d1c90e5144ae294912aa0670d0c81951fb978a47ea713ce271c453f8654c8fe0a5d70eac1d68d18a5d3447c7b88aa8a5cf44a471252558e2e427c92a8738a5cb1c5c84f907ca19b1c5c07490cca5c7024c63e4f1980fa3c62970c32b230d384e25e8fd71c254b7e54c925a9c3b387458452dd808e03e466852db9ed23db454152d9955a2a3454c4ee584be3b9296bcd1919a14b2654d8a95155a2aa489b92c8a5ab024c73b4de18102378279ccf391c45481e0a79206a5a70eb41d58c80a4f3) (ReplayFast.packedGroup 6 0x40f439d8c391dc218d46d18eb31ac2067c6429106a1a3434499e8c80a6d31c5c02890e726720cc439353378bb61a4c23387271d261c5c028822d1cce4dbc8558cd11cee4cdc0498e5d208e32046e98c911dbe328416f8e129d27119c34985db0c7a39846a9935f09a2133432a8d2aa0834a3c39583410e514a3e39093570e5e18f466b83e7251e176c34984671b86410437d8729233e3a4c39086930bb6398425384e909da13bc71485f709a213346959369188d3a4e39393570e5e18f4390871726de08b402883e70e52467c37d913f08ce176c874915f1d262f948ad4e93a5aa4d4c753836707ce014499b871d0e421a4c66b8e931d22316c86990a9058637646e98ee905be3b7a820c72726ae1cbc31e928f0e422cdc820871726de176c66b93270b16469c67d82d505b23bba993cab713424d5c397928f07ce2cdc82087170c7a4dbc394888b19fe289c7248a8d0e3a4c9c38e8ab713424d5c397928f07ce2cdc820871726de1ca44458cff144e39245468f8115da467c994915f0b2e46fc4bb936aa64f467c993915f0b2e46fc4bb8aed26d54c9e397871726de1cac09b8e7d1fe632c41b19328a1d31cbc7758dfb095634929b5d28d14ee0b5416c824d180b399c7775329883e107438b822d00a21cac09b83e717de1c8423385db19f63f448558d871cee024c9948dcd26a6465496a8c8101ea3012994cdf10a964ca29b7c3310e4d410657d872b111633fc79d8d3f19e61c8434985db144e39245468e6120e6129c7e990711c5226846da871d12c625dc26989291b4a25bc7a08983162a227c49891ff1a0a26649a68d031a0e4a2c92e91d5212628c467c919714964bbc7a48a99242e3d5c55687291ad62bb47ad8f5f1e42326c72a8e1f161a2bfc8728ab7226d4a3e51393570e5e18f4394928f20821bec89f92d6a0834a3c8208728a5af228467e8717045a01441f38727083a107c05883311342461486c93371b0e433496b812d01da03ac38e8dd302464dbc202836326d6427a9b7cf3b1a7e33cc4b1896f1e86341438e8da51b0a49e455b872715da1cbc37d863d1c922a3459b932b22be06d40f181e11bf64dbc4bb8b15233e29dc4c189131332330c94591cd2126497451891971496486c7a48a991b063d5c5569129226e43947b08f211936395470f8b0d15fe2be46ee91950d62408c874866ea27f1cbc2c5913ea6d7069475a535d8e5604dc38b822d00a20f9c20e841f01620cc46c392d726ba03b49b59334a0831cac09b8717045a01441f38727083a107c05883311b0e4b5c07580ed266a30149b5528f8e424d5c397863d0e4e107c20e8729144e39245468b3719ae0f9c55b928f26a61b2436387a102ba05440ad8b15122641048af858b0b3a167c2cb871d12ee4c9c37d91510df6244c55b89a10c7a1c9c7248a8d1f021ba4995910726de29dc93551519cfe1a8c692915d1f2a454438e87271e3e0c3c31e8cd70d264d7c2fb8c391b3634ac1269372a2a34dbc53b91510cfa19ec61c926b0bee1a7464881fd20be454c6f38ca51ca2189483351518b3a45746cd8da10c4a42548a85327a6ae1cbc390928f07ce4d4c0ad86c70d9218f4393872919ae4c9c9ab872f2082165c4bb858b0e424a3c57683e726a6056c36386c9156e18f439389a10e52289c7248a8d166e1b5c700872920824d5c397858b0dd20f9c2cb89770e424a3c57687a10d8e1b2455b87271342289c7248a8d166e0cc444f8cfd0bb61a4c9af84a7251a17dc53b903d0cba1322700d36f14ee4a3467e889f26be17ac2fb84df09ba3802993d32707ce4d5c39790410b2e25dc2c5915f0e424a3c9a98aed02b6057436386c9156e18f439389a10e52289c7248a8d166e3c7c198830f113e33f49468a77049a31f49af8d110bd617dc6c28c3918e219c2993d36f26be40e42f585f7187133a69968ea6a2a345447e04f7583461ce29b9cd851c2231f2935d33d15da268438e8da51eba34fc4b1896f13062664945909319e63d046828a3d14923d246c18f5122524b8c44f8cfd1986473492e8a3120ba291490d8a99155a44dc872935f23ee17ac2fb8aef2122447c9358aa8a5c7014411680b122b634645f292e301c9441e7c0932b0e3a36944898f5d1a7e258c4b7898313324a2c8498cf31e82341451e8a491e922bb47248a8d1e3e0cc4195830f201a227c67e8cc3239a4974518905d148a485c7a89129220e093432b8c7d26e634aa883ca772436389454c91d5155a341c89b90e523ee2bbc88f8aa9152a2a0494191071eea409c9869187010640547288ce91b4e379c77e8f33204224a2638c673212a34ca700cc390ce141062ed9320a51f2adc39093570e5e18f439389a10e522cdc66b83e7251e457c2c5859f0b2e1c744bb91bf20821bec70093570e5e4a3c820872922be162c38e91bf0e4e31c466b93570e5e18f43938f810df61ca48af858b0e3a0f9c20f8f1f065640349938ea702a2176c6234c71a6de4d5c397863d07ce1ca48cf8cd70df631c2700ce7f1a4a467c642845f1c02289c38e8da512c6244c7ae8d3f12de260c4cc928b212633d47a08d05147a29247a486fb15da1c8431e87271c922a3478f8331061a0c3c44f8cfd1986473492e8a3120ba291490b8f512252402437d863d201a2c547248a8d0d621a9c57c8b091ebe3c8464d8e551c3e2c3457f90e5226e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f455b90dd094e44ec36c86ed20e23e545768e4d166e0f9c806906d1e36454c89181ff1ba6344c024830d1af9407673f86a3162a467c72b8913083a107c80e8f1f1dde2ebc6fb825514ee39346d28f5d1a7e25bc4c1899919ea3d044d0928b1e8a28f47a68d831ea244a47cd825107ce04b40c3817d030a4b8c494893b1afa227c49882b119fa4a1c94091b49bef2fbc6fb501d883e10749ab872f0c7a4d7437d928f227e1c7483889770e5209441258f9b1bd601f45768e4d166e0f9c8069153203a07f41008dd3235e41b40248f1b061a35f280ecf5d1342095453b871d1b4a258c7288de71c5217c44948931250e473492e901d160e0d941b18dcea03b39245468f5d1a7e25bc4c1899919ea3d049458f451aa23d2c6c18f5122523d7c80e8f211766326c26e8e55113e387c67e8b0d1e662bfc6d390e51a0e44dc8ea8aad14664c5c54c4d318e2e01441168f7b21ce31f40498d8d01d234646e9932b1a62165c660536787ce1c748af8dcf1ba601249b3807d1db2088c393915f26561c740ff8d13040236a4195832f26c94d9e63e8f9b0e4d33a60db8ce8a24725dc57c89a104aa29dc38e8da512c639245468e5124ee373c6f3891306ca38a47ae8b07197617dc2f881f9125232b44989123250e4d9c80e5153a02a46448a951239b423bd47788c75187140767ae8d3f12de260c4cc8cf51e824a2c7a28d511e96360c7a891291ebe425451e915b1492227c52f8cfd24363ccc54c8da7155a341c89b91d521ca28cc57f9295161a2a048298a95203941b66c2808f1a52344c6408049268143769ab872f0c7a4d7437d928f227e1c747cd8729049637ac8df8c7d00fa321c7e7832304a20f9c09b841f21ba107c09b93570e5e18f49ae86fb251e44fc38e8f9b0e52092c6f591bf18fa3f3c191825107ce3e04253907122761b648368f1f1dde10745d7923122462fa2836d28f26ae4d74397863d0df644fc39482510e3a092c7cd8deb237e31f403e913b20e21e1c99d841f026e0c8c83690c11f9207fc6e98f171bae32341bf86270c5240442ed8ffb18b543069ab872f251e4d74838872904a218f437d913f0e3a335c8608d61267207fc78b8dd7212a3ec42ed9041176543769918e7f0b3a165c3518d250d62467c8ae8da1083a43742cb81370e3a0f9c99b8f1f1dde448c5d79230a66f16748ae8597026e1c7403e86fb20da2ecc0fe8d851bed437699c81fd03fe08046e991af1bae3234024845f1a3e35f42ed8c5b1e3e417c3138bb309b63f02891c411070e448a7e4c6fb1f924ce46c28d2ca673394499c81f6a0db41c409b871d00fa1bec1f38411070e3c5c728906d1bce34b47148d85197607e2836c71d00fa39446fb821b0446023c83690dd19013c5e1f381ff1ba6344c0248ca2a1bb01246514df79ca207e499ccde71976417a89dc5db26412fa67e48bef8402374c8d780491b514d76393928f26ba1cac5f783410e514d76394872b1f361c5c116805106624364049935d17d244ea5f7d3570e5e4c949ab872f251e1ca412a8a7704960f9c5f78f9b06464ce439581370c7a39245468b370e3a37ac8df8c7d1f9e37dc38e824b1f3637ac8df8c7d00fa0f9c5f7872b083e0c8c09b863d1f024cac6eb808f03fe39446e78de70436088c1b2932126c6436c36b909508223684836867f21ba3eb26fbcaed1bee436c20884131cfa165c20e8f1712ee1c744d0872b083e0c8c514813707ce2adc777928d175e33f4918889f20da014411680e501823eb26fbc71d06ca0e741b18dcf03fe375a86ec0bf1e153c760ff8dcea463089c9185339a51e0a1499c872b1e3a0d043944f1da6ae1cbc39393250e3a4a3c7cd82870e5604dc31e83e70e52092c6f591bf18fa3f3c03e85db2642165c78e93570e5e4a3c39393250e3a1ca41258f9b1bd646fc63e82871f9e01f42ed93210b3a107c20e863d19ae0f9c7c086d70db24cac86e8eef175e37dc84a90df266e189c77c914ea66f4cac2cb83e717de1c74145828505121cac09b8cd702a24cdc1b28dcf17c207fc6e990f526b63abc1bd81eea66f4d8c75e909521523a44314845f266d3c7678b8eef175e3c74209906521a242546d0867b0cee35d436486c7094e4d7c7ca85f70e7535d633b867b0cf219f42ed84671aea4d7c6f88c5b0bee4452868c72b26c60e741b18df69e3b07bc65d935ea6731c5c7bd87270e2e08b4028872b026e0f9c058833121b24ce4154809317ca4cb463e819706a22f745ec90db03c23c7264ec69119393c5e38e807d083e1074395813707ce3c7c195830d1e2e36149b4841321ba2ecc1b1909526c54da63958cb1197a3f728a7cd6122ba453a6fbcbef0e3a4d8c9ad836503fe43f46fb8f0aa66f3be46b050dd8e3a01f439581371e3e0c3478b8d85176642549b190dd06ca07646e74eaf82fe0624757504189b6417a947d3570e5e18f41f38721251e3c8c5f483c122721c7482086fb1cfe37ec3948f8122be0d2c1ad9337251e4d5c820872906963c8c39786fb1bf6457c31e8e7f1f0244e45f483e726564da49ab872f0c7a4a3c79190410df639fc7c087291bf6457c89c932b0e3a0d6c6e781ff06aa0d2c83a8977162a0ee41e08a270e422cdc1f38727083a107c4d084a726be36d47ca8cbb0bee43442338693156e18f4393915f0dd21bb439486fb0e3a3c7c19591871932) (ReplayFast.packedGroup 6 0x2fa60a88f89032d4c5e8228c7c993b177464e4ddba12a376a634ccbb199148a6941922924ce32a48f691d49cc708b47314e618e421a4c233935f1cc248ec26884cd18d2352a8d7c15d1bde4cb46f58ce9175e07ba9b3cf5d250e4d9c49851b59b6a24a29aeccfd113e01446da8c12a16b1c746f390b49a534cc426f84dd1a51357680a91911b7e1a6c80851318cba196c18d91311ab94cc684a915aa6034c046be523d9a3e48f4641523b894e176c62d923a9fd70984640523b8bb648ea9b3cdb512514b5e1168e6701c93fe65138f3b134236d49458929212624c458a934d1ff14b26397858b0de24c8a5ddcdd31776320298cc717223a4c62980c72118b64c026a9c36906ce373a6cbcc851ac14b8e80a8da69fd31bec6fd51bf836a46fa891cc7d1bd646fa947c72f1cd21a94351915d20e143762ed90dca6af4d5c59b872f151a392431e928f0f6a37bc2958b151252448c38b88a100a233f479d8d3f126233cc9a689711e86304c7f48f23227e41d46fd8e7f0e522bb44bb908522be17047c0835b045a47344d08d0d24ba3d146a88a3d14923d2482e92171ea24b8c38e8d971c46354a971c72114524b8c12a8a31156a29dc94a912924362a049644fe9a2461c5c028928f0a5637bc3da83e721721ca43c38721045a398c7f491230e2e0144947852b1bde08b469b872b07ce42e49ab87290f0e289c397863d182644fc96b4fe98d26119c6e1936f1f661c9c6c88c8b1fd1354e0ff8d909fd3399c8554c13845a2e5a89ec72f0b2e44f2891d28f0a5624a429787b526ae1cbc31e8e49151a2cdc891858b0b82165c6b0871d12c626844bb8c8b1b4a33d47a08c131c9a3fa4791872904a21e1c12a834106960d641aa835b14ee1cac57c8b0715da1bec6d18e7f0c9a19546a9858b0e3a457c1f393671b9e0abc7f58dd29aa7222c90991991aa633fc68f8a290a723cec80a8d05122634fc49892871e6625bc84291cd1b4e4a2c92e8d07212628c48ea8f4b232e38846c1921b25063d4454c8a81155a2a547ad8aa9267543266e98107230d3fa6609928f1bde437c3944c13a6ae1cbc891859712ee162c4b18cf50e3a36947a0928f0a5e35844d085c122be14ac4948b150f6a18f47248a8d166e1c845138d05156e304c791872906820d641aa835b0e562be46cb8b0715da1bec6d181fd03fe39fc51e8679204e195c32686551e9a29dc6c18f512252119c7af920f1e42405464d8cb71caa25bc7f48e1e98274d5c39787210e4e4a3c891858b0e3a17048af87b507ce42e4609841f0e520f141b483671b2e07f40ff918721920cac6d48e8d00924cc27f4c983161a266457f928b1fd1365e6e78edf19424662891d28f1bde4d5c39791231b2e437c3945123a6ae1cbc6cb93570e5e1c849478def0c7a335c1f390b926a61ca41af8f150d26119c7d98e8f18ce37ec37d8ff31bed365e7918d971bf537de395813721b54a3e94787291bee448c9ab872f0c7a37dc791913920ea25dc9ae872906821cac37d8e7f15da0d545838af9251e095453b8e4d17dd448e39392e38e2e08b4028834b04960cc473392d51cee024c72e8ec90506434a5f7c71d1b4a222c67f8f3b1a7e258c4b78983133233cc7a0872f1c922a3459b89a11b6a3a4c945892914523d1484989311e964d346c191cd1ea24974518919724362a645568f5b17dd37de94787291bee0f9c9ab935d0e522bb4947825514ee222c67f8f3b0bb63934397863d151a2cdc66b84a724264c842c5859f0b2e1c744b189771b4a26847148db5125224c49a691cd24ba4b8c947872926ba4d5c39785db2642162c2cb888b094e38a431e8b370dae44ec5148aed0e3a36d47248a8d04aa29dc6d2897719fe3cec69f896312de260c4cc8cf31e8226849458f451c9a424c7a58d831ea224a4498934d239a4974518919724362a645568f5b162a4a545408a951552329c87291f715de2adc88f52e3a07219f468f910b202a4b8c37d8e7f1a4a467c22d89131e263cf426884cd22462be2971c9291b4a25dc7268a8d166e0f9c57d8f3d20ca244a6fbc7270e2e08b4028824b06624b5486f4f1ba11e3e9a891c6b117653cf6724888b19fe3cec69f896f130626646798f4125163d146a88f4b1b063d448398f331b4e341c8ea8a33232e486c54c8aad1eb64cec5548a9515024a0c7108f3d1452227c34984d31cc12fbe99d8aa9152a4a54540533b994e439457f8f65161a414c58a8e1ea0032c1c584910b0d7e4004806513b894e176c34991991cc2195426884cd0ce140769968c7d009e34da86ed08f1dd534c60d38c8099d332ec9af535da51e4d5c397863d07ce4d7437d913f0e521c741288787049633a4791834b06b20d541ad8dfb22be4cac6e781ff1ba6344c7f5936699d34a3c9ab935d0e52092c3c382510e5e18f437d913f0e3a0f9c67491bf1a621c9c9ab872f0c7a4d7437d928f227e1c747cd8729049637ac8df8c7d00fa3f3c191878704a2258c5768e49151a2cdc1f38ab721ba2be4253907112ee4074947935726ba1cbc31e86fb227e1ca4128871d04963e6c6f591bf1f9e31f403e8ab721ba129c89d90711f2a0c8c5768e4d166e0f9c7c086ed0dd21b6499d8f1f0d361a74777841d083e2ebc6df8bef22454cee9ab935d251e1ca43c3872f0c7a1bec89f871d04963e6c6f58f81267609448df8fcf18fa)) (q (ReplayFast.packedGroup 6 0x4cec7328aa9199e36026bbc9a10e5e165c4bb888b19fe244c66191cd24ba36d449485db1e1a33a48af863d151a1cac09b871d1b4a35ac57d8963166e466423386931aee1344266913b1fe634cc71690951c2e32a4339865914ee2bb479e513b8bb61cbc786869308ce35dc26684cf09a22adc8cc871d1b4a258c4458cff1e7634fc4b7859712ee260c4cc8cf51e8626849458f450c7a39245468b37227619ac3388c6d1cfe319432c923b1f8229dc3138aed1ff139862ed8dcd07961c84730846718b6347a918c5db21a21cbc394872b068218f438e91bf07ce3e9c7bc8fa1246206dc5cb8db519164072918cfc31a6e01249188c1f0bb64664650872f0c7a3de48448e511d0a39f432a913b1b4231947e64c1f9ee61c82918c72b03fe374c6ee826126c53f0e2f88fc2a1931ca4395834107ce4324753871d0e5604dc20f872921d24344397907106821074918915f183e3fcc9b48319237e0f9c69982631f9e31a48d78eee9e7f379c79f50c98e521cac1a0871d237e0f9c868872f183e34cc1318fcf026e107c8749071083a48c48af8ff326d20c647ec90db1e0a31a44bb89a11c922a3459b83cb2192289c5768ab71dde0eec169935d26ed307e394872b06820f9c60f8ea7183e4344397923122be31a4394871d083a36944b18cf521d241c44bb8f4113421cac1a0863d083e46fc6b58afb166e4d5c1f38dcd07960f341e28a27122634147ae8ab71a7e25bc4c189992516424c5769359078a457c39583410e3a0f9c8188beb26c60e6c1ae8361201e3a329accfcf26b242546d08e6526ce473492e8b15220e29dc6e286570ca6391c73f8c85009e3b246b0846918cd4d66395871d26c60e6c1ae83611b9e374c8609358a1931c741cc835d06c2406c6e78319218243247674c1fa1a21cbc918915f18d21ca438e841d21d241c44bb89a10e560d0431e8e49026e107c8df8b3726ae0f9c0ae83bb15da47a41cc901b183e0c6487a8c970e560f9c8188beb22fa3a3444f82ad19fa289c9464c979f9e31f4777807d175e325c1cd83972182301c15d8f0b1bb9325e767867f192e01240c491fb03f1325e6d09095055148c687490d10e5e1c7483887290e560d0409b91bf07ce3ef465d85f124623fcc6998f0504c640740db8fa7265d48c687487290e560d041f3923121a21cbc394872b068218f473e8aed0dd21bb438e8cc11b4a43a4838897712c60f9c8cf89131eba34fc4b78983133233d47a089a125163d1458a8fbd0be224a42fb85eb197610747248a8d026e107c8df8d6b15f62cdc1e583c50e42289c84890931e960eec69b804900a2013c44f8cfd19863ccc8e6925d1462465c90b8f51251a40746f5807d1c5a10449b28c971b7e369c68391d519f24bbc54c8aad1eb63d7c7908c9b1caa387c5868aff21ca2adc89b52319f4e3a9a946c72b151a0f9c8198a77156e4a32634c7290e3a107487490d10e5e41c43958341026e107c1f38f1f065631a48af93690826104480d9363212a0a641308bb31b0a48c439c90231d6606ac6e98d1702fe3a9a634c32b0e521c7420e872b0682107c9ab83e718d20124027829d26c63f746ee821b200e37ac186903098d31cac09b90e907ce3ef42f88c68a0371c741cb839b073a3f748c38f990436401c80d50e98e3a4344397872926ae0f9c65990e91e460d241a087930e56129c38b8051066208b48558e7725aa18f437d80931cfe39747c09047229e32046ecc12317ae3b0a85ec71d024a42f2861c1231d453c7638e8b0716120d5c78e90c2a1d332cc38e90d10e5e0f9c253871700a20cc41168c470df643a465984a70e2e01441f3871d188e4cc4868872f0c7a0cc41168e771b0a1bec3378d870e5237341e583cd0e4237641f390d1094e1c5c3978cb300a218f438e8c470df60cc41168e771b0a4cc43378dcd0e520f2c8ad8a2712c633d44508cfd1e7634fc4b78f43079a244c661896b130a38f47a383c9078a2adc5768e4921562a346c391bf166e4d5c86689a124f24a2c849911515f22c5462985970b3e25dc8e6925d24b629dc32b8e47267a39fa629cc531bf537662ed84a90956314c23386931fd239fc2e086550cae316c70950e9a172176c25484ab21d2358464592d51cad4cf66428d24a22b107c130909f080a4452623c717066201441168e77012642ac6c38729237e0f9c3958137188e098c96a901d032e14ac2b3933d1cad311e395936305522e9c6ee533d9b9a0f2c1e687210bb6119c6f84e8f81ea03dc7ee4c538e421a4c2338c530c12319a629c4a90bb63ecc8478c531d21319e6338e8e98e70e746898c731bb93fa63978d251fd1441e5468e4924b53b8638b8cd1229e346264cc11d1b9d2f461d283ab213d2f665eb8ebf17b22f440cb4c6f98de3b7288ac0eb01da34646bac1231dba3afc1d69022a01f43046e7514fa29e434a5ebcbdd17ae065a752cd251d49334e669900f1a4d43462108726a5871c5c02892c319a137066c28f1f1b813abe6d4914f97e23a2a77cc26107294d4665d9350a68704b49a14b97a2be36e26e0d00d0ce231b433d86771b8230e299bc3e7266e2e0c0278b96a66f1cbc8af8deb1cfa098c69950419b063d42634cfa718d23ef27d8d0a91dbd4ce61e382af1c613c5e0968c809f93104484f4b978e5e457c6f58e7d1f7a057465d85f1172d43066e982bb230d) (ReplayFast.packedGroup 6 0x3d2458a92670e3a2c1c584835d06c20ec43628dcf1ba632340248d1f22aa4042933ce65239a4974518905d220e499c522921714ee17c46948f51081624a444f9129265633f47af8f331e42326c72a8e1f161a2bfc8729137155a2a6497792292506341c971930c9ccb18f4661936719fa399444f93311b41499e51e8a491e922bb4397863d1c922a3438e8b37146241748838a45242e29dc7a8840b22524cac7af8f211936395470f8b0d15fe439489b8aad15324bbc941926719522eec6f38f0d0a5e3ecc6928da30cae39fa8aacda11e3e45527b6c7290796289c8688e61251e26844bb83cd12261cbc6e68c9d21d20f9c7de872f162a2bb42f889290bee17ac38e8da512c63d7469f896f13062664945909319ea3d046828a8d1a52392431e889f264633f43748cc31e66357484891cd1b4e3d2c92e8d07146247548cb8cf9242e4bbc7a88a99155a3d6c7248b37156e28f489b8f6921ca3db49304f15a1a2398439786fb1e29496e55b925a9e2b43a48688e6122be3ef439483cb144e26841e689130e5e373464e935707ce1cbc8af8aed0be224a42fb85eb0e3a4a3c6d2897712c63d7469f896f13062664945909319ea3d046828a8d1a52392431e889f264633f43748cc31e66357484891cd1b4e3d2c92e8d07146247548cb8a4b19f2485c9778f5115322ab47ad8f1522be1cbc31e93231c922a3458a8b371fd2321455b8deb1c4a29dc1628657245d31ce38e8729083a4d5c1f3841f18e64344730872f0df6434473093570e521c749479337026e107c20e83e720361ca41e58a270e3a4344730928f134236944bb8963079a244c7ae8d3f12de260c4cc928b212633d47a08d050e5e37442cf8a8d1c9218f45768ab7147a29247a483bb1aee4b9c297852b1f66349469b8da31cfe01447328657113e4d9c53b8cfd239a360c92e8f5122524bd2973c3e70e5243448748e610e5e37442cf8dcd07960f34489863d1aee0eec64e81371f2a176c6da84670d264d7c7158df118b615fc2c0923d241a4b9a80dd1e906fe0e5c1cd837d0732406c1958e8b1d1a3a9c0c490c103ed31ce39083cb06463e6c85c8e31055a47a41cc8c731fba406c04180ff22be37ac99090310622378a973c48d099135de51389a10e3a4a3c6d2897712c63d7469f896f13062664945909319ea3d046828a3d14923d2455b8aed1c922a34116889f19fa330c8e6925d20ba485c7a8912919d24bd6397863d1c922a3459b852f0a563ecc6928b151252368c73f8f331cca195c6d38d0725e931e69958bba9ba31c748688e61251e4cdc20f89a10e5225dc20e90e90e5e4d5c1f38fbd233e244c6e8871d1b4a258c7ae8d3f12de260c4cc928b0e520f2c513909321a21cbc6e68c9d19ea3d047a28e611bf62bb42f889290d621a8c35285f70bd62cdc1f38a8d1a52392431e889f2646368467e86e90cae1944661909114ee47347a5925d1b062adc7a8912918f1374666090b923d246546e8837f07360e645dd901b00920aec6bb533793421c748688e61251e36944b18cf512ee3d0439491bf21d22cdc397935707ce457c0db8fbd197617ac2f885f7125240748188beb20662a34694864b1a6629dc7249337113e2bb437686e919fa2c548cf8d5d2122244c65b8cc31e6625bc84291cd1b4e4a2c92e8d071e8a35448ea8ab71e9628cc6c18a4b1ea24b9a730c72907ce1cac1a08e6126763984868872f21d24324918859722be176c394872b068204dc38e83e7233232849b18ff31e0a436c7ec8cbd265e0e6420f871d07920d741b090231dbe0cac6e990c10092351a997d0b919d236d499753639cc21ca4395834107ce3a9c394872b0682434439790e9219248c455b85db233232841f3871d1b4a258c4458cff1e7634fc4b7859712ee260c4cc915f19ea3d0c31e8e49151a107c6b58afb166e0f2c1e283c9144e2bb47a39363212a368432c8a771ff14d8e395871d26c60e6c1ae83611dbe374c8c390c122754cee7b98720a27701246bbc32b05513986868872f21d24324918859722be176c90987290e560d0409b841f0e3a4d5c1f381511bde33a47308d7722763fcc6998d8121b544ee1f3872921a243a43958341219248c40a88def1aee1cbc2ed92131cc233a42cb915f026e107c38e9357227636048f4513ba2761ca439583411c922a3438e8da512c643244458cff1e7634fc4b790d10e5e43a4918859712ee260c4cc89a1251605444898cc3239a49746a883e71bde35dc5148a31232e33d47a18f450e4239347a592171ea2176c9098e611b6a24a47868ce922be41cc20f93571e3e0cc444f91ff1a0e475471092832676425414c8bb31d3638ec266902f08d2130289dc7290e560d047248a8d0e3a36944b190c9111633fc79d8d3f12de434439790e92462165c4bb89831332268494581511226330c8e6925d1aa20f9c6f78d77145228c48cb8cf51e863d143908e4d1e96485c7a885db242639846da89291e1a33a48af9073083e4d5c9b1839707360e748a6935b1a2e023c048932d113e322c8ff8d611a0e116c8ea8f131c421344941933a9b030e5c8a6837b03ed4cee7248a8d0e3a36944b18cff1e7634fc4b78977130626644d0928b1226330c8e6925d1aa228a4518919725de2a64556872f1b6a24a4839863d0e560d046b58afb166e4d8c1cb914d1a2e361457686711eb6))) (q (q (ReplayFast.packedGroup 6 0x437c1a4834b1cce42ac6c8528f9cc21c5c874822d0e3a1ca49ab928f0bb6453494785db111643443978e610e2e0cc4874822d00a21c74394935707ce46642338693091a3c4c62386fb26623114886897723821c5c8a790d3147a1c746d28963114233f479d8d3f12de260c4cc8aed26621cbc37d863d1c922a3467a8f43045a2cdc8f489a118124a2c7a28b15233e107420f89131986473492e8d5114923d2482e92171ea24bcc38b80fb01fa4c641d68738a5e722d473c906f1b0a341c55b866f23aa44a432c92f2a29b1c848a690d10bb61cac1f3871726621cbc37d8729079618f4198822d00a24d5c869914f056235cc7918349069647046fd8e67244242cc6688e77190213f46c28c911afd35ce2ed8717045a47a48df8eeb1e1a42cc92b8c81025a2f7483d85510a9e35ca859c5db0e2e42ac88e8e671e26322c859514d8e420f2c19883e7068247a48868eeb072e0e6c1ce915f083e04dc8a68d811a2e02449ad51c18e5e18f438b8f2306920d2c73f8e670caa4702622cdcd07960f3462d8df1188a320c3059300988f1c5c19887290e560d0462391bf1cce098c8be528f9cc243443978717045a0cc402890d90e3a4a3c37d863d07ce02c466880ed0e524d5c7708c0f07ce398438b822d0662014438e8729078a1e4c0588cd101da03ac20e93571dc2107c92a84051ae9303e091809303fa303c79183491cba37ec73f92d522ea457c7c08e9e981f048c38b80b1083a47a460783a7083e4952947c7290e2e02c43958341188d3986868872f0e3a39849478f231cd236944b18f6d111633fc79d8d3f12de25dc4c1899919ea3d0c6d18a291e8e4d5c39490e90bb6484c3c98dab0e420d0457c8b37151a392431e86fb15da39fc8988a7717de14ac58a8929134224c4945934d2126473492e925a97df4d5c7b68729251e1e4c6d187211e464344397863d1cc21bec73f913114ee2bb472690e90bb6484c6d58e6912ee0d0457c8bee9b473984868928f1e463db487485db23321224397863d0df639fc32a8da31f663a4a6d5c7211c1a442c6d58c3aa51f1c748688e61251e36944bb8f6d111633fc79d90e90bb6484c8398963166e1cbc394935707ce2a3431e86fb15da3de48af859f1a52434439790e91cc23db47bc859f15da1bec31e8e49151a1c749478da512c6222c67f8f3b1a7e25bc4bb8983133233d47a185db24261ca41f3919908ce12347898ab7147a48f4276919f12262684661928b239a3d1492e8d5114923d2482e92171ea244a497a8c5b1c521b1c364920c9a531c8472683cb217247a47ca8ce91c5226846da8d291252227c49891ff269a340c92e8e6515f2467c48991530bee1bec31e8a8d0dda1ba489890011aba48028a9ce7f1a4a116c78984e909a213346c791531a563cf46e28a770cb212fa900ca771e79399639083cb083e04dc1cb837d229a07da7bcc72f0df618f46fd8f790d4636e27b6ce6121a21cbc37d90d10e5e3db47918dfb0b3e457c38e8e611cd226846d2896319ea25dc7a0872906822be48748b3707ce2a34724863d1cfe2bb455b8f810dda1ba451e8b151cca1c747c99201217939964898f5d1cca34fc4b89085239a4a2c92e92df0c7a457c32b8da31b2e0d2c1a48fcf1cba391c7088f1f1a154b7e53b92df0c7a3c74806867d1f2a368c7d9500d9e3a30b4806869d20014b7e7a28d5114923d2482e92dea40301f472e4f6d9cc2434439786fb0e3a4344730928f1b4a258c67a89771e8226847b68a291a0a1c8472693572402244c7ae8d3f12de260c4cc928b21263d2c1918729079638c41568c3b07ce4ce47cd8c7315f246fc20e8b370e5e2a347328e49239a2bb492e8a31232e485c7a88f1522be2c5420f90070e420c8c38e840b010e37a468a82ed05f24d92803ca77200e486c54c8aad1eb63d7c7908c9b1caa387c5868aff21ca329c5548a95252a2a0278acf6d0e420f9c39483cb2172176c99050078e3a49e46cc821b200d3db68688e610e5e1bec1f38f6d217231cc57c871d21a2398494789a11b4a258c67a89771e821ca48df90e9166e1cbc9ab8a8d1c9218f457691e91e2a457c51e8ab7162a467c753891302ba3d747328d3f12e242148e6928b24ba3d146a88a491e92417490b8f512252441c51383231c4a29dc20580871a2a4cac1768c010cfe36847f18fcf265a391c7088f1f20d9389682e8ab715da39245468f951342258c90d8e25153247545568d07226e439457f8f651e42326c72a8e1f161a2c2436186c10d7e1b149af85bd0be217dc69489291c0e227c67e8f3308ce483c6d3848d2322363a883c71d21a2398494789a107ce1ca48748f6d1e2a467c4898f5d1a7e1cbc7328971210a4a2c4bb91cd24ba35446d2896319ea3d047a28ea702ba2c5455b863d22be4d5c85c8f9518e62be48df8b3726be16f42f885f71a5224a444f8cfd1e66441c53b831f0816021c68a8edd05da42a433f8da31b4235847f1845f1f9e4cb47488efd1c8e38443648dc0a20f2bb47248a8d147a29247a4905d242e3d4489491071c4a47546838da71c2e46447064f1587ce3db485c85db26413db68688e610e5e1bec868872f1eda167c78a87290796289c38e8e61251e26846d2897712c60f344898f5d1a7e25bc4c189992516424c67a8f411a0a31cc57c90e9166e0f9c5468e490c7a2bb455b8a3d1492) (ReplayFast.packedGroup 6 0x1ca278bcf170e354aa69548da69fdb308c7f64bbb97761c7298cc4f126314c2639286932611407680e871a973f2e7c38b4cef99de337a752cc231d49468e99691a2a5e733bc97952c1a5821c7a5dacbb50e5948a69148722a1bb437438f4c1398261c6a687cd0f0e3d454e64187269cc339843965355a6aa1c6a604cc090e2d2f4e5e9872c988b311438d4eb98bb63ae29b8c3e326e1467e8cf872ca64b4c9438f4ebf9d7e1ca29a1d3430e353f0e2538fc2a6bf4d7c38f4cb999721c7a774cee90e49469e8d38724993f1b3c64f524d8c76493273dc72f1d0e1f1c73d5301a6021c7a732c6e70e5d34762998d1c9f233e4438c5065a0ca1cb299accbb266932763648c9ca37f0d2c8df5321a6421c7a78cc1b71e31455e31f91569fbf3f7c5504cc39986371a7c7c72106363e3a8a0d1410e5d36b66128c2b0e5e1bec6d651ff97162e1c851520d97222e3485152f59bd646e288cc4c31bce44626f9c5ad1f7940ae75e902b1d512f567468b9d1d1533b6394812519d9460e8c190e917aa37ca676c3d319d93e2e7c587189a53408468d5361a6c21cba940cc911b6d48d691a92809a8b1c8c6a287551d194c8e991872ea3bf477c38f4c3b8e52102c61d4f798e3e162c6874c3b8e5209346a54e93a4ae3bda5cfc331173d32ae5858b371955496e3958ebb0eea3ada5f7c2f922b144c638e8081036e3b626d5c31d062a4562959c253256545b692b916d1901484e38e8125081645948fc4c0f8e3a07fc6074fdf9546444c7ef4da382a21c62815cba120553db639282551f0d3a066ee8e80a2b71c8c1f3915aa2eb1c5c198805121553f7639483411fba35326bac725063e01fc77d5255810a3b7a607c0851d4542b6392840705f242b271ac19d1c693016393833118093c5e6d88e2b00923c5a980ce290f72394a5e4c7771d61446e6598eee978b1c740428bbf1da62f945e2911b1cce2f247514c83863e47128fbd15f0b1637929a6d34d1b8d474639083cb23a143fe59b914521fe47da9adcf13098e1304650902f1df5345e38f84a71e6d360629b871ea503249c38d87191226397c9404ddb8ce2376c3374d7f8d021a1439d50b388421c9a910c72307c2098c74552c38e564b0c6404d1d8b3a34726b9c71f0b163dda979ccdf24b94d163958c811bba4d1288fcaab223d41761278296a39b46046d48047009a320412f8c7c981308b48c250d3989e408285fc1ff217d453e6f385db01023ed45d051c1856a461a886cba91a892fa60968be89f2305447c84c4583323112832c3e720c931160968e2a9dc314dc7534ce58e520f3467287289f7f05447df871a97a70f9c8cf4c47a04e081489253578e3605441f39356a29b17a42f98c38a51f1c7410c8e9e976b0f9c5da4e6187c641927f6c5191fd9334e10e8dd31776047c6e74d4b8e5204946ef4e638e360f9c0288e62a69b3cec38d892912624d327ffc96b210a26147ff4d8d8ace069c38d4bb5a1a2467c38c4f91879a3e425cfc71718fa399c02690aaa57b3774912cc811ba6489266fccff1e7624c4943896d19be4af46d352c19f6e4b02829ce1f20a5472e2108dfaa5533c9c9544f3992ee3ce270ece1d160d4a9638b809325493aae7558718a62b060c98a4e2d8182030c7354f0580fa42f28d1d1a318f9370e3498dc29f8b1ca41a08ddd1ff534ee1f18d3aa24739748914c7998f21c7270bc2bf1d65428e49d893d21461c6472f871b1c2e34c299acd8509ba39da699cc7d1bd604d40fb4eb98e32379c2ec8eb91cd54286390831b21414d862cb8e84a4ef457c2c592769c6b06b46f85049a0921c62825c719043a412a9abc19d009236c2681c2c722f5369e67f8f3b12624a1c7998da71a06258c38e8f271b4a3cb2874cb8717122e2c6f94e759e3e0cc473a50d1a1a21cbc87493571e4618f489c5357a1a21cbc87493570c7a4b229abd0d10e5e43a42c5872907ce4d5c71a936126ae1cac868872f21d21ca41f38fd31a6643a49ab90d10e5e4cd42eb8dbca66b1ca439590d121d21cbc9ab863d227e104c99a858b1f8a24a471a8d6b15f6175c59b83e712ee3e8409b91891a6e2a34782826300920144027829b147a39247168c81113e29446f58cfd1342258479d8b1521be33d469f8931156e289c576896f269a3d0c842896b1a0a4a2c4bf8f4d2126292452f92171ea244a47af8f211936395470f8b0d15fe439489b8aad15324bbc9418a45146249744ca91cb131534ce38b8051045a388c31e913f08264cd469980b10e4d4d867b987209a671c5c39590ab19a203a468c92c39bba098475d4ff39f664c929abc72b21a21cbc874858b0bae1ca49ab83e719663fcc25384910e2e1c9c02883312586129c38b8727066232cc86890e90e520f9c69952c3a1b61c841e590b925864d845cf8bb51bba3a0286dc69308ce12f2699c71700a21cac397863d227e104c09b822d1b0e4cd478293189fe732cc39590e90bae4344397872907ce04dc31e913f1fe634cc99a8f0521b6425413184a70e2e01441168d19230a361c6c68ddd17d23c7c6c28093191a352c9968d1f26a6304c2958cd2a1d343a43934ebf82460e7475f50e9a1d23984947871700a208b46f7852b06621ca48a68717045a14ac6f787b50662311c38b80511bde14ac11683e717a60cc40588ee0988f119c789871700a244746c8514d8e42)) (q (ReplayFast.packedGroup 6 0x2e4e6808b9318423562883c929196e4d3480789a1220e36fa680c929196e340480789a1199a4a2c9469297256143de32490f6a08f1cb4393871f208e14ac2c58cb90e2e02c48fe896125fa3cec69f89a11eee42bc85b92cb095612a4666928b251a330c6e889131ef6153c7308d3521ba322c85991eb0e4a37848918728a3fb1c7c2c590470a564bf479d8d3f19e626848e78a2912de3d0c666928b1ffe1c7c2c5852b25fa330c4898f3b1ba205442eb84671eee42bc85b854b0a9e25dc25584a9130639844cc8d35131a43748598e7b1b5a16843958d3b0a91411e38f858b134224547ae8d3f19e6411c38f858b23fa371c67e8d17114147f648a8f5d1a7e26848078ccd251647f4946504792c225bc7a18ccd25163ffc6e38cfd1a2e22828fec71f0bda1c7c38c821d0b163f446c091fd0e51406e7a1901a9cc33c8c6928e609b7f4a2c666501ba0363332946c9712109325e63387289e8325dc6d28f40a1eb33f479d4c678e4a34547b652b192e225b48f951cf934234148e78cf3201e4b2c7a1896f12c64ac46e3871f0b0642bc9a651cf9a7e32dc7ae8f3b1252245467e8db511413cb64bb8da51e59492692491ff2322473a792c49f0e0a3c92752c583184e14b42858ea49c63094471852cb92ee33cc7a18f41259625ba807ccf312e23d0a83acd5920e94d6668c80d0a6ef1cac1a08ca8a6bb3ecc8cf87189ccb3e041ff8e649b4743446d14f8b9bce3e2a988cb9d19013c9e79393109bc30b246f04e959d2a1c62952c71706624a928d7ccaf1d854da63c993691cb93b561298bf91da931a65fd8ebc9e73323c93c5311a6223ce29b4c72104aa43b2952c71700a24a92782cf050e392f7e5ef8dcea057422481552099f6a48227e6ccbb1ae542265fd8edc983f42cc9644fc199763ef291dcc6f19012f2638d83ed026e42c411680511791319620f872698db37c48548dcd1db938ee1e681511cad2ece38b84730be239c289dc71f094e41c2627c467189d34de6f7852b1a6d3fe6809871aa293452438e4e2587c63892811c5371cad4cbe39182b71d192e765ce8ba71b0d3da6325872ea43b487451e8f689edb1c941938f6ca1631c6c02883ed21612e565ca8c7c997b1c9431e903a9fb31c7c6da90d10e3540d62cd9034a4a71c64854812324a63bf26d9c725010236ca9b1c2f505de456261fc0511ad9379638e821d1bc94766692872ea07f40fc2624d398e5209541e5834118de34e468991d89883310461f8d1aa4631cbc31e913ea1932f24664533b947a1c8c7a48f4d24a2424a6f1c251190140c615b91c0a4472f4c3944ee381d200c40684dff8e4a37fc7718cd724454b9e5f391c4a2fb1c8c198917c9aef0b143924bf18e46456c198805117e235f26e8c71b124e397c5fb501b9ffe4a2a99bccdf07f23a12869d0d31be1438e0a890e2a45f0f541ef8738a46b48d46834e2b9c561c6a930cbd519014a069408fde9aff35fc5504ca98e5609841cd925a9e933d2451e8a48a5c7076c0f18e769e6733fc799501180a20cc486c51558e5a0f4475350b18e3604dc8585299a53249725fbc931250d320e6418726a6571c74205932aa1e743cc68c8bf71dad499e295853723421c62841c15723414b9611492e49c830f843914f2d93062662748c0f105e23c2a936d23524d93b3e7878ecea44f46449134ded9bda3a42743c5971d0d3bd67918cad070a3bd2684cee7263938ae09681991c553d2e7a5872e9d231764748517d8e46098c8be4cf999f22a02772c2471dc94aa69548d0912c236947964e719ce21c5a6bfcd7f154547f638c812523f9473e8e78e41210537067c083ff26453a4624591eea3cf1c5c02291e6a4c7444480a92632145483e3248fd49c0f3e041fe8e7a9f3b3e743954f858e420c9c01b8f84a4171c9420182f91dad3cf679e920a9ecb34947a5506d84923b92618cc35186230dc382923ca407045c9014fe3823a4232721c93d1276262c4c692490b76390a951c72904a64a8a730ce610e554a5e95892969fe73fcc38f4e258682395a883c929196e4d344b891f3210a25b48389296a6ab1c6c0ae804b26a9329e5c78b910e46344c13083e1230140b60ab902c995f42a40928d4ea1c330d46168c331f020ffc20590e1195e1cba803cfd30bc612443d590da9e2b1c6c2b1846f1e01355e38d84710ac6346a85dd0bb0e4538ae38d8e2b0eaa355a913d015244e428a975d2eb213d32366db8c8d1fbd4ace03d808d1d99372e6e592b2a32f2ef47e24c73865a0c54777520998fa39749044ddf8e5209346ef53399f020fdc7435319916e4c6445a4ceb84a633ac76b506ba0d6320293dd27b03dd40368af900c9e971bec8a087bb1d0940361fd8e849e3b457c2c58ffc9a1735547198ea6a5671ca46408ddd256538468bb8e1c9b3b17b46ce4fa18b1617647d04d97a1a21c625fccbf918023b0a96fc22d00a2065a6e2c729079a372a79ec4c723de474e8e987209ffb1c7410e8ffca40340dc63e51eb8e5e41fc89c523599fe48d292ac40b24a941be83791eb0e31357639491950f0e3afa800ce6f1dd63bb438d8cbb00a233246f781530e31337e20987070e5533061ff8cc10e5d3f1e63f84731f8d476e8ed8720996f32dc49d8d3f1eba2454489877b1279369e392867f06013366390846b19b12f165e28724a39b4734391516da2da) (ReplayFast.packedGroup 6 0x367438f5383a7061cb2931ccfd24c5392e725871ca06340c48e04c2998521c7a6b2cd650e5530ae6138c2aa7831084397504da09a1caa7f1c3451fc54e469c887229e5733fc79553bf9b9a3532943c5671be1386e70d9286a77b360c7a94e0187a6380278bcf991e2d4eee2fb8eeca7731cbc37f9230a0bb0aac82e5177811e46e2708ce1109ea45da876c72104aa43b29dbd20d24e1414e8598b37162a414a7a0ccf31e863d044b08cb6a76b3edc71b4d318c7a307a63fcc7f1f66117c71a8d311be14e6665d8df2a7070f2c712534b9e7624c49a58f2f27064e6294fcff11e5e4ad49d9929e9bdb129c6198deca5974b2c97753b3916e13f445a4ecb806e0f4c1258ecaa52b28cc94a53b1985e493a8bfcb91171e409a617cc2d185e45fa61bcc35186e45fa9d7cb871712409a9d6c72d07c60d0471d534ba69633fa9d5ca2725e2388497753a98c12423a8f5c719122640548f54e898e5e1bec74453a788424e6c77653a5a59a31c29d1d1d519f14e8690e8a80a51b24c4946539fa3a6468a6f6cc351bd94e766d68fb2a737162c397500992ee40229c1cf2b199649d264bc7210562325a9c0d0f5201e4e04809871912263cac9c14be997d232029c0d27527014e664bf9248a72f1c5c73392a518f93a963978d251d4a3d2a9caca7925f14e4e94192ee9a1b32048368e669be737cc3914eeb99663baa9c0c97712fe2e4c9c08d0ca7234c1482d52499fe249246384e4b92ee392a9c7ca311a11498e93a92631e55402693a9008a71b49d4966538b9922409a684cd011985392e4b08fdb1c95442e5838b0925a2442c3608d08a71335647b253878e5e41fc96453859a4a39a29c1c97712fe4c7c6868b9324924e064b092709c97392c9248ff0a6ff1cb41a38bd29dab3b54392537d8e3231f47da904aa6f71c6c6d190b0a6eb031c0658e50a6f31ca46ee91e89c1f308c6128e0ea563249c38d901b1e5e4ac2722c71b0ac63912988d0ab26214a764bb8da5253945de8bb910b09f638726fad2fb243717c4450505ba5f2416c90d50f19b4a43c2804c97f18e3392c688cda51fe12f0638b80911781380612a8296a0cf4a5497853778e560f849bb4f57946628f48288a4515024bbc54d8f571eb639245564ca5a32a46aa9b9cd57247949ae2eb90b4a2a328c4883536b997617b45e0cbc11b154ca627b848b09793e1e7c38724a64f1c7c2c58cb8a67b28cc7104d658dfa3592629d0d11f261c6288ad06f24e244449425245a48a46e26c0c15f1b021c6a5d0c719079a2e827cfc71902a20f447cf517fa2fe1c847268722a04f409c3914ed3a596485a7e1c4a71f4e1c6c2f88fc31f7e1c628acc72522b236ac1788ed29c7b1c846408d13192d374667f8dd11229325e1918c969b8f397c8f5d2fb24e146b68d6871c9a6b1c745508fdf05a246b60fe91ac9cc33994782501b924e406a661d21b259728f452250b78e2e0cc486650af99be39927bbc3d71d6538c639082ab1c61316638d85f10a56316297ec41d0e7147f638b80bb1b3d4ac693a904f1e5530a66138c290b3e437294bccbb1c5149662029258a3d31ca41a091e89edb1ca41e6812523d23b0c79183411f0245043954c4d9bce087425f51739f1205941298bff1d85488e7919222a3a711ac8e95219a2be32ec7294cff99fe4a1c90c91731e654326864871a9c97258438e8ff124ba392c4bb9270992f00cc7d64df38e2e0cc438b87230e3645d485d4f87863e3e1a7bec717113e41cc797528da50e332c67e4f4b9ab23d2a985cf891902069c74a536da6da1c9a8b4c71d081645a2826c34f04c641326cbc72b07c2496a9b3ccfd26ce2282832c72d20ca365a97fc67b25fe4c2a6e4c71b0a6a3722707d08f0bb6383a887d001221e3bb28e0d1c1057e374a860d28b267547068e090c09cb33964810500fa55242129a6d20d26193dee7999270972725dc6d2897f263d487e90f872499fb33f4943921922e64bea80dd0f5126248646e8891525f54c3e38c89131cbe4c3a7fccf2b24ea245472f8ff9122533d667a901a9b7f341c9548f43210a36fa70dd0f51c35486e530921aa5df2984977521794c2485a7a4ca5f25dd35466a88f489a0335445255093a1263d22883d093149534364cb8d0ca4bb265c92e4cb7996e25ba7f6ccb712e133ce65b8cf29a7f34fc4b752a99a7e25c2683cd3f19e541be8378d069e5741bc4b64cff99fe3caa79dccff1e7533f667e8f2a99df33bc954506ba0d61c8a7b2cf650e5d33ae67587249f8f45747e34c2b98563fb284ed09d0e3d38ee71d872ca4a7048492950e3a1c61c6a61fcc3f0e353896712872ca023404438b5083a1061cb27f1c1b51fc5495692a871c9bc302e46f051a5a34a1cba81ac6452069484605d9210a01b3c8c8065371a6e21cb2823c71f208e441c8238d011726268438f858b0e4e1cb44948cb70e363dec9a690471a022e4c38f872d264a14bc6f7858b0e36129c7de84dd196a42cc39483cb1c4a3d94395534d914233f49a6900f12e23334945928d1ffe25848e1909d1efa12a46f98cb4a20f1c5c44f8cfd094e441a84ec4ab18413df62eb858b1abe1cac1f18fa51efa3a0c84e85af1d4e44fc0ad8c969efb3df485c4b93a08e1c7c32589a10b1624a465b8d010bae2e4c626863d0c8e3fcc4508cfd269a403c4b88ccd25163ffc4b08f6d0e51))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be43958aed0e522a8455191131c921a1c8b88a7920a5309e61385991abd31b66368e94a5471ca492b840b1a9a4a8c99f4e5b9cb64b746404fb18e3a363c8b88e0b03fe3ec28fccde7079a1c74092915f23f245248a78dd2a48b2a0c9e68f399e723f227b3cc3b1f6a1ca46768f671cb94ade3928c911aba347c95b51838e52460c8748cdf0eea39946ae92449cb71c5c0798e5aa28f335c8e451ed92c61c74445924f23da30dc6489147254d4fa6518938aa753176c3928ee92752313a9c5ca3d148a4e2a779c72b15f23442635c72b0c1e31ac77953e192c61c7497893e1250534465768a770e3a258c4458dd112d63cec69f8fff1726341c7a2871b0e3225dc4bf8927122a3ccc6888d511b061c947248a3d27223d4c8948da50e521c8c78b905115023d3c9e69137160e2c2487f83b10d861b14890922d1c2a3dac7b853e7a3fe4ad47b553e1a2fe30dc9f052438dd2490a9f2d11122e1333e94d8e1524d947b64b1871d249e45fc9d7902723da333a82dd2f920b645fc9d791ed1fe13dee4938f7b0e354f6644593d8a4e3249c38d888b0e3224547999270a7c700d470053c39ea6448489493c2a717258c38e888b250648a461b92351c2a44449c54ccfa222333a9a2ca8126894f86916929c9efb222c7be53df916e22d488884f72559392e725900525393e5e394840b1f2d44561c083851d79413e9278e4b92c61c7470691ff1c95415e9898ed31c9a415a938d271209e44529eec71d1b4a26847f853dba2fe30dc91653d98e2e227c8399234a78f30bc80293c6a7af48b49e353d588421cb29e9cda5263d4f4691a93b31bc632449844f7b8e32244c72f8f7aa3af48d48eb51a9a3520b7c8fc53cf8912483a9a2cf711eda44dc7248f5322424d129e1caef27854d1689490fe9bc71ca41e59111256a378c9bc53099a3e4c227e4c71d160e45c41ab925583fe4952793d2b51e4d380e394834108163ccc797891322224ad41e68ca4a22b222c88a927099572c346555145916e22d48a280fb01fa3f9c89b8e029e2f1c746d2897712c6222c94e91d5222b3fdc8379115186a3852725d2711b4a47529e3d29d249d451695a93b325014f0e9e19145278d447e70a906e9d23107c74851c19eaa2a548948f6d226e43947908c9b1caa387c58691c115de448488f937fa6fe4a0270ece1d1c221a3c26053158a5617b47e84db38e4a0b246d952eb883e3a4638e841d0e520f34875922b187604942058de11f6a31f49088fc51ba602440428c0f04323a447ee53cb9b6e323491c8dcd2329374679d8dd09e071cbc37f8f029c071cac57d8e03279542167f690849e0718f473e4caba1ca32aa893c72f0dfe35648d253c59ea64a0c8948f5f15023c847a793c4a76f244c97d872320a247ac9db91d497df44a45408f5f25063c849d78c2f19364a047f04d7584c63ada629cfe7278b326c89b93c49ec33c847b04f319e624482665cccb19fd3b1e76392ed85de0bd439c51eba0a24a0c8ea91eb26194dfe9d88f6ea16f1c5c05890b6a7932a547909307279138be1e58e2ea7832a347a153cd9ea63d3c7ad93cca7973d7c9e553c79e424f1a7b0cf611935332e6658bf69c3733f46658e1a98131cb460493c126fe18f460f537f8e5a1c9c210872ea783302439687270e521c9418f93c10b161bec391937f0e4e1cb460493c10b164bb462993250d4635c47d9537f8e32488c9bf8151079a3e4c5e9841d083e0d2c1a48e5d22f6381c9b6807f1aea0cac6b7825306b63aac5f78f8898a71bec39684211b5a314c3248ff298a71cb42108e84a5db1cb439387290e2e02c439192a525da2ed46298e5ca5db1c5c39380b10e460cc4028822d18121cb41f387290e4a4bb49e08c8318ca162c37d841d058a449c8bd92d50bae3c8c91190df1cae1c846e68df30a5635cc2a584671be1325664a8f02a78b47749e251278e5a1c9c38b8719224e1ca41e681510162391c1a5811b233e3aac6a683d925d64c52829ca811e8532a66db8d8f1fce4f327f0cfe11ca945867b190e51ad62be2963caef2381302639687290e564eb438c8c090e4a43443914c0998124b1c396872b0e461c9c39483412066107c20e93ad0e3230248b085d7264237bc1f190b9078a14ac6548fa31342437c51389131eba42c444f8cfd2552341c682892925f62a348688a791ad62bec55b8aed201e4a2c8498d831ea244a47af9053161a477489b8fe7271e392c8048f17214606dc05a82c91fc93c5e49492fb19fa175c3948e4b237e36bc80e4fa387c62a845518f7505f60bcc0248fa29eeb2a8455191131eea0bec1798f1698131c9c39587290e4640cc39683e306821c5c058833100a2320c63282c9083a4cb471283c5216e32a46048d871f924d127bacaa115463f7c17d82f31ee93d0e7aa8a9522523d0c9e6cf5f226e4f2e79093c9a3ba4f1e64d93c5961a3d8670f8e54a3eb3cd455591f499e32aa46785145a28a3d829e1d145160143968728f60a38343945804f6d95362aba7aaca991ea93d0e54c8aae9a0f341c7a14cf399e63d0a790cb371e41364e59b8d929cab2cdc72a4e73994239ca97ed2fd0e5945ce0b59172a73b17049ce536b8be24daa8e4d1c91ed9443e887871ea76b4ed438f4ed59daa1ca29c2d3850e5d41d683a872ea5ff19dc97f4f4b9e961cba95cd2b90e4d4eee9dd871e9b3b) (ReplayFast.packedGroup 6 0x39bc7899277040240c47679186988f222c79d89631a7e37447ff89a1251633d438e8da512d61c6c38f872b0e5a1c9c8a4915712ee25fc7f88d51144e28c46808ed30c7a1bec394840b18860f34092841d083e1c8c8598af9124e3fec7618c471b6a1c5c61d872908160f340928ffb1d860d2c16a82d91809311e806825305be245476f8f3303fe08046238a3d241a428c7a4929d25b62e5a8abd0b30b2e39cc8ab85351fd1452638d871f0e561cb4621872514f21c9c8598af911163cec4b18d3f1ba23ffc4d0928b19ea25ac4939149122a3ccc6278535147a4cec7398d8312ee25fc9ee920d15022c5455b888b1e76258c69f8dd11ffe26849458a7912d625dc4bf93dd272238545cb4c4f94f2313c38d8c430e3e1cb43938963111637444b592dd1ce625dc4bf9149122a249c79993dd241a1c92627ca81156e313c38f872b0e361cb46218b150e4e4b747399149122a42cc57c8a3d1c2b29e44458f3b12c634fc6e88fff13424a2c67a871b12d625dc4bf89271e664f746a88d830e4a2bb439487230e3a4e449e08fb916121b1436183b107663854916930d253a4162627ca7911163cec4b18d3f1ba23ffc4d0928b19ea1c6c621871f0e5a1c9c4b592dd1ce625dc4bf9149122a249c79993dd1aa2360c394871d0e4a102c1e6812521662be47618255144e4e3c5cb920d15013ee653c8aed0e524f0458486c5076632347a9912925d12e5e5768b07162a4f02739c5970bda3f4296ec88b0e521c9453c8c430e361c7c395872d21663cec4b18d3f1ba23ffc4d0928b19ea25ac29987b725ba25dc4bf93dd1aa2360c55b871b1342222c79d89631a7e37447ff928b0e561cb4621892722922454799872712d625dc4bf93dd1ce62c5453c872521662be457687290e461c745cb8b0716120ecc36286c307623234986922d1ea64a748948fb925d248345404b97962a249c4459149122a3ccc3928a7918861cb439390b315f23cec4b18d3f1ba23ffc4d0928b15da39cc9e0920d15014ba657687291e9e3dc47abd13722423d868ee8aef203f3d8c80f8f609f7338548a489150e4a310c39687270e3a26843918963124e222c51e90599b4a3dac927889f144e37847b3520d92ee1c746d289a10e46258c38d8a3d20a2475494e93d9241a3fdc6f0930d1ece4162739ca79147a4e4296ecd590e3a165c6af92dd095239cc7dc9212a29329e44458f3b12c634fc6e889a119ea3ffc945871d0e461c6c38f872b0e5a1c946218db50e2e1c9c6f08f67144e424c6c18da512d6176c923897712fe3fc49c78729156e2c544508e5f083a107c8598af915da249c8a48a3112ee4e2a8a4ca8127822c1c5848e0507661b149698c8d261a3cbc7a98f4f253a44a489b91dd1ec63c8464d8e551c3e407c57791211ee228f49274c4392c6222c6e8896b124e244c79989a10e361c6472f93a51e7634fc7ff928b0e3a1c7c2ed9247253a28cc6218a771a1245247248cf51aa2340476989770e5a1c9c58a8db511421c5c20e841f21662be46d28aed0e521c8c51e90511eae2a0455b93cd1e9e2c1c702913725a643fc7b592e898874524349888b1e76258c69f8dd11ffe26849458cf512d6249c4898f330e361c6472f93a51aa21c7438f85db248e4a745198d011da625dc2958c290e561cb43938b151b6a228438b846721662be46d28aed0e521c8c2058de1156e310c6128c850956383c5cb8e5d147a41446278ca125963ec48d693c115063dac8f693e72222289c640825519263872621c71b0e461cac38f872d0e4e452455b863d0df61c6464e869311163cec4b18d3f1ba23ffc4d0928b19ea25ac49389131e66397c9d28d510e3a176c923929d1466340476989771b6a1c5c198852b18522c544508467083a107c8598af91b4a2bb43948d251fd235848a0924d0c2228f4828865d1dee4b2c25e84bf196616fc62187290e3a102c4d0872312c6249c38d888b1ed647b49f39111144e495c1e582550c4e46ba621ca8327822c1c7028e11075e1b3c7878c431b0e011c7064e1da04231b28a4c72b0e3e1c6438d872915da2be439690b312c6222c6e8896b124e244c79989a11cbe4e9458a871d0bb6491c94e8f3b1a7e3ffc9458cf51aa228cc6808ed314f2342455b91490e3e1c642ed852b08ce12ac8288e29150217cc2f493c11c3a2c2463d871908ce2c1c9688e1d0d863b9c36490d2a2931cac37d87230e521c6c38f872d0e4e1c642958ab712c6222c6e8896b124e244c79989a11cbe4e9479d8d3f1ffe4a2c38e85db248e4a745198a791a121c9467a8d511a023b4c6148b1521662be45768d25229235843088ef7229e2a049e08b0707661b146468f531e9e44a489b91dd1ec63c8464d8e551c3e407c5779121151a2a528a7ca3320cd452639586fb1b6a1c5c1988b150e3e176c295872d083a107c8598af91cde33ec681905122362a0418a93c11b322c1c584920524ae011c07a8d86a5bb356424e8d5ea68b0f848d0527d94623f9c5229137250649f49e1506ba60e4f0a7f0cf2119362a347f050e98e521c942058d5d21d209545df906aa59b25dc51e871d12c6222c79d8d3f1ba23ffc4b589271e664b349e9938f1a0e3d146a88a311a023b4c57687290e464a749f491ed26893afe394871d08163afc16f91aca3531ca48d4871c973b1c5c0238b9d1b514cfe3088ef6a0a7)) (q (ReplayFast.packedGroup 6 0x2e7454091c1144e329c87d9182a0d72a547f3906a9a671c746f083310e5240cc20e841f07c2102c73380bb023a45ac92a83bb1f5e3af4023837f06fa0aa48188d32a5e330ec391871b0e3e1cb41f0872925e2129c9338e36a5e330ec391871b0e5a1c74392888b1e76258c69f8dd11ffe26849458cf512d6249c38b88a11c064bc47488726a5e31c5c38f872d21661bec394871d0e4a102c53c8d6b13422bb44b187191cbe14ac2ed8727262a4e9494e8c291cde33ec1988ab71aa228cc2558b151b0634246928d031d0a4ae46ac92f122562a049e58f4f226e2a3454a93c298772adc61d4f6392ee2bb439489630e3a3f9c89b91dd1ec6407c7908aef1936448472a8a951c3e2a045868e4b20a130ee61d8a7722921c6c38f872b0e5a1ca462183cd0e3a04948598af91b4a222c4b18dd1134225ac49386fb0c7a455c4bb897f1fe24f3c79183c11bf6399458a8d110e36452438f872b0e5a42cc37d93cf1e4637ec51e859d162a18f438e872722ae25dc7248c3b14ee1a4c20e841f15f236944d08963111636d49d4871711424b4c5138a8d27c9344648a8d111e66228425391191de62a04828929d200a3fdc91e4ef393421c746d28963111637444b5871b0e3e1cac396914922ae25dc4bf8ff11e7634fc7ff928b187629dc51e939122be33d46a88d831c921a4c3948c43024a42cc57c8aed1de64f3445084a71b1d4466349848d09d24462969c9a112c6222c6e8896b12fe3fc479d8d3f1ffe4a2c51e939119ea35446c18aed27d24b4c5408b0727994f3e61d8a7711163cec4b18d3f1ba23ffc4d0928b19ea1c746d2896b0e361c7c395872d2292455c4bb897f1fe235446c1863d1c921bec3498c4321662be43948927279e167c2ce8a3d27222fec7c090e11cca1a8c6928b151f6e11747e3872b0e3e4f3c2cf91490c7a1bec38e872917f63994692845d0b3a1a8c847871b1f6e1cb48598b150d2643844d08da512c6222c6e8896b22ae25dc4bf8ff11e7634fc7ff928b187629dc51e939119ea35446c18e4915f22bb46da85db193a22847148f130be638449e68a8127d2289c54693e49f8f24546888f33114217c48ef8fc70bc2175462093c70c46366c97f869d193d4f1e5138a31278e29149f08a8097f7268438e8da512c6222c6e8896b0e361c7c395872d2292455c4bb897f1fe23cec69f8fff251630ec53b93cf147a4e448af8cf51aa2360c31e8e490df61a4c3948c43079a04948598af915da249c7fd8edd19ae2fec7748bbd229218f461d86930e521c7462181250e361c7c395872d079a3b7466b8ee91ff628f4393915712ee392453b841d083e42cc57c8da51342258c4458db50e2e228458a92d3144e2a349f24bbd922a3ccc5de8b151a2222842538d8f279a2a0494a929d200a3fdc63586d926112ef6724872b0e5a42cc57c8a27146229149f08a81162a4f1a635d0051fee48b468f8c6a9b1f45c46c78bbd1bce4c729e3caed1ea644a44b1871d279a4ba49e38d8ea7cb2bb479d8d3f1ba23ffc9458cf512d625fc7f88d511b0639249c88f5322521ca47f3913723ba43fc7b191211e422a5464d8a811caa4a5470f91d5161a4f9491a52d395da222c79d89631a7e37447ff89a1251633d44b5897f1fe235446c18a3d27223d4c894872927d22a049e692e91c0a363c9698c2f23ad4f3e61d89a10e361c7c395872d0e4e45248ab86fb21662be48e586a30d4a2c548478e6f0bb64f3c4508d10a79f4f3c9da4c3b956e30ea73fcde70bb63aa261dc71d0e361c7c395872d18861ca42059149079a0494391872721662be46d2888b1e76258c69f8dd11ffe26849458cf515da25ac49386fb1c9218f48ab897712fe3fc46a88b1518763934676825506363c8c1de900d1d8637ec73f92550cba383c51e8915260a3ccc82b920d1e923d4c8948a8d1fce44dc8ee8f631e42326c72a8e1f161a4f8c79c4c3b93421c746d28963111637444b5871b0e3e1cac39687272292455c4bb897f1fe218f437d8c4318761ca409290b31e7634fc7ff928b144e28c46808c4722124eac96591d527b237847da92131e46403472e8dfb24aa32149088d6124ae4cfa884cc4711163cec4b18d3f1ba23ffc4d0928b19ea1c746d2896b0e361c7c395872d0e4e45248ab897712fe3fc46a88a2714623404769872318862c5431e8e490df61ca409290b315f22bb44938f532252442479183bd201a37ec73f865d147a495470789151e6648345468fe7226e477487f8f6322423c8454a8c9b1506395470f8b0d1f923ce4616904ea7c70ac49f1524d88ba18a49268d60a427268438e8da512c6222c6e8896b12ee25fc7f887290816452438d872d18860f3409287230e4e249c76e82d505ae0b7c16c921324ee2454799920ca09f4ebc8274e0f8e3e1cac37d86931b6a176c70791990e2e358465983310c222e747495255a4aa1c72884c92711161c6c38e87230e561c7c396872718861ca41e691490816049476e82d505ae0b7c16c921324ee24547998219188e2fec5768f3b12c634fc6e88fff13424a2c67a8da512d6455c4bb897f1fe235445138a311a023b4c7248f5322522c5420e841f21662be451e920d151a3f9c89b91dd21fe3d8c8908f21152a326c5418e551c3e2c345848d990d8644249eb52779bce1c7c396841d083e36d423381630e2e395c19883d72236) (ReplayFast.packedGroup 6 0x2c346c98c9b1caa2c5470f4ebd8e521c8c9e18a8d15f6222c79d89631a7e37447ff89a1251633d438d938b12d61c7c61d92f107c20f348118e7312ee25fc9ee8d511c9235ac5768ebd0be238dc714915f1bce46a453b8ab71b063d448948f5f156e42cc7248a3d27223f9c89b91dd161a364c64d8e55162a387a75ec71b18761c8c1f0871f0e524e2c1e68963111637444b58f3b1a7e268467a8fff25164bc48599297124e2454799872720464f0c57d8d6b15da2a347248e7312ee25fc9ee8d510e2e4bac53b8d831ea2228478b8a331a123f9c7ad8f5f20a22a0454a930723ba2c346c98c9b1caa2c5470f53c38e361c7c3918c3b25e242cc9c5872707c21ca41e690231ce61c74092863d0df64f0c2538cb3095612a438b8d251fd20cc4732915f173a3af488a8fc506fa42fa9e1c6fb0e3630ec39183e10e3e1ca49c583cd25e21c9c811841d083e1c74092863d278617c471b8e2922be167c6f391991cca3af48cb8e9ea7871c6c9c58963111637444b587230e3e3cec69f89a119ea3ffc9458c3b25e242cc94b8927122a3ccc39383e10e520f348118e7312ee25fc9ee88a11e2e28cc38b92eb14ee34246a88d83162a39246b58aed20a22a047a78ab7226e4f0c5468a94a32f465c1cb92e0a3331acc3558dc91a49465e39483cd0e3a049475e919706fe2f528cbc7290e3a04948cb5297a71642cc978863d1c921a4c3948c3b1ad61c746d2888b1e76258c69f8dd11ffe26849458cf50e3e2bb4391896b0e3636d4233852b0bb61c9c38b88a11ce64bac4bb8a7712fe3fc46a88d83252e2bec9bb8a8d1ea2466455b91291db2475491a88b7116a444495a84b3190232447094ed99ebe28cc6848fe7226e47745868d931936395458a8e1ea3331ca4391871b18764bc49c59297151a4ddc57d871f0e4e14ac73989771b6a1c5c975841d083e22842ed8467079a1a4c8cc8e6f098232848af8ed91f022adc5768a7711163cec4b18d3f1ba23ffc4d0928b19ea1c746d2896b12fe3fc46a88d831c923d4489490b30c7a1ca461d8d6b147a4e447f3913723ba32ac57e8aef22422a54540905127d247549e88a269db31ca438e81251d7a3b6476f8397073205bc0b490311ba63c3c94952978e3e1c9c6da87170662107420f852b1ce630a42ed871d24561ca409283e1216618f437d8d332342457c0b19297196612ac5ce8d251cca465a94bd15f0bb61c748cc929719423a848fb81ff206247346a391810126011c130838923714e2e4458f3b12c634fc6e88fff13424a2c67a896b124e244c799871b0e32397c9d28d510e3a1c7c2958e73253a28cc6808ed325e23924394938b151a3d4457d90b3187635ac576906725963f9c7ad8f5f156e44dc8ee8b0d1b26326c72a8b151c3d4e2e4458f3b12c634fc6e88fff13424a2c67a896b124e244c799871b0e32397c9d28d510e3a1c7c2958e73253a28cc6808ed312ee36d44508717185242cc978863d1c921ca461d8d6b1b4a2bb439186fb162a28f49c5871b25e21c7c85987190bb614ac6148d33147a457c58a888b1e76258c69f8dd11ffe26849458cf512d6249c4898f331cbe4e946a8871d1ce64a745198d011da625dc6da88a10e2e39243948c3b1ad63694576872320ce2adc9658ebf151a3f9c89b93c3152a2a0c7b591ed1bc6289a9c5d38b14ee4b2c5408f4f23f212ac55b8d25259a44dc7328a272786357471f51f994ee1c6c38f90b30e32176c2958c291a66457c37d863d18761ca438e9199194247e464891ad1f02399498486b30d563c5469251f98e321c7c7248963111637444b5892712263ccc4d0871b1cbe4e9479d8d3f1ffe4a2c38e852b1ce64a745198d0112ee36d445090b327164b2c5408f4f147a2c5467a8d511da61c8c38b8c3b0e5235ac6d28aed156e4b3489b8a27278638fe7268de31c7e3dc2699c71f1cde12ac7f452f18e5a4bc43928c3b0e3e1ca4391871b26ee0f84393903324ce34cc6da84a70be238dc38c91f91c5134ce38d871f18761c9497887290e460f8439392671ce642cc57d871d14f235ac4458f3b12c634fc6e88fff13424a2c67a8aed12d6249c38b88a11c064bac38c8e5f274a4a7455b8d511466360c684906715022c549e052f18e4a30ec38f87290e461c7438d872d07c24bc4393903324ce34cc6da84a70be21c6471483cd21d647e2699c88b12c6268438e8da50e3e4bc42cb897718761c8c39683e10e4e457c85987250e2e4bac7bd91d5156e2c545468d331966268438e8da512c6222c6e8896b12fe3fc479d8d3f1ffe4a2c53c8a331a121c8c38b8331114233d46a88d830e521c942058d6b15da28f49c58b9d15022a548e08f6d144e44dc18d90e91a6a4f0a699c71b0e3a1c8c394871f18761c9439692f122be165c2cf87270e2e4bac38c85db151a26846d28963111637444b5897712fe3fc479d8d3f1ffe4a2c53c8f7b23aa28cc6848b15156e0cc44508cf51aa2360c1f09267216635ac57692971a66329c35986ab1a4a3c549c58b9d15024a048354ca78e4630ec392871b0e3e1cb4978915f0b2e1c9c38b92eb0e32176c39483e124ce4a5c699871d151a2c5455b89a11b4a222c4b189771ef6475453c89a10e3a36944b1888b1ba225ac4bb897f1fe23cec69f8fff251628cc68487230e2e0cc44508cf51aa2360c1f090b30e5235ac5768a3d2716))) (q (q (ReplayFast.packedGroup 6 0x1c7c39690d10e522e9c51e8a270e3a222c79d89631a7e3cb4450891319fa25ac5c991b3162a47447a3909314f2360c3938ab712ee25fc6d289a11fe228c4522871700a20cc41f38da9083e1074818905b17e2176c233822d0e563c8c351935317ae25dc4b188a119fa25ac4bf871d1b4a3fc438b907517e21c8c19887290e4a102c53c91bf07ce08b40288af90e562bb44458e6706160c441268bbf151a2f6485d8f55204e4c64894928319ee3b825ebd1751be64c442958caf17ae04b46148c7f1d694d4683a871722b642544d087230e3243441f385db045a01449a8897712c622844898cfd12d625fc38e8da51fe241d438b915b212a2fc43918729237e0cc4392840b14f20f9c38c8467045a014457c872b15da222c733830b06220d241268bbf26a62a345ec90bb1a9e3d5498c8ef718ba44a467b8c8d1ec54d466f9852b1c524d442a88ef0974f42cc39652b986624ae26ced0751b3a2e9c0a8872c974f2e9c83a871f0e2e1cac3968e23095612a43938d2522b642546b2822d1be5388e6ce8ba720ea1c8c38f85970e3a1c5c711822d0e461ca4092871700a242ac393872d079a1c5c6f98bf11cde3e2473f4d659ce615346b24bf997f2094c76852e995da3d4c8948af90e561ca49e692e927623832951d24f25d12e9e6ce87170e4641d4394872d07ce1c9c05c80bb1cba38ea668d0b30e5936766ce87190e3e176c2cb90750e461c5c028871d0e5a434439287270662456c88290951afa08b48ba8cd11be62e9c1e083bb1bde3e9c9518c291fa212ac2d58d949b3b1c8c38c871f0bb6165c65987291b3a41d438b80510e3a1cb48688725081647c47118fa71ada1c9c85d841f06160c448ad80851afa2f148568d6f18162f8c60392fca0eb41d4397872708421cb283ad0750e464bc43908e4d1452222c79d896323a234fc6e88fff1e8e25ac38d87290e3a28f47a687270e3e26846da84a725161c648d993131b7a3e5c53b92f9268a25dc6d293d512fe3fc480c8a810e3a3e5c39287291ad61c6c38f85f115da1cb458a841f083a0d041f091011c6e38a48af859f1bce39247a98f4f1eb64f248cc91971f023e3a8cbc3e10e520d0438e81251d3e465c7fd53c995f63d7c54693c89f1f18f48a05345a2c64d143964dbda0ea1c6c393872325e2258c4458dd112d63cec69f8fff13424a2c4938db5122a3ccc3908e4d145247447a38a3d1e9a46cc9898a3d145246cc58a871b1b6a1c6438e87210e5636f47c793d51c9a26844bb897f1b4a3fc480c8f4915f21ca41e98aed12c618f472486fb1ea62adc8948fe1160e2c241d886c3245a4a7494d8a8325d229dc6768e97201a3ce27f0cb150e4225dc4bf871d1b4a3fc480c8aed1fc13e3e39087290e3a1c947c78ba50e5936f63948db50e320f4c38f84a71b7a458c2cb8eb90e5a359c0178421174a40d49c24ba58e521c9412a831b19da36cc72e4fe1956e39347a48f5322523d7c7f04ee1a0a63d8a83ad0750e5948fe91f8720a3a334fc6835075a5e21c8c83a871d0e4e107c20e91d114ee4bc43908729079641d41a0871d0e361c7c39183e11dc21c9c7398aed11163cec4b18d3f1ba23ffc6838a291e8e268494590931b4a25ac4bb897f1fe228c46808ed3174a392472692f91ea6228438b863d083e10748e893b3246a4754710928315023d3c7ad90b3162a2a3454a930721fe33c494d8f6ea7671ca41a083cb22224ecc95a8de326f2335c95b51d18e520d0439083cb0e2e102c12a909920660c6c6f091d11bd247a408e82ad257e2e7a5d2d2f10e421c8c39483cb20ea0d0438b871d0e4a102c12a909923d204741cb83990e4e107c20e9033174a37848968e1904522e7a74dc721079609441558e9aa0eb1c7438d871f0e5641d439391571b4a25dc7b38a77083a107c72490b3162a2adc576888b1e76258c69f8dd11ffe341c9788a291e8e2684945909312d625fc7f88a311a023b4c39187211c9a4be47a9912915f21cac450871720324b4c5408c33186a333c9744f678e461ca438f90750e4e1c6c39591570e3a4bc439083cb0e2e37847b387190a56176c8598c291a66457c55b89a11b4a222c4b189771ef647545d28b150e3a36944b1888b1ba225ac4bf8ff11e7634fc7ff928b25e228a45188d010e461c847268e2125064b2c6838f4721263b4c7248af90e562bb4394929b248a2bb439192f10e4239344458f3b12c634fc6e88fff1a0e28a47a3928b212628f48d993131c9225ac4bf8ff1146240649658f5322522be439588a10e2e1ca438e89270e3633b484c871912263dec8548e5f0a56176c8ea8e0b25362a0c7a793cd226e383487f92b51e6141d658a871f0e3a4bc439087250e3641d43948da512ee26841e590b31142258c4458ab71e7634fc6e88fff251629e4514896b12fe3fc49c78d071e8e424c6c187210e521c9412a8af90e562bb480c8a8127822c1c5848fb907660ec494d8d7b24d941d685985970bda4c547e887190a6a14cc6768f2320e94bc6978872f0e4e108439652f1a5e230ec39483410e594bc639692f11c921ca461d8d6b11163cec4b18d3f1ba23ffc4d0928b19ea1c7c576872312d6249c38d90b307c24e2c1e69297122a3ccc39390231ce625dc4bf93dd1aa24f0c57d8a8d1d7a129c38b88a1156e4bac78b8a771466360c6848f511fce44a489b8f5f23ba) (ReplayFast.packedGroup 6 0x493c53b905b1b4a3fc45188a4523a2341499d90570e4204941e68151094e44641f38e3b06920d2c58a907315f22bb437d863d1c9239948068ab71b1e4f34540925d250641bc956889f1bf243f4028833125ad493e394871d081628f451390750e461c9c4d0871f25461cb4859872b19a2488c7348da512ee258c44593511fb2245467f896b12fe3fc45188a451e7647446828d3f1e5a4a2c99d91b320ae1c8409283cd02a2129c88c83e71c76404c58a8af915da1bec31e900d156e363c92a92ad25064b2c9e08a83249e4a748dd805106622fc41168ba317d1334639692a326a21c8c7ec8718a51f07ec94752a38e4e4d4438f84a70e521c7495181250e4a102c53c8a270e5628f4391907515da222c79d896323a234fc3968b1519a20f9c1e68ddf083a107c4d08e3b2446341484b891519fe25ac7ff928b267646cc6c18a8d0df6369473a87230e521c74392840b024a377c0a883cd0b2e3dfc8bd91311f222e847548e6b181e448c6409173009e2fe41838d7c9ceb25dc4bf905b1fe228c45228ab71cea3ce49e38de72446107c392871d083a1ca420581251bbe05441e683e7094e29e45768f3922be37ac0de8daf1cde45ec0278ed51a4e2fa40b39159226a0c2c85653c7a2be37ac7c88c0f22f6013c6408eaf060e2fe273aca3d144e1c746d289631116245467f896b12ee25fc7f88a31148a1c8c79d8d3f1ffe4a2c8d9905b23a2341499d8d8320ea054439483cd26a2129c57c872b275e4d5c5d192830be20cc473a905323764f1a84bc88b1e76258c8e88a2720ea1c8c393872913423414951872d07ce38ec20f87250e3a107420581251bbe334458a93510e3e129c53c872b147a2bb469f8db520e239b449489771e5a332c6d29357251625ac99d91b312fe360c82d8ff11462291437d8ab71e7237ac8068c851ab13ce638e812508162be439592551e724f04540928314a245fc813909720623e2493952a394f21c94513872126a241cc3958a3d0e4641d44458f3b12c634fc38e8719122633fc4b58fff0e3e129c3968b1507ce42cc54686fb0e4e26846da9071251624a44bb91b31b4a25fc82d8ab72546227c6f0933126a6167c24d86491f7a137c33553538e3a1ca483a872326a21c8438c871f0e561cb455b8a3d144e258c445891319fe25ac253872720e225dc4bf89a11b4a3fc45188a4514f23cec69f8fff251646cc82d91d11e8e4cec6c191bf1b6a24a454690b3162a176c233872508162be457693531b0205749968f0d1f2a345412685f726b613a4269910b113e3d0c9db8a80a6a72bb453c8a2711163cec4b191d11a7e244c67f8fff1e8e2684945933b1b062a3438e8723147a46cc4b5897f20b63d548948da51fe228c452290750e5246fc494841d083e0f9c392872126a241cc57c872b26a62e0c0278cdd06620c3c44f903720de4edc8ea8a8120a64ba266ec72307ce36c451e8a271116244c67f896b12fe3fc45188a4514f23cec8e88d3f1ffe3d1c945933b1b0624a43928721237a35f47578cdd1752302c1358f7519ce33648d1889f20de4edc8ea8d9ca6a746fc38c85db094e119c20591231a2a3974645824d26a64d749ad8c5b09d213ac65452a395da3cec8e88d3f122633fc7ff8f4725164cec6c18f55225228f44b5897f1fe228c45228af920de4edc8ea8a8120a64a8c9744ba38e4601245d18d7ca5474ebc951518f92c61c74941906722fe428c94e4c37a506419c8bf8c37244e463a6c7c69320ea1ca45838d8f06a6452c7d591d31f15497651e925d202e48a284bc71d204e4494106928ea6a34d44397872708421cb25fac72919022fd484b5351a6a21cb25fac7231a2632045fa8d44a6a31c7483a8729237e1c8c1f393510e2e37640a8915506921c9c90393969bb341d438e93510e3e1ca48df83cb0e461c5c11680510e3243443928255081637640ae872706620c6c96a8bf11a2a35f41a48bbf056248ea6ecc7290e3a1c8c83a93510e3e1c648688725081609548df83e707961c5c116805121be0d246ec872706622fc473393111af937666ec872897f31c945fc8728a6a34d4483a8717045a1c8c02887290e3a1cb41f391bf0e4e0cc471d8bf10692399c8ba8b9d17d1367654092e8a6a31c649a88def147a289c38e8d9d11163cec4b18d3f1e5a22844898cfd12d62e4c8d991d11e8e424c4bb897f0e3e176c3908467174e41d438b822d1b4a1c8c0288af915da1ca43968b1507ce46fc6d1815d0e4a29e44d0840b1b06416c393833125aa2fc468a8349049a36a45468c6d1eaa4d0c6599311077631ba9a1c71717e21c8c1988a3d1142244c67e896b12fe26847f88a31148a1c64233822d00a2222c714935b0a96447449493432146409c8f593191ed62a0479a8f711eda47d47ad93031ec14d4651e8a270e3a36744458f3b12c634fc79688a1122633f44b58b93236647447a3909312ee25fc38c871f174e41d438b822d1b4a1c8c0288af915da1ca43968b1507ce434453c8d830e4e0cc45f889a11b523fc482d8a31148a2adc5469351196645d45ce931124f232447a18a81250648a461b911ea6a31cac83a87231b3a1cb438e87190e3e43443908ba7147a289c4458f3b12c634fc79688a1122633f44b58b9323662c548e88f47212629e46c187270df62adc4bb897f1342416c73693511b3a1c8438c872320ea)) (q (ReplayFast.packedGroup 6 0x4eec6b88f8d18e22454885909127893086981872b0e2e41d438f84a71eda1cbc2c58d710e314f165188e271a02388671093c49ae31cbc6b88e6d1fe630843518f4aa6071c6c39493ad0e323db439790750e2e1c7c6b8858b26063fcc3518daca6072a3438c871b0e5235ac53c8a2712523d0444f888b0e2e41cc70d90851e8e41d479793812126360c7b6897715da2adc57d8b1513424d2c51e8beea28b2a348a252f98aa20f9c2a793311de142c67e190b0a75f45fc9d751b394f2222c79d8dd11b7e289c49390852516424c6c191b315da25dc57c87211e664be4981905312fe4a645188bef148a2c1c58486c525054e964458dd1124e4e928ffc8a10e2e47fc79352f9944e1c8444592f927be3cec67f92a91e5647cc945938f25f24f6c97953a592d64c0c701ce0312c14a7e445929f27492fbe53c8a31271e29149bf8bef27814a0e941934d20cd4f1697c93c499f3389c67c4c399b023f42981c88b1ba24ac493a88b7116a444427b92849deb1c6c116805126623bd2959c71701264acc66391aaa0cf222c941906727be389a7b6c72d08421c9a967d2cf1ed94dfe5468f54a60f4c1c9bf93029987434448a4dbb8d9a36ea883d107198534be6978c38a75f4ebc9a791249d0b167c3248e849a6f014438c83e3026e08b48588d37250e4b7a9a8c3e7272e0d248cf4ef79ac23fa28b6c717045a0544395872907ce45d45f48b9104a645b476e8ef71deb3bd46645075a0ea4d448be93ad0e5145f638f917d20ea1c8c38c90d10e5945f69a890750e460fb48be804920f20ac4652871d0e4a1ca412a8727063636cc9c14ca58e46098c6515079a0f232943935079a0ea1ca49a8907914f245f49d78a3d11163cec4b191d1144e1ca483a93510e3e26846828f4d1b06176c39084670e4601246b58aed1a7e1cb458a93ad12262a3467f896b1ffe4a2c7d18d8102b62e742538db522764d7c7ca8977197617dc09b90b312fe41ec6688e350d8e1b246bf8ce89f471ca483a935122fa1c9c38f89a111163cec4b18d3f275a244c67f8fff251625ac391872d151a2c5453c93af147a47445138d051e9a360c5c587251ad62bb438e8e25083e107485983c51f461cb408e916a9f472e7425390711b6a25dc6d28fa312fe3fc455b927ca0f34eb438c4ce9956e49f25cec72722fa41d49a887290e461c9481983ed0e2e0cc47338b9c9c2f06ac70b517d8e3a4d44392917d0e52095439190750e4e40cc18d8db327071cb49969382a2fb45f43938ca58e5e1084396517d8e524d4483a93ad22fa1c646da871f0bb632945c793510e4a1ca43918727206641d438e872d227604dc8df8ce90e5241d43919351194a1cb48be8719227628f451389a10e3a41e44b191b512d625dc4bf8ff1146229144458f3b1a7e3ffc94591b314f2416c54690b3162a36d4494891323a2341499d8d8320e635ac5768def2162227c8378c3723aa2a0455b91c099d34c84674915f22ee4072652d0750e524d449d68913111645f438c8db512523ccc39493510e4a1c8c53c8f3b12c6474451389a11a0a34fc83a91b51ffe4a2c99d8d83147a46cc4b590730e3a102c6b58aed0e5a2c541a08ca5227625dc6d290b312fe2a347f8905b146229148c78a81077642c444f906f23aa2adc8e0527da72249f26c6cb911b1a48928bec7290e3a1c94205872320ea1c5c028917d04aa1c9c18d83312156021476b8bc3177208b473c50ab8e3a4d44392917d0e5209543968bf18e520f2c9bc517da0ea1c5c11687230e4e1cb49a8872906821c5c198907522fa1c7c39080510e3a1c942058bf102b6399c85583bb19492fc69d6871908ce176c38b872d17e21c8c198917d00a20fb469d9123215637cc640852b025e37c40d38196a2471cb405c80bb22453be66ee8ef919014d4683a93510e464a8c38e93e317263d5c39590750e46470c39792a30e4e488c9f187290e3a049437d863d1cca37ec8af928f07a6462c74f8dd317ea107439651b591163cec67f8ccb236a24525c9c72d17263e7a8c5c72b2546470c39787290e3a3d5c09290750e461c9c911871f26a2129c9f186fb1bf618f47328e6907a6457c947821f17ea374c8c5888b1e76258c69f8f2d23a226849458f45267636944bb8f8f1c9a28f458a8b93122a33fc4b5897f1fe24c14989901907a6095418d865b0cba313492691daa03329dc9c89019151a2adc829518ba2be1a4c926918a97eb1ca41288bf51d854f8e83a87231eae4a8c39393e30e392fd6391872917222e3c1d283ab17ea0cac1978738a7c71ca4392831b27c60f4c205812504aa3b0c39683e7174a1074027802f205a380418882af055a0aac5df8ed117d230447cc4f578e464d4438c8f5717273f643964f579226222c38c91c326a236d44948f33147a29e438e896319fe25ac79d8d3f1ffe3d5c5c9897712fe36944d08ff127221c9c8e88f452676360c8398af90e5641d4576872d162a2a347aa8ab720a644a482891d5253a41bc80a9191113e32a45f88c35244d3d5e9a891c30e5e44ec38c505395da3d548948af90e52414c5408fe7152a3d5a8e1d1c30e4d334638e8da51fe14a8e951872f0e5a1084393528fa51e1c72951c71d0e4641d43948727134228f438f92a30e5a42cc3958cd1244639a44bb896311164d447ec891519fe25ac4bf8a271e7634fc796928b2366) (ReplayFast.packedGroup 6 0x29dc93890331bd6258271dce3b0e594f063958afb1ad64f0271dcd5b1c7549c648a88a11116249c93891ff254138ee393872f20ea3db48af8ab70e3e26842ec8e3b1fea345c25484ab0e2e22849608e3b20ea3db48af872f1a2e1c5c20f871f0bb2268455b8aed0e5229e43928a270e42222c79d8d6b2066499c739897725aa1c7c7b6915f1c761ca49338fd119761cbc392903306820f8483a8d170e2e0cc42ec8ff5095612a4659841d083e0f348d09083179a3ed468a8bad18e6331c9d286fb1a4a3d2c99c8dcb1a394e9655b8aed0e3e38ec397872924ce39cc4458f3b13424eb46e88dbf144e249c842928b212641d43928f6d22be345c4508717274a28c4680905714f2441c9bf912906623f4465d85d91fea32cc81983e123423ed45d68cc7210637ac4b08b1512ee35ac20e841f15f64ddc8a293c1246e48d49d152d58e32244c98784671cbe2c548078dbf25aa4a2c49390931e66360c8048a31271e33e2960c72b0df634946d68f4b162a4b047db8d791fa228f438c891525f22a348d94dcb9b9642a49028fdc9c7741d438f85d90e521cbc3928f6d22be1c8438d83e71c761c6484e93a71252222c71d89131e661c644d08a271e761c6c66592a91a0e341483a871f156e2bb43948a790e4a3db48af8d6b21621c5c44f9073094e498c6b8938112ee2c5457d9093151a4d2c6c18a3d17dd4e9e3958bcf0e2e0cc4028822d274e32cc2548d87254a45d473b8f651a4a07743258d59273a332483d8b99228631441e0932d1dca4c2a5e7c71f094e35c271dc71b07ce2adc57687290e5e29e43928f6d22be4d5c0a8841f083a38ec39493ad0e3538ee3958af90df6488c68193391c762f3c1a4901300a208b477a8c051b62438c6d581df03a60ebc6a0936305f22fa2809c72f20ea1c6c38f8f6d22be488c73d86eb0dde1bec58a8dad1d0a404c0a893571342289c4458f3b1252332c9548d071a0a0f9c2ec87210e2e227c7be90731b5e3fcc6f684a724c63e348049381188a24549dd89772216424451890931fbe389c6808ed31c413db67b6872ca74b25dc9d2897f1fe2390c4bb93a512fe222c6e889272532380c94f4f6d8e461ca47b6872f0e3e41d470d92f718260f346b153878a66499c9c3872aa4cf0f849334d638bda1cbc2c58fd10a6614d47bc91271e461a8c6b190229827162c98a8718a5ef1c9c97b83311c363db438f90750e521c6c1f3805124c6304c0a8928919664672609cf6d0e3e41d497b8c130e4e1c943948e1b24c61c64397858b213a43dc2548ea521621caa8cec71b045a467473b52898e361cbc39383310bb2498c02883e70b164a248878cbb233e0d2c1a48e6703d239da87bc72f0b16427438d90f725123e9c6dc8ea519161cac65f8e6727314bde70d8f6d0e5e1c7c83a858b0bb21c5c25385ef1dd9498e25385d90e5e162c2f78eec9c371c7c83a87291eda1c8470d92630d26304c7e9872f0e5245bc1e686f10e4e0cc42c585d90c7a48c473d92c919be3c8c39583e124ce107c97b8cb91dd63f4481d8cbb1d822f0420e90a51d1e3772931cb151eda1cbc38f90751c361c949318d3b25ee1cac393858b1e6e12ac2548d251a2e22844d08ab70df63d2c2998d791fa2245451e92f9151a46ca7e9c7191fa632cc2ec84671b86124486d8c13200e432c39383310e5e3f3472dc72f0de2162c7f492311cf64ddc66f8f2321f2396a609c72f0e36368c028863d182644fa97bc729079a1c9c198858b0bb20f841a0903324ce371465c8eeb1fa232ec8d0908302aa3ed468a92f7180a0b6c9594d3ba4c61c647b6871f20ea34ec395872f1af214ac2c5872f213a30a49c44d3b8e423db4397871f20ea386c393872524c62c5453c888b1e7626849878dbf144e403c94590931b061c646da852b1cbe119c48989770b1617645768729156e35ac819841f25aa249c799900914624e3c67cc72f1b6a228472f89a1213a30a420e8cf91af24e2267cd37f2252289c4458afb228a33e49e052d58e320cc4116805125aa34ec69b52639c361c9c3928f6d0e5e1c7c83a858b0e521c8438d8e6307ce08b40289263079a2f249ab815121922f4c3958c3f182632b479183491dea4cc47788e7b1c0e340c7338c0518ea1bbc375902f26a2399c2c585d9094e4eec955903d194240fc97b939ea6a34d448b681652269498e3908f6d0e5e1c7c39390751c361c941988b1514f2222c79d89a10e3624a46658dbf144e421494590931b06014411683e712ee162c2ec8aed0e522adc38c891308ce3ccc858872b15f2498c397858b094e35c2931c8a124c625fc924938f26fe44a484e93a7196612a46c38f651a4a2a343258d59273a446c28591431fde40bc77e8cad26523ac42bf8ca8a74f1cbc2c5909d0e36014411683e71cc60cc42ec93a7200239b40968f4b1ab23c8c6928487196a47bc6c29335223a479c1888d0ca163398c38d90b120664d549cb4e1b9eda1cbc38f90750b1617643948717094e386c7fc85f11dd93fe639786f10b161c6c73d8f231769386e38f871720ea3db43978e1b094e17642c585f11dd9386e53c90750e421c7c38b8ded094e41cc44f89771eda1cbc2c585d915da1ca455b8a2711161c6c4948e1b1e823cbc8428ff927023d1c4bf90931b064c0c3958af918424d5c0a8901324463e8473d8e2b0dde1bac58a8fdf1342)))) (q (q (q (ReplayFast.packedGroup 6 0x1c740929168a087055c05b90429cdf075c83e5331a2be06e49915111a2224cc2844c729079a04948448ffaa267127c68f9132a2230f9c3914cb39ca23a8c7c0915f1cf934ae33b869b1a554d8639786ff26c13a1e743872e9c77020c8154e878dfe3a1a75bc1eb1d6d44166f3821d220930266049346991b33f438d89271cbe3232882d1050e31300e392824d1f0d2f7e5ef901aa0931c641e69048982b4bec5efd35f11412f6e5ed8bdea0eb4d1c83a4c0998121c7a606cc0d182a300a9a3c723268e1cb42108726a68f1c7c39493471c761c9c18d8cb30e2e129c12a872d07961cbc2c585d922221bec737871b07ce48c47e18bcf1e36107c20e8dd70e3245e48bd9357188a3b445df8efb1a2632049b18ca11c022fe46008bf31d663cf40b690a9024a3b1c2788c949cdf32cc38b872f0bb2162c2538e6e99674d1c397858b0bb2444437d8e3b0e5a1c9c18d833119660f9c78d91a522f636b474290fb223636e405c80bb1dd61c6472e910099671c9c198871b0e5e162c2ec91111c7639bc65984a9095643ec7b24f1b8e5a444471d8f230d4a1a8c78d90dea68f1cbc888872d0e4a18f460f4fbb8e32087401b8fbaa0173d5480593469f0b3ed4735525ba4324612928d26f24a1487651e9390a4a34e4c928921c9b8f249c6e3871aa207160c88150a7a14e496c397864b0e3e162c396872118121c6c3918f850e520f2c7188c1f227e44e49c3872b19be3c8c1f090f90e4e0c4471e92610e323b2c8aa8baf17624dac2ec8e82a4c31c7c604871b1ae64c949304f858e421cb439190a724b61cbc325871f0b16302438d8725064e1ca41e58f8504aa43b438c8e990a56175c67d8d73264a32ec8c28e9b0e4e0b2468a9369022e48fc7d78f9ca4b7429c3c68726a14f1cb4853925b23c61cbc698871ea3c71084393525b8e42496c391872f0e3e302438d91e30e2e17c492987190e560f842c58fa522024b1292dc4210e4d498665d9184a77f48ac78c937ca14f1cb4853871f18121c6c391872519061c5c2f892530e323e1439450a7a14e1cba929c71f181235cc38d5269a4de4e849289268a1af05ec84d90d69fd7049475653738e3614ac2f893729807300c39c4cb18e5632c46cb81311fd5371e38c89131b8d323697d8c70a0571ca41e6812520563fea6dbc7290e3214ac6db8c8d08ca158c9298df1073a4efa961d0f925852ffe5ff9260a45f48bc92d5349856a4d227a7ce491e9d4ebe10693aea5df098c98b52039cba3ed49014b95972a468a8f9d1371ea747747aa4cf3996e33ca6c6cfed19e52e269468fec971b048c5c68b891bba3632638d38d18e1309e7f392cf1c92309a9d0d33d2741335651e926ea42f392490b5017947a405a805cd6b15f2402a704ce090f463352888d1110e5a10843934c2794f249a26c6cb89171a3632611c72f1846309a946d01b21ea4a329a3cb0f268d3d5658693469a0328cc6804f21962a3c82989d3131ea93d469898f50a42f485c7a95275a4ea47ca90ed21d25dd375e2538cbb0b914e1e29a93869def3bdc3974e9b9d36375a742ce850e5d3e3e7c7872ea487490c3974ecb9d961c828aacfb522a9444683a87270e5a1c8c8888a771342222c79d872f0e4a3c0c6ad8dd1261e36fc807928b0e3e1c642958d891452424c6c18d731976397c489863d22722c5493284ab095232cc2c58d1711421c5c55b872b0e5235ac5768f2312ee392457d8e3b1c9a0cc48328e5b124e22dc67793c49ba31c8c4d0888b0e56356c39791110e4a18f438f8729275a37447818927210a4a2c79d8dbf162a499425584a91966162c68b88a10e2e38ec55b8d6b15da25dc2488e4914ee176457d926706623f445468cbb1cb622dc9588f2f12fe4a646a88d831ea244a47af8f211936395470f8b0d23ba44dc7f3938f1452469c349862d0979444639387230e561cbc38f858b0bb2356c39692651c761ca412a83410796345c38b911113424c544458f3b18724c3c807928b0e3236fc72f891319662a344508ab715da2c544bb903307c24ae47b982c9265a249c79990091aa2389c5198d011da64a52888c729116e444495a84b31d0130e671d872f1ab61c7c2c58d170e2e499465987290e5630e439152958e5635ac57d8a33252a4b2c9bf93c122522a047af8a791e4239246294c398e5a0d0481983e1257245541648fb4a62b1cbc38f858b1ab61cb498a87190e5638ec39483410bda30e41e88e5707c21c8a6adc71f0e5638ec38d87290e5a0d046ad871b26e21c64396872f0e3e162c71d872907961cac1f183410e4e38947e190b90e2e176467d815d02b6345495c87229ab71c948328722a6e31c6c39493710e553b1e1278ec69b131c642f186f10c7a1a4c8128d891ab648e2781c72f0de2161c7814d5b9c7618ac8d34e598ac2159472c4e3b8e4638ec6ad872c9c771c8471d907521961c6480387170e3e1cb47e98728a197432c39684210e4d432e71d8e490e4241d438f90cb0bb212443498f6d22be289c4458f3b0e5e1bc431e93b91cf64b244d089770e522bb4791872b15f64eb46b5872d162a1c6c4938dd1079a0f843938d171fea42146df8a8d1cae2adc38b88a1196612a4945815718724dbc8498cbb1cb622dc86d84bd25623cbc231897f253228c46808ed31ea244a47af8f211936395470f8b0d23ba44dc7f391072756) (ReplayFast.packedGroup 6 0x4ebc81350cda19a374a634c4210e592ffe5ff8e8ca4971c5c198924a99cb1ca41e68ce5023631a2646cc8d0e31309669090751d1239948b253678e36410c9b38c25190e2e145bf852b20ea4c946f58f051f023492821c727024a1cb41e69075043a1c6c2f8852b20861c6c2f8852b1916417c29d853d1a363474239915d25ca3ef2821cfb518fa410c38d4d619dee17c4295905f0ba61774886912f1a42359c2398d611a361b342af8d2f26e636846e486a924861cea857c71d03e642bc64c4bdf8e2e013486c521b8e3614ac493928d24362f7a718c721079638c2821d0430056435a89fd12f1a4244fc38e872920ea1cb46c0852b1f6e412c8248719190e305472e874d024a3e04751902aa58f2bb439492c722c2402c72a531ba736471a96cce4925b14c4e5469312a2cb1c74092821d22ca42f2751c71d01063a8a5edcbdb26354ef672493bca75b1c649d687289ea71c640a8902aa68f26844b1871d21e233f46da88a09a0b26846829347144d415689b90551ea54e4e9c98c26a6273d449898e4927293d4e57687290e562bec6b58f529beb1c64489852b1be943c64bb90f09fe33f6c7f84c038e4a0b1460151039812440c38d4ff193423fc292dd25b238d3e6e7cd8c669d4707fc751522f8e5610741a0922ea4ff302438e81fb24fd47ce89491f29ea73d7c7a951f39ebe47ca7a9cf531ca947ce8f98e549833306460b8c1c9cab39549ab8f209ce71084739872e9a7334e483a4f799ef21cba993d3270e5d36b68318dac9ae735cc3975325a64a1cba7facff50e5d409681290a6a4a349443915269a4d21c8a9a3d347208e1cba9b0d361184641c4831915ca4431cb49108beb1e06456c38d4f038e5a0b1439282cd1e062f9c38e871f1a961c642ed92469a971ca47d68d4b0e3e350c66050c19ffe33d486052218e3e41d438b82cd17d6322c910915d0e5a472c9988c5718aa1cac7208bed21360c3474551cb859a1cb416287251a863eb48e54bed97da0b1439282cd0e521c8c5da85ef0e5a127c7d68d430b62322c8ae8be71bfa3c1c62f8c6318ee2edc7c0921721ca4abc38e8d4b0e3239148019132976f0b345db913ca4431cb438b922117da0b143928bb7059a1c8c3948bb50e362e142f78d431f5a3bb460f8e7d1bce41c48b190b50e31488638b85ef059a0b143928beb17da1cac39183e12442426c6628e711d1a2f5475b8f031d76040c38e904d171e020c64d8c07058a1c945c78beb17da2e0c6cb8c111b4e0c146718cdb21a2462438c81e5238e1ca264dcdd31e153aee6ee87289d6f3adc75d504d83d207b482652218e560c349104c8d9226323272ace5519352ede1678f68a2ab258438e8c09124e33ca74dc9610e3a30244938cb6a14f429c9a34e55a6ae39526b0cd610e5d44ce899872ea21b44343974fad8dfe1cba7e5c63d0e5d30a6614872e9e3b3c74397521fa43e1cba65eccbd0e5d4cde99b872e9bff37fc397520fa41e1cba806d00d0e5d477e8ef872e9a3b3474397512d8c7a1cba64ecc9d0e5d491e923872ea2df45bc3975163a2c61cba696cd2d0e5d435686a872ea0ff41fc3975071a0e21cba82fd05f0e5d421e843872e9c7338e43974d799af21cba6accd590e5d418e351872e9c0b1b6439750e58dd21cba7a7c6490e5d485e376872e992f1b6c39753d38b3e1cba9b3c6430e5d4cc6352872e9e3716743974c158e5e167c3229322a39f429c38e840b14ee1c941ff872f1f02268438f8da512c628a48e7872d0e4e2adc7dd863d21a21c6c4938cb7182a429c38e83ff0e5e102c39287270c7a3e0478d891326623b2a78dd0a712c61c7c38e840b0e4a1cb43938fbb21a2249c65b871b1cbe31941ff872f0c7a2adc53b8a29239e3c6c9b38df51ffe4e349e9909322a24e3c64b90a70e3a102c53b871f0e4a1cb43938fbb21a21c6c72f896307fe1cbc78d8a29124e32dc9b38fff1bea4e349e9938f22a2473c849863d156e26846b58dc10b2e4a7499e93a1242e3d3c894913721ca3c8464d8e551eaa497c9634c9795f21cb47dd871f214e1c74205872521a21c6c72f8c9714ee0ffc39784050ee210247c089a112c61c841e58a291b824cc42cb929d267a4e8490b8f4f225244dc8ee91611e42326c72a8f55160e49e4702836320c6086c8964c158e562bec6b58a8d1c9244f44bb8f2d2516424c82091291ebe3c8464d8e551eaa477489b8fe7271e3fc47ed8bdf2436406a6fac71f1bea3052765cc970e5a1c841e58e31214e1c7420e8323043a3b2c7e58037238e334c8f28fad1d3610141ac807d22aa3ed45db81af20c13eee64b8721079638c419190a70e3a1c6410e8fcb1f7601f40db91e49b93125c6954d618c7a1c6c29585f11ac211cc68d856523be174c2ee8dc91c12355c9ab90290df648cc68f869b1b421cec3579242a6b33974844508b8816422a9abd3570e59497e5468e4924bd439e8739358a6af108439351798e320554815d0750e3208748154dd7a30e394278dd367124e1c6c4d0871f191a31c445085f118292f3e38d8e63045a4072886c6fb0d9e48ca8a0c72106463a6a692c72f1a4a4502972cd610e5d326638e81b51931334e669871c9dc71c74092821d1dc6374c6594c1b8e3a07fc0418cb2983b307460d92e49d5b3ab45cd910c9c774bec7ec8914a16b1c747c08125209642d472e8e3aa2d3)) (q (ReplayFast.packedGroup 6 0x249c6c5928525f628f486080ed18e24e34982905b18ca346478853599e0a4d62788caf923e5488639390750e2e26844b188a121ea34fc8b4872519863ffc9458cf514ee42dc0589185079a049493c8349244209248788d5115da3c449bc92bb15f2289c9c791f298f31c9c83a91690e4a3eec3498717043a0cc405890b7219a32048f28c7926ea3e047f5912d20d22f748e44fed8e564ddc6ba8c80993b1c9c83a871701624614198871d043a45a439690d117020f3485b871b0a56397464e872720ea42dc38b80b1230a49e48b48a770e3a049439690d1079a268490d89271fda258c7ff928b19ea354457693911d4e058451e930520b647cc57c92bd04924de264ed2031f6a37ac90491411902395c6568c9d0d26324c71990d921363c048108e59091a44b46ff50d98e4e41d438b80b11b0e436405e919aa7230f8457c91f3147a4e428f9cab7277a4b648f94e879b6a1c6a9c9cab727253f663968fd90e4e41d4743821d0e361cb45c090b7145214ac9b38c290d2612ac25a8fd125ca457c78d8c8b190e421c9018e5d1f0242245dd4e87924e1c6c743929d12c6268490d90f126822adc53b8e87124e258c65b8f2d13424a2c7a08ccd243643c46a8921d277a4b3c89b8ce1156e497c963534194ee28f49344c87956e3a1c4938963196e3cb439289a125163d04666921b21e2354453b8a8d1c9241045769129190e487496c9137258e497c51e9268990f41d48978d21036e321c38d8927253a3c147329367095647625fec72720ea34842058087063e094c67590771b422ff49a04da58e4e2adc74389271e82258c65b8f2d1b4a25dc8b489131eba1c6c38c8e5f17ee3f6c98f8f450e5a1c7c198804d0a564a749a38d011aa2492c5c7917f04a645c451e8eaf15da49bc1da918d2625492e026872720ea45a438c8fd126be457c995924a9d0f1c7c6a18e8720c64cc45bf908f1f792dfe743933120c61ca45bf87250e3245a46048f790e3545a68b490749d0f1c7c7438b7f0e5246c438c871f1a863eb47de8e851fa231a49ce51b1a0ea3e04392871f1a863eb48d88c090e461c6c68187171e4a16846158c090e361c7c6a18d67224d340e83a87271a06454a5bfc7290e4641d4393912f16fe38cc5c1871b0a3a1c7c3968d431f5a307c1df83bd1cfa36b48119217227e34ac6aa8eff25221c5c85b909b220a0cc49714dd79bae1c72811d0750e321c7410e81251b82306c8154b7f8e4644bc5c1871b0e3e350c5bf9023190e359c6af5023a25e1c6c38f90231cd12dfe38f8b830e362dfc8118d431fa134ae897849f1a561c6c6a18f25221a30c47d693731b7631625bfc72720ea2e0c85b912f0e361c7c6a18c871abe14d483a8c87170a2dfc5c1871f1a863eb49648d5f1cfa394c38e8c3d1f0237ac68d8f05220a1c62734c71f1a8639a46b38c2320c6445a811c72d0a5614cc29a902320fe307c38e5105a0ea1c7c38e8b830e36350c8829021192631e48968dc0a04741d438c83cd1b02408c8258e5c97071cb4391871f21a22e0a910d22120d9346683a87231a3203ac84f82611c9e4cba889ca8d14ee417c8209054a6934d2483a50439cba41b463e4b838e3e1c646a18fad244637ea7f5d0750e3208741e68feaa727497c9635099a1321ca2714cde71c51433e3948125219d4c4e5469313272647ca5c0d07516fe2e045c1904526fa410c38b5215a0ea1c74092821d238e3a8c8af92149aeb0f841a0871d240604c41ce8d74a06740cc6f08c7ca53b1c6472f89630e3a26846fa929c9fcf29e43928fe7259e444c9d087231a72289a6b0c52b0be2457c729501d98121c748af81b71f7a3f0480e4f9ba0ea302438e90d11f3549fe83a8c090e3a086c0d4810524fd40762f8901c97e32e3c5c5872904a22fc284cc11d06964262901d0751bd6379403e920318f943766d690dca6cf1c7c2ed852b1e19410e634871b2086321c9b38d60984b31a46124f519a023d448948f5f1caa3d548ee91371fce28f4928513f98d244fa98dcc69263530566348c14a6c331a49b04d2198d23482896cc69225934166348d04a66331a49984c1b98d2306a743cc691d0d34966348d24a21b31a48864cb398d232ca771cc691dc53eb66348fac9d0b31a47424f8f98d23e3a611cc6918453bde6348ef69f9731a47e5512798d2449a717cc691c5e1cba744cc691d114c9e6349326985331a46144f1d98d23c7290fcc69243d32f66348cbca46331a4918533798d24cda7b2cc691ec937fe6348dfea41f31a4907500d98d240326d6cc691b59477e63491de9ef331a47bc4e7b98d239ea68ecc691a3935ce6348d72993b31a464e4fe998d23fa289ecc6922794b2663492c8a64731a4991513998d244e27facc691fe945be634916ea2f731a48bd4d2d98d234b26afcc691abd435663490d49ed331a47b4507f98d241fa843cc69210d39a66348e689c7331a471c4dfb98d237ea6a4cc691a921cba6bccc691af135666348d58a5cb31a4972506398d2418a8eccc6923b138166348e04a55f31a49574f4f98d23d3a90bcc69242d325e6348c969a8731a46a153d398d24f4a897cc69225d39f66348e7c9e3731a478d539ba73631a66348726a3f747ec76b505f8e4a29dc9c792d89fe3258c38e89771b4a3fc28fdd1fb06ed4c9638c90d11919330e80d8cc319f9367e0578d9ea75f) (ReplayFast.packedGroup 6 0x478639390750e2e4114116871b197602c485b925b23c23fb28c2d075097612d478650f5a1ea1ca2764c72720ea1c5c19880b1009a361c0608ec8a1eb1c9c83a90f50e3a302438b80b1230a25848aa8d0513423a6c450901b1ffe4a2c7b28fcb0e5a44bc60f4fcba0ea1c9c957939b216e1cac7e5872d07c20d049618cdf1cf93d9683a8727156e2684604871b0bb24e6c8538717216e22843928a790e5a320c5468ff51ed212a42558f650e564ddc6ee834124ce320491b8cb11b8a40948818cdf191a36dc4bb8e7d1f5235448208dc71c5e41548ea8a27271e3f9a87ac72720ea1c5c0589185216e49e445090f50662330c38c891319fa4aa468390110e562be4396841d13422e3472f852b254a249c97d927525163d1483e90750e4e4044395872d0e2e02c406289a1114243d4661891319fa4aa438c8b8d1cbe4a9449392fb24ea4a2c2958e7320120cc47778f69230a428460f929d15f202f40618d071e8a35448618a77243a42dc93c8aed23e541f66c3907d009a36140498e5d1a424bd4392831f010e102c64182c51c8e31947b48deb1912047486e939b21aa326464081d7206233ac12992411bb60edc8fd52f5a0ea1c9c55b89270e3214ac72f89a10e5a107419880b1225e2bb4739841f183e4bd4804929d275e35446808cd4a5eb1c9c83a8aed225e1c642958e5f13421cb47398c1f201235447a88a77081632647234cd599aa4c4a7a8d21d23e5430e83a8727156e42dc93c840b05a6430c5468aa122fe2bb47a850a18e4e41d43968717018a319407580c3017a030438c8b8d0a5610742ed87250816428423392f52186459c5c88bd104a642a465790f320ee3a546e692ed0ace3dda952d0750e4e1c5c19880b1254a014486891bf1aed2e3683a87270e2e0cc4058871b1cc64a9402890d11aef361c39280c119060b148d15011a0ea1c9c66187190e2e02c48c283312022024c6bb90750e4e1c642ed90b70a562e3439690750e4e2adc85b8b911fbe1c642958a8d114243d44898cfd25524ddc4d092f512c63ffc67a928b2336021c3928a7721a24c94739892715da2fc46a8929d144e410482f93a1225244da8cdc72720ea1c5c9bb92f51a42107c1f0841d04c22e4438c852b216e176c19880b12336086c06780c31dde361c7b4804d1c623a349988f1b22f5466e1a083e123363be40ec81e11ca12e366408b8d0e5a0d046f8872720ea0d04091852b216e37746e68d5d0d921b1c8ca8d4d23d23e043928cd71f961a4c81c8dd5229a12d49b34d5d868235726f8cdf108ce35726bbc71b00a2361c062872d20ea1c9c38d833101622f3c8688d771ddd4046393907519861c642ed871701624614198901118322f7c73b8d8b0e36426c06280bd018603b42959337219a1cb420e841f1dde4ddc7b490630d5a4cc435586b31c623de478091671966159c92c90311ad1357683a872115da473c6ae5137a26e4e4a746c52b21ba457c746932f056a40c492c8edea5eb1c649cd8d791a1f36b468750cd8e5a41d439387170162461485b8c810262048c19890cd266e3c8c661871920221c6c2958d8b018602f40628bdf1bba0f847778f691ce64bd41628e390e4a48c46595337a0ea1c9c661871920221c6c29587170162362c06180bd018a0cc45ef9185216e4cdc83a87270e2e02c46c580ed066230648c290b71bba102c20287251f96399466f8fad24f604c464082611a4248bc3965337a66e0d0439653378e5a3bbc7b48e73266e1c9c83a87190a56176c85b8b911c62459c89c908b0e494cde64090c302624e6c99b927a9c6341d439387191c62119c64990b70e2e42a408e8caf1d2a40cc6e6937920421c9466b8f28a1871c9c83a8717066202c485b90cd21863202661c72d0e4e41d466190a725ce102c39286930e2e0f340589185216e44bc65e9379183e1caa973c72720ea1c5c198904519864b9c604871b2736378439390750e2e0cc48228cc325ce02c48c290750e4e429c349939b216e44bc7e290ef0e563c8c7444de18e4a37846418f371cba3da425b90ef8e4e41d4092821d0e2e0cc40589089219e43348778c6920761cba973c72720ea429c38b80b1036e06d40df8e5d1c8e1c943498cbd219d330e39390750e2e41140589185216e45a47f687251986457c0db8deb1cba44bc6e0907522ca433c06492e699871c9c83a8ab70e2e26844b188a121ea34fc8b4872519863ffc9458cf514ee42dc0589185208a3fb49ac90d10e363b2c2f693bd0e4e41d4396871d083a258c868871b124e486c4d08cbb0bda17c42f9897721e24a7438b90b71fb608740588c9d036e01f40498f1923ca39446c58f6901da31948c38bd107ae4ccc8e453bda1e2354490e93bd25b244dc6709393147a49a2765d0750e4e1c5c822852b22d21c948688ecb20ea1c9c38b9367096e12d48b49045043a02c48c28331216e2e140db807d01263c64782920323ca39dc7b4914121c23f5c9bb909b1a513b2e72e9367096a12ac25480b1230a42dc7658fd11dee3c6c645921f240631f47c08ce519014d6639390750e2e02c48c29045066224547dd8c7926b241d439383cd024a0d2c0aa8f09209238b47379374a6b34d64393907522d21c9485b8717016246148228aed17221a4c4d08963114243d469f8cc31ffe4a2c53b841d24f20cc4202922121c24c5c9cb80930e36))) (q (q (ReplayFast.packedGroup 6 0x3cb48af8d031b5a4cc48ec915d241e31247de84df1a453cb69ba9074a01b1c9c83a8da31a42307c394872d262e45a438c8c831ed2345c16282c901620cc487a8e47009a4d841f390d1265a2e548d18bfd1d4e374c8069374a6c31c9c83a8ab701621cb460f89a11a2e4c5c4b1872922d2244c7ae8d3f21ea1c646418f691b464d84796928b1a0e3d149a3872720ea1ca498b91690e320c7c19880b121ea0f2c84c8f9b1c8e1c6c01685f10a5641749255347944e424c9a3872720ea1cb43948341183e320c16283e11b464c5c68b840b066202c47f1872720ea43d43968c1f19060b241628bcf0be21ca493383e101620cc498b804d1d5e492a7f1ce471bd63f8c5e390c50776353492a837f17fd4d1e57c8aed0e36249c2f8852b268e4a746d2924b22a24cf46478b8b22fe49e49894da3a0ea1c9c3968c1f262e1ca48b4871919060b1416490f50e5636d45e74c1f983e1cb43928da30e5632ec4938d170e524dec93390f50be2306c39687251b461cac87a8db526f5306e39687290e4a44bc38c8c1b1f5a33cc90a8c971fa133ce55b872720ea258c6798cb71e5a1cb438c89a125163d1448a8f5d0e5648ac82287291aea08741f093770e4a39241988fed2146011c0188bf71fd643c45d48d5122260aa4513826325de0c8c03e90e698371c9c83a872b0e3248ac092821d208a0f849bb83310162306c7f6804700623fac5d482a904c64bbc9df807d06123b8a6d1d075183e1c948978d170e521cb46908da30e4a1cb487a910d21a23a1a886c72720ea43d488685f11a42307c392912f1a2e1ca439687191f7641147308bd31bf6418c998913f22ba477c71b8e0525ca11cc6308d1a9bf71c9c83a8729225e348438c90451cc208740928c1b079a0cc46fd8f8f1cca457c8db908922f22f9466980311d59368e38d90d11b462ed438c904b1cc131866308725225e46142f092ff2101398683a8f23201a398472e537da0ea0d2c1a48f23225e1c649be807d1849307e392912f0e5a307c60490f50e361ca4396872b24ce4c9a68bc71d21ea302438d939b1a2d4c5e87a8c090e364e6c68b5179a0ea1ca438c91791e0a4c5a65dd0d1275943d6396871721ea08b438d8cbb0e524d9c8b78d0f0e4e41d438b833101624d9c64182c9058a1ca487a875d046242dc8af939b0e3a021c2058c991ba607541298edb0e4e41d420e87290e2e0cc48fe8ec917a20eec1e08ec49db7391c72e811d1db60eec76e4d0f9fa214ac93387190e56343c8b4516f8a663c6c7e853678e521c5c87a822d0e3632ec9b3916f0a5635cc78d8fd09ae71c5c87a822d0e364d9c65d872922de14ac6b9915f1fa135ce83a87270e2e43d49b384a9095612d4116871b19761ca48b7852b0e4a35cc90f908f191641fc6bc871d1a9212dc3ae91ad190e41d43938ab715da1c94724871721ea2684450822d124e2e2438d8cbb0e524d9c8b78e5f20364c6c6fa9275251636347a284a9095612d46b98d7912c632346a88a77151a4104894871d0a5612dc0ff91411fa241d43938725225e2a3438b90f5045a26844508963191a1c744938b890e36397c80d8df524ea4a2c53b8cbb216e350c972929d0c124d0451e8ee9243a2a549c992cf1fb24c1a643cc99190e323c77486092281487e83a8aed0e523e0490f91ce993341d439387170662326474e8c7d018647f26bccd790e4a429c957921e9ae71c5c87a822d0e3632ec394936722de35cc39287290e5635ac57d88a10e2e43d4116901b124e36345c4871b19764d9c8b78e5f263637d493a89a125163d1453b8aed12c632346a88f509a931c9c83a88a10e2e43d4116901b124e36345c4871b19761ca49b3916f1cbe4c6c6fa927513424a2c7a28a770e4a2bb485b8d491ae63fc438e8d51010649e46c3872720ea1c5c87a875d066202f46cf80c9238a2eac9b384ab197608b438d872922de14ac7e892e5191631f46b9871d22be39746a48725225a12a485b91d9211a0efc1dd8bcb215e374c9998f58a11b41d4393871721ea32ec116871b0e524d9c8b780c91ae61c743ae8331017a367c8e28bab095614ac7e892e5191631f408e90b7010649e48af8e5d1142406c4938d8d1712397c98d8df524ea26849458f450e4a423457c92f49b0f2bec7a8531b8e4e41d438b90f5045a1c6c65d872926ce45bc29584b5095612a419880b1208a0f3498d80bd0192361c8e2909b17563f4472e915f25ca322c7da9209195a342a98dd0750e4e3f448af939b1e364c6c6f290bd22823e0490f516f8e4e41d47dd916f0a663c6c7e8516fa0ea1c641e6872522de12d425584a9211e487c6458f81255e459438e875700fa031c7c24c25984a3a2438e5367a1ea1c5c116871b26ce17647fa53678e4e41d455b8717066202c439490f5197608b438d93670e320f34392916f1c5a1c9c83a87290e4a43d465d8717045a1c6c9b3871922de08c4114925b0e4e41d439490f519761c5c116871b26ce1c641e690450eba02c485b8309019a03240678e6b1b02055490c930123ca3b34821525ba25e3eec34983cd066202c46c083c1230a4864980925b1bfe1c7463c867f21124d247c092591baa0e948a34e2d9c5a361c84d8eab1c9244bc7dd86931142249c5c4901b13421c744b19049218e3ffc67a80c7144e4a2c8b290931f02438489e8ff123c214d48898c151a49) (ReplayFast.packedGroup 5 0x304785501d8e5a1ca4604871d237e320c38c871f21a2300c87a872b094e4072995d32b17fa4dda995c72720ea1c94995871d0816021c18f8dd31902354c83b920b05e24d9269fc72718121c74396872919061c6438f90d10e4a3d7460182c9265a0f9c69f915f1cae3c8c1a0872b1a4245ea69fc72720ea302438e872d19061c6438f90d10e52300c3928f5d05924cb48df8fcf1a2a44d402792011ed243d41f38d3f06821cac5fe8dd326e934fe3938c090e3a1cb464187190e3e43443948c030e4a3d74164932d07ce395a7aec72720ea2adc576872d19061c6438f90d10e4a0c7c604871d0e5246fc6018fcf18ca26844b189131eba34fc68b889f19fa3ffc9458cf51f36289c849840b083a021c87a83e71f0e35bc9b6825306563f748b3872720ea3f74604871d0e5a1ca48df8c830e321c7c8688725063e300c9b6832b1f0e3194205841d010e43d41f383411e3e0f141b4918724d6354c8af901d1b5a4c84257935c9e3f1c9c83a872d0e520d0409b8c830e321c7c604871d237e43443928c031f9e3f74690831f26da0cac78f80871ade3e1c632840b083a43d41f391951c4a42e40ae932d1bd63f947c18be11f8646ac6c283651a863c6c93f8e171a5a30348c38dd722ba3cfc0fb516795f2459c753932b204e1c9c83a8c830e321cb41f3871f21ea302438e90d10e4a021c394840b18063e1c8df8fdd063e31946b7936d0656459c7538253083a0d6c1aa8dcf183e374a813ce57265a3f0c7f28d431902409c878927f22a2366480b93129d4f41d4690871f18121c748af81b71b5a4cb47538f2306b63a149358fb32641459e39390751e3e302438e840b083a021c38f83c506be0da43c9918722ce49ac6a9821b22be37ac60687391b5a4c846428d3d0a5a4d746ac915d18963f527eec72720ea302438e872d0e5246fc64187190e3e4344392831f18064db419580871ade3e1c7e78c65081610741f3872b06823f7439390750e560d04604871d083a0f141af8369244637da7eed1951c4a05749968deb1fca2f848d5836524fe385c6068df69f873f0c38f4be1a0ea1c740438be11fb9488e8b3821b1819300e83a8c030e4d320e3968c0919061c943949223242a41d4393871f19061c9486892231f264eb4395872918121c748978d211cca39847a95215a25e4852641cc0922d21ca260fce17230d345e83a87270e5a0cc405890f50e52345c60f8c8305920b1498b8f6922d21c646d18d211c8e41d46d18d21183e1ca4396931722d21c6468b808721ea398c0da85f10a56176c8c98e2923be136426b8d2c9c8f391c8068c85009a4d841da90d122222e548d18bfd1ba6)) (q (ReplayFast.packedGroup 4 0x227c604892721ea320c9bb8e3b17124a34395871b134235ac57d8963170e3ffc67a90a3251631c46a88db50e323ff453b8aed1ea12e1e83a8b8701064792641c71f20ea30243968c830e324e6c38e91690e4a2e046b383491cba37ac782912f26f9359e6b391c7225f320c38c939b22d21c9438e90f51812345c89751c7a0ea1c9c641871927361cb420f8d6722be471c38e8125043a10741e68e9f1e0a40ac7fd9089219e40c47da83bf17b62f945cd8ca2a25f41d48978d2127a61c6c7c08e651a4a418c2588535176612e48ef4d679ace320c9cd87190e3a45a4392912f1b81359e83a8c090e3643d4641939b1ace1c6438e8125043a17c43968ea31f7e4e6c641871922d21c9487a84af1fd13efe7df902aa7374e6c87a8c090e3617c46d68e531f6e3d3c2578fd5264616947764e53a73643d4604871b0be2394c25884af23b24c8473d8c690b463472634cc691e95320e604871b1b6a43d2604d0750e4e302438e8c830e321cb41f3871f21ea43443928729237e10746018fcf18ca3d747b482c91a2a4cb4900804f1a7e0f14995872720ea302438e872d19061c6438f90d10e52300c3928f5d05924cb48df8fcf1a2a44d40278f69010e43d41f3915f0efe4074690830d1b5a45ec998915d237a3f046b09095199236446d081dd05fa) (q (ReplayFast.packedGroup 2 0x1cac604871b20ea1c7438f90f50e5a499c99350758e5a41d4641872b18121c6c68b87250e3e499c87a85f11fa24d7c78e87189a2f345c8af8c090e3e320c395871b24ce43d42f88fd09a2f302438f8c830e561c6c93390f50be2345c6f384a71e19345e604871f19061cac38d926721ea4c9c83a871f1a2e) (ReplayFast.packedGroup 0 0x39187291906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400041004804000000000002000000008000000004004000480000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400041004804000000000002000000008000000004004000480000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400041004804000000000002000000008000000004004000480000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [55, 58, 74, 86, 123, 157, 206, 215, 218, 228, 234, 250] 0x400041004804000000000002000000008000000004004000480000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j9.mp hpred)

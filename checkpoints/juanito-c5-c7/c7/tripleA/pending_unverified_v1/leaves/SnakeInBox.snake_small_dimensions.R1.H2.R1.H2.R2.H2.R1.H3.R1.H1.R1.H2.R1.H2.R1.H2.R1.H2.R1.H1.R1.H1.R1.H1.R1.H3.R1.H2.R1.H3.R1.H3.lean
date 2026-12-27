import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xcad8e240)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x12223c0880f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf6de625a)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1a625c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xe0dba24c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb355f2bc)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10ae0e41a)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1922a44c889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xd65a5348)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19231444885)) (.fork (leaf 0x15a2a452885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1308b0)) (leaf 0x1c237c6c861)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x4e01c)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12a8a4)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbdd742e6)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x11562326a)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 28 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3105209411822042804) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xd1d9c244)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x19231c24847)) (.fork (leaf 0x1141a1) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xfb5ef3dc)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe65c5388)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xb85692d0)) (.fork (leaf 0x1de2bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x10fe18268)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x110a1f)) (.fork (leaf 0x15a2344280d) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdc5b1360)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x106e06262)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13a26c4988b) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf15db3b4)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xc3d8023c)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x11c63126e)) (leaf 0x3dc3f8778ea1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 27 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 24 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 5 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 7 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x10f1f5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca12422805) (leaf 0xce595242)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc21741081d)) (.fork (leaf 0x1422744c821) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xf8dea3d2)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13a25449885) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb5d642c6)) (.fork (leaf 0x1d62b45582b) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x10d613266)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19a23445885) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12581a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1ca2b452885) (leaf 0x150870))) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x1318b2)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x64048)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12b826)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x118e2a26c)) (leaf 0x1e23bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 20 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 29 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1181f7)) (.fork (leaf 0x14e25c47887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd3da0246)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23643c859)) (.fork (leaf 0x1c62ac51883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12f8ae)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x13e2644b817) (leaf 0x142854))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1298a2)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xbb56f238)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x11361f26a)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023f45e87d)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdedb624c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x119802)) (.fork (leaf 0x15229c52889) (leaf 0x154878))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x108e0a412)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11221404805)) (.fork (leaf 0x17626c4581b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf45e1258)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x11ee36270)) (leaf 0x400788ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 10 2 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 3 2 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 13 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 31 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x121892)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x3a06c0a813)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xf7de83ce)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xe1dbc24e)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (.fork (leaf 0x15a2ac5188b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10c611266)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x19623c4688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd85a9248)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1422744c895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x102dfe260)) (leaf 0x1c23746c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x5d03a)) (.fork (leaf 0x1b22844c895) (leaf 0x144858))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xed5d3254)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbed7623a)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x116e2626c)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 20 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 14 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 26 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 2 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(inc h 29 3 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x11e22443883) (leaf 0x127e48276))) (.fork (.fork (leaf 0xce12423807) (leaf 0xd2d9e244)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc21742884d)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xfc5f13e0)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e2644b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe75c738c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba56d2d8)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x111e1c268)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x11318d) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdd5b3364)) (leaf 0x1b2324638c5))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x2023f4788ed)) (.fork (leaf 0x1ce2a453827) (leaf 0x153876))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x132834)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1201c02803)) (.fork (leaf 0x1762744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12c828)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0xc4d82302)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x11de34270)) (leaf 0x1e23bc768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 21 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 2 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 31 3 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x14624c42883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x122894)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf21d41c835)) (.fork (leaf 0x1c230450899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xfa5ed25c)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a2644a815) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe55c3250)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11b886)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10e615266)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x15a27446885) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdb5af35c)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x105e04262)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x7c078)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d93b0)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xc1d7c23c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x11a62d26e)) (leaf 0x1e23bc6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 21 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 2 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 5 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 30 3 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1f23d474879)) (.fork (leaf 0x15226444885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd55a3344)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf21d434865)) (.fork (leaf 0x15229451885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xff5f725e)) (leaf 0x1121df)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023e4788c1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xea5cd252)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbc571238)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x11462126a)) (leaf 0x1fa3c4768ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3745e87d)) (.fork (leaf 0x1a625c4a893) (leaf 0x132e5e4ba))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb155b2b4)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x109e0c416)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x11e21c07807)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xf55e3258)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x120890)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x11fe38270)) (leaf 0x400788ee1d83a058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 22 5 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 28 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 25 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 31 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcbd90240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x15e23c1780f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf75e73cc)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1a626c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x109151) (leaf 0x12781e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11a884)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x1338b6)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xd75a7248)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19a31446885)) (.fork (leaf 0x15a2a452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x101dfc260)) (leaf 0x1c237c68861)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5a034)) (.fork (leaf 0x1b22844c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xecdd2254)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d88a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x13683c)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 20 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 11 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3105209411021441004) (leaf 0x13b846))) (.fork (.fork (leaf 0xae12423807) (leaf 0xd259d244)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf21a42c849)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfbdf03de)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe6dc638a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb956b2d4)) (.fork (leaf 0x1e22c4578a9) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x110e1a268)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x15a2744680d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdcdb2362)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x107607262)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf1ddc3b6)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xc458123c)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 5 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xcf597242)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c628c31823)) (.fork (leaf 0x1822844c891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x12e82c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x128820)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb6d662ca)) (.fork (leaf 0x1762ac5182b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x10de14266)) (leaf 0x1e23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xdadae24a)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1ca2d452885) (leaf 0x1736df5bc))) (.fork (.fork (leaf 0x10a169) (leaf 0x105603262)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x73)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xefdd8256)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11e80c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1378be)) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 24 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 18 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f23dc74879)) (.fork (leaf 0x13222443885) (leaf 0x12964b494))) (.fork (.fork (leaf 0xd214424845) (leaf 0xd4da2246)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea19431825) (leaf 0xfe5f525e)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ae2644b887) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe95cb252)) (leaf 0x3a0380688ce19832048050))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xbbd70238)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1a22844888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xb0559232)) (.fork (leaf 0x1622a453889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x10960b414)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x5a09406805)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf4de2258)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x11f637270)) (leaf 0x400788ee1d834058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 3 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 31 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcd593242)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e899) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xc217428821) (leaf 0xf85e93d0)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x13225449885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb4d622c2)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x10ce12266)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x19623c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd95ab248)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3745e89d)) (.fork (leaf 0x1ca2a452885) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x103e00260)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x43)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xee5d5254)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbfd7823a)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x117e2826c)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 20 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 7 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 4 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1141f7)) (.fork (leaf 0x12e23c43883) (leaf 0x128649490))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x123816)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xfcdf23e2)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe7dc838e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11c888)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1358ba)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x2023f4768bd)) (.fork (leaf 0x13e23c4580f) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12689c)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x108609264)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x10a20c02803)) (.fork (leaf 0x17626c4981b) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf3de0258)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xc6585308)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x11e635270)) (leaf 0x1e23bc748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 21 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 31 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14621441803) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd0d9a244)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x14b866))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xfadee3da)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1aa2644a885) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe5dc4386)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb7d68236)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1348b8)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a2344280d) (leaf 0x12ee5627a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdbdb035e)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x15229c51827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x106605262)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf0dda3b2)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x11b62f26e)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 21 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 15 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 36 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 30 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1922a444885) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xd5da4346)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x13225444885)) (.fork (leaf 0x16a29451885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1005f925e)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x42004)) (.fork (leaf 0x1ae2644b817) (leaf 0x143856))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xeb5cf252)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbcd722e2)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x114e2226a)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe05b924c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb255d2b8)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1558fa))) (.fork (.fork (leaf 0x10616d) (leaf 0x10a60d418)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12d82a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc9d8c240)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x139842)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 22 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 28 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 25 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0xfe1ec3785f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xf75e725a)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xe0dba372)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11a804)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15687c))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x133836)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x15226444809) (leaf 0x12b64f278))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a25446885)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1015fb260)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xec5d1254)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11d80a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x115623444)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 20 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 17 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 28 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3105209411821441004) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd1d9c336)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc216428849)) (.fork (leaf 0x1c629c528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xfbdf025c)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1aa2744a885) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xe6dc6250)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x110619268)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdcdb224a)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1e23a4688c9)) (.fork (leaf 0x16e2a453887) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x106e0640a)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x790da1ac35061092)) (.fork (leaf 0x13a26c4981b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf1ddc256)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x138840)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 27 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 24 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 31 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1141f5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x124e42482))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xced96242)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xf95eb3d4)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13a2644a885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba15429815) (leaf 0xe45c124e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb65652c8)) (.fork (leaf 0x1762ac5188b) (leaf 0x158880))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x10d613424)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19a2744688b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12589a)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x15a29442825) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x104169) (leaf 0x104e02262)) (leaf 0x1c236468861)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x6604c)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b8a6)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xc157b2f4)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13783e)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 20 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 24 2 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x18e25c47887) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1921a424847) (leaf 0xd45a1246)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xfddf425e)) (leaf 0x3bc3f86f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e2644b887) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe8dca252)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xbb56f2dc)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x11361f43c)) (leaf 0x1fa3c4768e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1422444788d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdedb636a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x119882)) (.fork (leaf 0x1d22a4538a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10960b264)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3a05406805)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf45e13c0)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x11ee3646a)) (leaf 0x400788ee1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 100] (by decide)),(inc h 10 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 22 2 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 3 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 28 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 19 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 31 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xccd92242)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1a624c29813)) (.fork (leaf 0x1c22844f899) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xf85e925a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe25bd24e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb45612c0)) (.fork (leaf 0x15a2ac5182b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x10c611420)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15623c45883) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xd8daa248)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c236450899)) (.fork (leaf 0x16a2a452825) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1035ff260)) (leaf 0x1c23746c861)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x60040)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xeddd4254)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbf57723a)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x11762726c)) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 8 2 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 20 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x112a23)) (.fork (leaf 0x12e23c44887) (leaf 0x128649276))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c62cc538a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfcdf225c)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023fc788c1)) (.fork (leaf 0x13225c49817) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe7dc8250)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11c808)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13583a)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x13e2444780f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12681c)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e29c51827) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1328b4)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2a04c02803)) (.fork (leaf 0x1b62744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf35df258)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0xc5d84306)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x104a07) (leaf 0x11de34466)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 21 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 6 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 31 3 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1fe3e47b877)) (.fork (leaf 0x12621441803) (leaf 0x125e44486))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd0599244)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf21dc1c837)) (.fork (leaf 0x1822844c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xfadee25c)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16a2644a885) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe5dc4250)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb7567236)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x10e615428)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19a27446885) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdbdb024a)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x15229c51887) (leaf 0x151872))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x105e04406)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7f07e)) (.fork (leaf 0x13e2744d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf0dda256)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xc257d23c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x11ae2e26e)) (leaf 0x1e23bc5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 21 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 5 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 30 4 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1f23d46c879)) (.fork (leaf 0x19226444885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xd5da4246)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x15a29451885) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xffdf825e)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023e4708c1)) (.fork (leaf 0x16e2644b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeadce252)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbc5712e0)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x114621440)) (leaf 0x1fa3c47686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1a626c4a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x15587a))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x10a60d264)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x11e22c0780b)) (.fork (leaf 0x17a2744a88d) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf5de4258)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xc958b240)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x11fe3846e)) (leaf 0x400788ee1d83a068070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 28 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 7 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(prev h 31 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23d45a875)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13424845) (leaf 0x121812)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x19e23c2780f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf7de825a)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1a62cc49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12789e)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb3d60234)) (.fork (leaf 0x15e2b45582b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x10be10266)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x13623c4688b) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xd7da8248)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23244c889)) (.fork (leaf 0x16a2a452885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1025fd260)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xecdd23a2)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe57523a)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x11662526c)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 20 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 26 2 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 17 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 4 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 29 2 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xd259d338)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xfc5f125c)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13225c49887) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe75c7250)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb9d6c2d6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x11161b268)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdd5b324a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e4788e9)) (.fork (leaf 0x16e2a453827) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10760740c)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13a26c4581b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf25dd3b8)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0xc4581300)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x11d633270)) (leaf 0x1e23bc768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 21 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 2 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 27 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 24 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 2 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x125643484))) (.fork (.fork (leaf 0xca13422805) (leaf 0x122814)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844c891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12e8ac)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1288a0)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11b806)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x10de14426)) (leaf 0x1e23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a24446885) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdb5af24a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x105603404)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf3)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf05d9256)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11e88c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x119e2c26e)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 24 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 30 2 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1f23d4748d9)) (.fork (leaf 0x15226444887) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xd4da2342)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d638c35863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfedf625e)) (leaf 0x10d1df)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023e4788e1)) (.fork (leaf 0x13225c43817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe9dcc252)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbbd702de)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x113e2043e)) (leaf 0x1fa3c4768cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x1a22c44888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdf5b736c)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1d22a453889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x109e0c264)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x9a11406805)) (.fork (leaf 0x1422744d88d) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf4de23c2)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x120810)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x11f63746c)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(prev h 10 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 28 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 19 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(prev h 31 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x124641274))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xcdd94242)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xf8dea25a)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe35bf24e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb55632c4)) (.fork (leaf 0x1d62b45588b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x10ce12422)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13a23445885) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd9dac248)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b452825) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x131832)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xeedd63aa)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc057923a)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11862926c)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 17 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 4 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 29 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1161f7)) (.fork (leaf 0x14e23c43883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x123896)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c62cc558a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12f82e)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x129822)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xbad6e238)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x112e1e26a)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e23c4580f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xde5b524c)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1622a4538a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x108e0a264)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x9211404805)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de03be)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xc6d8630a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x11e635468)) (leaf 0x1e23bc688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 3 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 28 2 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 13 2 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(prev h 31 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18a2944a885) (leaf 0x126645488))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd159b244)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xa213424845)) (.fork (leaf 0x10e1a1) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xfb5ef25c)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x13225442815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe65c5250)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb8569236)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x10f617268)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b446885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdc5b124a)) (leaf 0x38c3986b0ce19031c61086))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023f4608bd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x106605408)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf15db256)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc357f2fc)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x11be3026e)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 21 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 27 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 24 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15226448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd65a5246)) (leaf 0x2023045e841))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15229444885)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130830)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4c018)) (.fork (leaf 0x1422644b895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12a824)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0x114e22442)) (leaf 0x1e23b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1a626c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe05b9370)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x10ae0e264)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xda1341680d)) (.fork (leaf 0x17a2744681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12d8aa)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xca58d240)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x120e3a272)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 10 7 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(prev h 28 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 32 2 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x285c50c80af09ea23027abca5314a22a5c54a89d513ae02c427b88c09eb736b47ad8a929b5b2a147918a869eb73d6c7aa8f5915022a0c5358a6d1b5a288451e8f4f14c63d4e528890f14a53d3e5218a4c9b5b29b45358a17121a28627accf551eb2289a7aacf551b5e28427aacf551e4228027aacf511eaa27c27adcf4d1eb53d467a68f5113bd3d367a68f4b13953d367a68e611e9226d44db89ab135a26744c4898311e226127adcf5b1ea23d547ac8daf1e4229a45218a4d14ce294c52889df13e228045088a27147a28845118a171432283c4ff89ef13ba27544eb80b309f223027accf591b5e284a7accf591e42280a7accf551eb227ca7aacf511eaa278a7a8cf511e9627327a8cf4d1ea226ea7a6ce611e9a267a730c9971e3a26627adcf5b1486293a7adcf5b1eaa3d646d78f211e963d3451f8a41145a28bc73089cd13c627cc5018a13144a289c50c8a11140227c44ef89cb1b5a267c4da89ad098222fa6d6c9971b5a2662730cf511e9a26e44dd89ad133e39844cc4f5b9eb636bc7908f591eaa3d2c7a88f4d1e9228a45158a171426280c4f989e113c627544e689b9137626ac4d08021130626227aacf4b1eaa273a7a5c9c31e3e27127adcdaf1eb628526d7ca071e5228227adcf211eb62812790c9f71e4227e27adcf591eb627d27accf591eaa27944f389d5139e270c6d789c49eb73d6c7ac89e89eb73d6c7a589d29eb73d6c7a789c09eb73d6c7a989a89eb73d6c7ab89949eb7368c6d089809eb33d2c7aa89d09e973d3c7a589be9e9f3d4c7a789a69ea73d5c7a989929eaf36846cf897e9eab3d2c7a889bc9e973d3c7a589a49e9f3d4c7a789909ea7367c6ce897c9ea33d2c7a689a29e973d3c7a5898e9e9f36746cd897a9e9b3d2c7a4898c9e97366c6cc89789e9336646cb89769e8b3d146af4f479aba3d1646a8d5a9e733ce46044f439e72301a7a0cf3918093cfe79c8c029e7b3ce46004f3b97fe3ce64668bfc9e6f002449b800a9e6b002449a800a9e670024499800a9e63001449780069e5f001449680069e5b001449580069e57002448a800a9e53001448580069e4f000448380029e4b000448280029e47000448180029e43000448080029e3f000447d80029e3b000447c80029e37235c46788e69e33235446688e49e2f233c46b88e29e2b233446a88e09e271ea40054f118f4e002a787c7a500153c363d1800a9e171e840054f098f3e002a783c79d00153c163cd800a9e071de40054f018eee002a77fc77500153bf63b9800a9df71dc40054ef98ede002a77bc76b00153bd63b4800a9de71d9c0054ef18eca002a777c76300153bb6005876100113bae005875f00113ba6005875d00113b9e005875b00113b96005875900113b8e38180069dc31c040034edf8dfe001a76ec6fd000d3b6e37d80069db31be40034ed78dee001a76ac6d9000d3b4e36b80069da31b540034ecf8da6001a766c6d1000d3b2e36780069d931b2c0034ec78d92001a762c6c7000d3b0e36280069d83001c36180049d7f001c36080049d7b001c35f80049d77001c35e80049d73001c35d80049d6f001c35c80049d6b1a6c0014eb38d32000a758c69700053abe2d080029d5b167c0014eab8b3a000a754c53300153a9e298800a9d4b14bc0054ea38a5a002a750c52b00153a7e294800a9d3b149c0054e9b8a4a002a74cc52300153a5e28380029d2b14140014e938a06000a748c487000d3a3e24280069d1b120c0034e8b8902001a744c47f000d3a1e23e80069d0b11ec0034e8388f2001a740c477000539fe23a80029cfb11cc0014e7b800611c40004e79800611bc0004e77800611b40004e75800611ac0004e73889a000a738c44b000539be22480029cdb111c0014e6b888a000a734c4330005399e21880029ccb10bc0014e63885a000a730c42b0005397e21480029cbb0da40044e5b86ce002272cc3650011395e1b180089cab0d840044e5386be0022728c35d0011393e1ad80089c9b0d640044e4b86ae0022724c3490011391e1a380089c8b0d140044e4386860022720c341001138fe19f80089c7b0cf40044e3b8676002271cc339001138de19a80089c6b0ccc0044e3386620022718c32f001138be19680089c5b0cac0044e2b80120ca40054e2980120c9c0054e2780120c940054e2580120c8c0054e2385a20012710c2cf0009387e16680049c3b0b2c0024e1b8592001270cc2c70009385e16280049c2b0b0c0024e13855a0012708c2ab0009383e15480049c1b0a9c0024e0b854a0012704c2a30009381e15080049c0b0a7c0024e03853a0012700c29b000937fe14b80049bfb0a540024dfb852600126fcc291000937de002828f000d37d6002828d000d37ce002828b000d37c60028289000d37be0028287000d37b613980009bd709c40004de984de00026f3c26d0001379613580009bc705340004de1829600026efc1490001377607880089bb703bc0044dd981da00226ebc0eb0011375607480089ba7039c0044dd181ca00226e7c0e30011373607080089b97032c0004dc9819200026e3c0750009371603980049b8701c40024dc180de00126dfc06d000936f603580049b7701a40024db980ce00026dbc00100ca000a6dac051000136ce02780009b6301340004daf809600026d6c03f000136ae01e80009b5300ec0004da78072) (ReplayFast.packedGroup 6 0x236286fc8bd1b7a370c01750dd818a230286dc4d9117d4366357827b11a13e2e6de8dc31f1622fa86bcdfb1c3236f478a50d5907a2362869c7930f22234415a88d8a1a3429484d8ff0a19b0bdc18c90cd219f1aac46950cd84fe0c62865c197118d43261e88939079d431e3cb8791218b0f3c46c4dbb918e36fc6dd8196a187071446450c18d52234a85fc0fb01fe22f485ec4390af142ee46d88a7103242e631088969faf0e447eb88d8a16f230c46080bf035a050a85ac8d304f242ce104825ea163234c130892904c942be46c878f107942b605d88c0a157075c0e581d911b623244268896a153236c42686191142225a853c23f11a142963e687c71e35428e3ee87df1e3542860e88200a02f156480b509f8c8e108284ec1d103fd426e3e887cb1e3542662da88c8a12f23644518f7a9ef323644528f78a117422c6615095a1163302844d0891a41424e8448d22a123422c662508fa116331a846d0891a49422e65e8f2f197d422668e8f351a3d421e17882d5063942160eb88c703ae07440ed88c90b6a17c2828d05119b5420e8288cd8a103414466e507fa0a2337a83ecced05fe33ba83dc2df053141e6401880520ef060c46250759e660cda839ce231e2941c635387b720df16b43f8506d8336231a835cf2d071a0a62834c8c5071e060a833c6b30d5a419612388d0a0c70edc0b5506189d202a4464505f848a234282ec24311a13e4e46488c70b863e4a82dc5670216231a82cc11b06e2050282bc8c3028e06cc7c750558e121c4478b5053918a067c0ab8f8ea0a333547988cd6a09f10e429c8582a09b0e5c825c80d118941262d6877f0fe13fbe2ca8feea08f0d3419b50459186392c72b8144a087230c7268e5b0289394e2078e530825410630485ff030e055c464503f9086236281ec7f30fe23bec7828f1aa0771c3438e8f16a073200438d86cca06f3b5425c8ed3118e075c81ac89511b540ce30088c4a0633d9424d8495017640be02b88bca05b21044b7883ca04b3ccc3da9024a033236c4488edd112d3f8e0e881cb03a63f8c3c290189c87390c78c501d8c26182480e5019a032036430988c0a033236c4638819113a200c4228847126222fc376901910962254309872f1dae230418e82e70f6621ea815c45b0d1940a637286dd1e2d409e14087b30fe1409632a876c9fc7074c0e581d10f22236c46388191fc622748128f1b10921f1c44b502591b61f3446388db1032227440188471122225c76e9019117d408e06d85111181408618e89290631407e7698f16a03b230406c81faa0371c9478b5019918e1ba43708f170b7212a42f850178aca3c6a80ac8db10f61cf444a501390962252808c7830f163c6a807c5890b1e3c6a806c8211036231c1d988daa0171e5435687f0a01311042bc50078a8614d478d500585ca0c6a801c8c3020604fa800c3dd10ba236a7ffc8c3028a3ff608a8ffb82363c627fcc8c3016606b40a34ff791821c6438980bf1feb01844694ff38f5a215443d4ff1882a236a7f7c597022e3c6c79a8f189fdb0ae41598f149fd71f343bd87f89fd3061c4624fe78936133a7f2c41311b53f8e46385590b6e17ca7f0c3790f7e230a7efc8b91fbb03644654fdb91b2210c4b388409fb309244684fd7900e0e7c4624fd59b2a3692793cf27192d3f4e7938c949fa33c9c6494fcf9e4e32427e6cf27191d3d3e7a78b3c9f973d3c59d4fc99e9e2ce27e3cf4f166d3f167a78b349f873d3c5994f5b9eb62b3a7abcf5715753f067ab8ab89f7f3d5c55b4fbd9eae2ad27ddcf57156536b66d68a909f7336b45474fb79b5a2a327dacdad15153ece6d68a889eb33d6453f4fb19eb229f27aacf5514c13ebe7aa8a5e9ea33d4451b4fad9ea228d27b3cf6714393eae7b38a1a9b5f36bc5064fa99b5e282a790cf2113f93e9e79089fa9e9b3d344f64f619ec2276a7d2cf6113b13d2e7a589c89f473d2c4e34e619cc226727d0ce6113353d267a4898a9f3f3d244c44f9d9b2e25d27cdc8d710513e6646b880e9f2f233c32f4f95919e19727c9c8d502d13e4646680189f1f062c4624f8d917a00b4474802e9f1710e42218f89806e22f27c3c3a5118d3e060cc88c69d573abc75587f90f661eb47c04f85839606627c1c78b10893e062ab85611e353dfe7b2807d099e10ec45e4f7d91b2200c41e4f7b91b23de640c883e9eef07fc4654f75862e380418d4f738aba15a478d4f7191a2082413c823e9edf234435486b311a6082411f4f6d834622fc46c86ed1ed71e4441e4f698d521ef43f84f63900620140c34f2799163c9c6464f4f965e3c945984f599eaa29947ac8f4e9eab3d447aa8f629eb33d547ac8a3c9ea33d9c7a88a1e9eab3d447aa8a229ecf285c50c8f659eca230424c88be9ecb020445e849f117d3d8e51c8a4314953d467a88daf141d3d467a88f2113fd3d467a68f5113dd3d367b08f4d13b93d864ea89d71ebb3d74460845d08ca22f402f88c29ebb016c03188bd08c2230a7adcf571eb62af27abcaaf1e562ac27adcf5b1eb23d545558a9714863d5c5268a3b147a28bc5108a19097e22fa7abcdad1eb63d347a88f211eaa36bc5558a43155a2a447af8a7d14c63d5c4ee89ef1eba27fc5078a229ebf2a5c54a8a6b122629b27aecf4d1ea23c846d78a97152a298c5328a5114a6292c51c8f5713ba27bc4ff8a0f143e)) (q (ReplayFast.packedGroup 6 0xb0490886131181484646283f101b20c5c18e921b10ea484290ec2810ff625448aa521ba0621844461521184f2234c3db8e1d0502036446283ed07de24ec1f89213118621c430486130c0223241ed88db242222f490d8547241b16dc2eb521b9186234c46c921b03fa42dc7ae868d0caa429490687fb0f2e0f5290dc5b3229248663f892178f124292908c0572421485646d83db1191484e30888c4a423036446c80bf215a36f403f8f15223e382c46d83d5113e0d3c3f886110c1218042d981fd216e2322907c6db20a943868708401113148361ff88db23de45d2905c8c70b8212a42f85209a0d2373c7f450f58d52234c02c90f4a40f01e478a51ff87fe236c87091ef112943d635490f50412234a8fbc87123ed48062a690249bb703dc0a08ddb006547de43b88d905820fb41e6834f07a224ec1f891f711b6438490091ff1186169c3f890cf22d2036430a88c0a3ff0fb41f888d905820f441e6834f23ee236c1a5834d1276438490091fea40b234c02e90b4a407152429b90a4a3ff0fc48ff91fd01b22302900c8db0ea61d043f8889523de47d28ffc3ed0c26181c46288c907c23c648f9c15d23e547f618b82810fe216cc31c81faa3f33d94309849323f147ee07d88bca3f322f483480fb118947de1ff83fd23ea1fc43a990cf063d47d62d985ad040147ce07a911aa3e3109445e51ef83b218b446351ed8b4e1fc28f5c8c71e36405c2e285f2a3d3151429f9076a3cf385c71180c2a3cb230404b80790179478e45e802d11d600ca8f0c8bf09a613447b29023129242b27eec8b51fb9477e45f850f099e441c7d8c49722893d6645f84cf09b21b843748e891e2d3e7e0508f149e9310e445f4f5f82ae058446388191e97405c2f94f61a23e236a6d6ca4314913d6e7ad8f579eae36b47a88f671b5e3c847a68f611e9639844d889ad1356110c45f4dad9b5a3d545218a489b5b36b45548fb9154e3d7c53c4e619cc23d247ce897312e23e7c4c188ed130936b66d68f591f5e294c5288fb114d6243c53651dda3ba230c5a085a9167d477659f91331681476e8ed88c923ba232c5ea81d317a5476e8ed88db17aa189c5e951dd97aa44345e951db97aa44245e951d999623cb465951d7a3ae230467182e919c1475e671872319c147566898f331a29474e69487971a4d47466988f371a6541366bd8d7d209a473e42c88c8a09b35f48768d7aa39b35848e688d9209a358a8e6cd61100a358a8d2cd691ad646948d5d0e111b546968d291ab11b1472e0ab8186a39305740c251c7891a3c5a6fcc8c1017e02ec484831706363dd46fc8e1f1e29471601988f30061470e80688191fc947066058649181946fe4018842a2bf37dc6fa8df122bd46f607d8140a377231c7068e0b032946e646580df03f945e68bc81fca36f0f5448d83cca36b17c446351b3a28a22fa8d8c1fd119546be7988f16a35b16ec0b388c6a35735a41d38d6aa35336346c751a781be144c46551a59ad240346b551a3838e23228d0cdc51e29450e26988be9d1722f421384d31d16450a8cfc22911b9433e13f90cea29344cc8a487f4a33b1fd48cdc9510ff546661b98f18a32f01e40608dc50309465609881812159464e3c887f8a2ef45dc46d5191918603ec02b8146a31f28b425d8a2ea31b3ca478b518b828e23fc0a25189810a0a628c3cad10ace2b4a8c2c56311bd449646191250289460e3cb87f8a303234c34889610d1d45fe16b82e11e2945f621088bca2f73d9403e88bf117a12cc21a84d2a2f307440e581d311b6231c8bbc81922d545d646d90e122d545ce0d1879111b145c612088ef1fb145be7a58f60a2db057c0c251379182015c89b516b912e236a8b4c2bd062d40e63299038a2cf10e42105165981619646065163984a309c110822d11b9458646088c9222e457c1f181c0a2bf230488b8f1500f203028aec2e705d2255c43d515ba2ae0b5416f911f1e2a45661588318a2af0c6c18b82b7223d45568a487f4a26344c489651539c0e432a8a8c8c902be025c0e4514f9192445c78a815f0381453603c8083223d452e46090ad017e020c88b5149850243c446851479e624516254914389723c5a8a0c3e71e2944fe40c889aa27b1fec4a887f4a2773d74030912ca273016489bc07d215944d615882b7222d44ce0aa85af119544c646989450d2944be46d889312b22262896c69111a544ae856912980fa22f2883c4d1117d44368869106a24f234c13188f704d1449646188f50285448e30c86211192055c4635121810a01ec88fc2f105ee3c5288ec5f3118d446e0c488c4a23311043cc8578a22f025c04e8f14a22b1ef435487f4a22723240e18dc5038d444646281570311443e33d868511bd44360ef861b1191442e28682e7215944260ed81e11196441e31188c6a20b018405d51038dbe1b9c78b51018de61bc41e750ff919603640fd50fd85a60bc418f50fb814a418478a50f9917a109c4a08422a1c3438441388c6a1ef230402c80bca1eb1aa435990f384be234a878c7f912c61fd27fbc7171fed43be0878f18a18322fc22086f1099d3f867f0837721821fc284cd099118d42e646d8827214a42e2876c84f07d2236a875c8d90f22403442250e98422085c46888d30f2641c2873c26111a53fee7fd81c6a1bf437c4778f88a1cb43841d290e3908a2362870d00d075e) (ReplayFast.packedGroup 6 0x44ae231912aa3fb12548fe50f583a243d292ac7b924a94d1622088bea0733cb481c50a1a142232a823cf33208d41ee796907aa0b341644614f6f8d5a3dba9a1cf65010d4d063cb8350a67f3d7423351c5a38a22f28dbd1b711b1479e8f388c0a1c3213c87050c9a192236299ed09d1195394e72988daa6773c7402053399e6e0daa99bc1c911914cd60e188c8a6673cac0795331832a231a997c40f11b54cb62cd88c2a657190446553298bf62322993c26511a54c960a088c2a64709044685321879a236298fc89111b54c7644788daa63700cc45e5319805e22f298bc5ed118d4c5641f88d8a627175c46253118bea231a987c5f3118d4c362f788c6a6173cc438253098d1e234a983cf370f554c167948488a60719d446853019e46033297fcf2f055d4bf620888daa5f7070446452f9882e236a97bc69311a54bd634a88d2a5e73ccc3b652f1830a23127cdd00d1f354bbe0a288c2a5db051c46152eb827e230a974c20111954b9e1ea88d8a5cb0f4c46c502da05a2362971c84111b14b860fd88caa5bf07fc46552dd8a02230296dc42711794b6605f88c0a5af133c45f52d589ae22fa969c0c111814b4613188d2a59f3cb414c52cd84d2234a965c26711a54b2605e88c0a58f135445f52c5806a22f2961c02d11794b0633988d0a57f19dc468521b8ce22342787cf0f24353fbe0908feea57b056c2e188c6a57703ec09f52b9918648a409f811b022a38cc78c52b78f0a438a732c68d11a5400687690011191397e72f8e650afd485e45487f1242e1fd295acf2d0d994ace0e581d71192213446d52b18fa61f5446f52af8d5a1e4c3f852ad91b20e948f5521b9dfa486a8d5d0170b01403680691aa9e4b3c940a74e619cc226ca955ce61136147768ee8b42a55347745a252a7a3ba2d1a952cb9d17414a8e5ce8ba2a5432e745cf529f978a2f2294ecbc517954a6e5e28bc6a3b7476c5ec5299a3b62f6a94bd1db17ad47668ec8cb6a52b476465a51d7a3ae339a949d1d719c947568ea8d16a523475468c51d3a3a634aa947d1d31a5947468e88d34a51b474469b51cda39a35928d2d1a51ad941368268d7ea51747745a45289a3ba2d2a943cb9d17494a165ce8ba6a5072e745d45281978a2f3293fcbc5179d49f65e28bd0a4f7476c5ee5279a3b62f7a93bd1d9197149d68ec8cbaa4e7475c6745271a3ae33aa937d1d51a3549b68e98d2ea4d7474469c5269a3ba2d32933d1db17c149968268d809eaf3d5c5665263a39a359a930d1a51add3d6e7ad8ae6a4bf22e48c9525d8b22162c78d525ba2d60bfc44d500d874e403446c525986fe0e0c78c525791861eec3db8ff50281495646187bb0f6e3fd409f5253918601841bb813ea4a3445c0e24fd79fae0e3c41e524f91820b6c04e80c0a49b23140c190691fae20f2925c8c5118218342ff88c32322232407d8057030a06cc06252498b661fc2801c5470a7e22f446180572005491e46288750bad491646280831fd147ae1e888d8a463155429e8f1aa48715ec74c8578a34f1bcc45f522d8f7216ac3f851f787e247dc91688c1234e490c89988ad0f2248c437688bea4630afc06c8317050209e490887f0a48747dc92191f7115a48c491688c107e20afc06c831723d609e490852438dda22fa8f5c0d921fe0c5c140906f8f2241ba918d231234e48b446091f712760fc40d1819d117e231c37686e90dea1b8406c8317063a0a0413c88ad22e6234c3db9241243a1fc42d681fd080e236c8f787cd0f8e206487188950ffe1cbc8f58f16a48344cc3c887f0a47f1e4491ec5ad0af1488e89987910af148c68d3922d118247dc1f888c510ee21c4304860111923f8c91888bea3f3206487152318dda1bd406c81fd03fe1e4491851a7917e230c91688c123ee0fb449d83f10dda1bd406c8317063a22b41408e1d234e47e4308860d0c0a07fc4648407035243d48af8fe905f2020c78a512b91823d7422f912aa3f3184446251a78f7247b430888c4a3db45cc8f6522d90ea48b28fec8c51eca124c8fd8182a45b48b430988c4a46f151c85e5235887222f2916c60711920f6c46d91f707da48b491a86130c2a230c91b88c710321e4443c8877057e22b41f7893b07e2438c8fe91a701b222fc37486e123f2488c88d81b5035205048fa8f5d0fe2464c28090cf1d621f5418f923d1e2e3d6426d84e1247548f645f88db09ba1cbc2728895247248ee21f843711bd48e645f857b0bc21362911c8bf1186488c07d81ed035e43d445e922908723d7426c85011dbe451291bc1cb2222488c45f5235a3ee22b443a86130c0e231446481a3033a45cc1ed88c721c648ce40c88daa46307cc899831705021fc2917d0171e3614e42be522da3ee1bb445f522b9dfa3c6a7c2cf85118d48a60a188c2a44f06a47f45225833a072c10052238f2247d485f50f58396074c46d88c72443206444a521b9d3e3c6a908c7b711a547de46c91f7034623140d088c7117e0fbc49d83f1242222cc4a586db0dc621dc43a86110c12184c30088c3118223241ed88db243648842eb85b90b6e3c5c392912f214a1e2487a88bd087213642ed857ca1eb230487a805701b202fc0d881fd0b661fc2910c8c11186151c90f88bd037a015c05f81f32005486e06c921aa43f151c29f854b117a230c02b8140a42321e446c91f7034623140d088c7117e))) (q (q (ReplayFast.packedGroup 6 0x4e5662d868318b14e3e61c8c3526a64e3a9c9c4b711bd4e4640a90e2a71f31446268c6b18ce4e369449357a4d2328c65093571f5234149544ff59fea230290ac6170c4248529c5c77b0ff23bec98a5389a14a236a7fad0cf0d4e3fd46fc52f7a19e455413c8f0d25ed4e1e7ae859926494e160de92d89db3399497b8ec31db23c5a9c1c6a724354e0603b807f1e294dfe1d691eaa6fb447c7f6831ca6f71844914537985821bbc46c4f4d917e1104883535d8a9a42f28edd1db19394a6e94d8c9ca4f749ec632516f988a3192935cc4518bd49c66088c2a9f4f3e9c6184f3f982230c294bd2971e7d3cee94b8f3aa5472dbc95152a196de4a828eed1dd16a94a3e9478b5aa1032bb458151d1a3a22c22848caed16114a665628ad69f7f2b1456e4fb39f663efa7ddcfb31f75476e8ed929924f749ec93cd2791f4f3e9c848908124e749cc9389089a1124a3e947926da4da47468e8928da51a498c935524b8c1e492a931d2631b5a45ba912d22511953986730935ca5574aac7a64fada5563eb27a8d2ab1ea14dde955935ca3b74aac8ed5299a5564a6293dd2ab24f549e695592789f4f4aac7d35091a5564242840d2ab210149ce9559272a4e34aac9385089a5564222947d2ab251d49b6955926ca3a34aac8e8528da5564a32935d2ab24d5498e9559262a2df4aac8b74dada55636b29bac63310614dce39d8666a6e31f8c35b536f8fc619929b6c7e308d14dae4158662a6d32184408536786020a129b2c38900914d8e1c4801aa6c30edc044535f87d602b27aac85f0e6d3d467a88f54a6bb3d4452d4fad9f5a4d727a6cf4d14ad4d767a68a5c9b5b3d346d65265a4ca36227d5cfab1b114d6e9328d86a6b33eac6c34f459a9a3d127b3cd4f1ecd3c866a68f66a4df49bc6a152a9a552350a93ad2751e414a9e9538f20a6af49d467c5355a54e33e2793cc711e4d4a2e638928aa6a731bc9455351987a31529a7cc3b18a94d3661e8c569e733ce4611527d9e723082933d26718414a0e941927ca11f4a0c847507fa0fe423a9a5cb6716fd46965b28b7e9f732d945c04f4f96263d3a849cb1321253d6e7ad8afa9f5f3ebc7dc4f559eaa46927cecfaf23493d367a68a469f47362c6c74fa193063e827d2c9851f4149864c192609b5f26149305291a52235028ead1d51a7d49de93b8dae9e4349dc67d4fa9a4ee33d28ecd1d919e536be8ec8cf6a52b4a546784f4d9e9a28ca7a8cf4d1ea149966bc92649f5735dc932504d9aea41327a2cd591e893d9e6ab8f449e8f35547a34fc39aa63d1a937cd0b24dd4aa6684926ea4eb329c93a52a7994a49d2793cc891e4d4a2e6438f269fa732147e9528999063f4a7e8cc811fa149a663f8fd09f9f31f47e74fcd98f63f3a8edd1db1f994a6e63b8fcca3b7476c63c5299a53231828edd29918b949ee93d8c46a53349ec6215279a4f230b293dd27918513e9e7d38c12a4f33e9c6074f3997f63ce2933cbf91e713d0e5fb8f42a12b2fd47a14f4197e63d02845cbf11e813cfe5f78f3e9e7b2fb479f5091a1223cf279dcbe91e793e9e7d38f3aa1233e9c5f5527d978649f2847cbc124f949fe5df927ea1072ef493f528197764a02828cbb925014a765db929ca53f2ed494e5081a1024a7a94bcbb1253d3e9e7d39296a1033e9c5d9528397364a0a83fcb9925054a165cb9284a5272e54942528797264a1a8ebcb91250d4a8e5c792a2a54b2e349515273a4e64a92950cb8925493e9e7d392a0a4e72e2c7d3cfa716d949c65b88fa79f4e2d4a844cfa716ad3d3e5958f4ea1272cb47a74fcb96523f2a846cb271f953f265928fc8a3a72c8c7e44fc796423f1a7e2cb1f1f8d4a3e9478fc4a3bb2c6c7e24fa79f4e4772947cb1d1f4f3e9c580526d960a3e9e7d38aeaa3a32bbc7d3cfa715a94a3656c8fa79f4e2b0a935cfa7158d3f065528fc0a39b2a8c7e04fbf95423efa7deca9f1f7d498e9318fbc9f772a6c7de4fa79f4e3eea931cfa715393ee653d8fb8a34b29e47dc4fb794ee3eda7daca751f6d45be8b78fb49f6729c47da4fa79f4e3eca8b7ca731f4f3e9c52a4dad9f4e29627a8cf511b593eb67d68dac9f4f29147d38a309cc339848b752aba55645ba7eacd931fa93e864b88fa0a4c325cc7d04f459e8a49827a3cf4723493d167a292629e8f3d1c8e6526fa4de49aa948d291251947568ea91d0a4df49bc9365291a5224a3a8ead1d523a549be937908ca5234a4484951d5a3aa4222937cd1124dd4a466879290a3ab34348ea5275a4ea49c293bd27724e547668ec91d6a52b4a549495275a4ea41fa93bd277210147668ec9050a52b4a548415275a4ea334a93bd27719a147668ec8ccea52b4a546665275a4ea423a93bd277212147668ec908aa52b4a5484a5275995e49d293bccad24ed476665591d8a52b32a494a4f3b97ce3cea93ed27d24cd49fe93f9278a5034a0493d529da53a4a6294fd29f23b54a5e94b8baf25354a865c392a09e9f3d3c9344fcb9f964a227e4cfc925153f1e7e392a69f8b3f1495451dda3ba2c647e14fbb95323eea7d9ca6f1f653d367a68f669f4f3e9c7d54f4d9e9a36ba7d3cfa71f513d367a68f209f4f3e9c4f58fa5135e3e8a7d0cfa11f3a261a8e7d0ed239d4d2615f91a7a34e23429a3cd911b263f52745ce8b117d492e304924aa217146c88552bba576230a8c4cf2d2311) (ReplayFast.packedGroup 6 0x2342a42c2d905d63c52a41c853109250faa40c7ad0f663c6c29b91aaa8ff1a9ca37547da35a430aa3dcc5b04a23162a3ccf311e2951de29c8f1a9d0f2dcc7435475a54a4a7aa33c4eb28cd51ce4ae887aa8e31c8c39088c128df0b94469546d909a21247af88c8a8d7230c02b92baa8d33dcc79b90ee9d0f4a9494f8f3ca6af3cfc6278c6d251249c46258c6926ad3a167428e872651519e87d84e328cb3cbc78b5463903a438aa30c64b2569517e676872b19dd517672792caa8b73c3c9965459a00e1602a2bc1cb28ab1814464545391b2438c2c0881d200d47be8f788daa0c715b48315451a02e50d29b8d3710d69513e62d824f18b151363c8942f28694dd631893751f35512e24884a31e2d3b3e70590ca9d1b212c4249017261e4c5c7468ecf1e2d3a2676f8e88a89333b467782f305f23c52831c56b1e35378e6f18dd903c63e4c83181e4a88f3c84a22cd4724b23512a21c3711e3151060e58607119150fe46d81d1119150f643e887aa8771aa492054279192055ca139110a873072c464543789d6138c78b54358b0224fc2bd54339eba4b72a18c8c902ba04548d1542f8f5a1ecc80b542da62e3a34987542b889e4b72a14cf2126b1509e09491a2a84b4fcc7905423823a4c1aa10c4dd09ca237aa0fcc0b04163032a0ecaff023a2bf2a0dc5b10d621fc2a0cc20900ba4b0aa0bd24925c150567439414a30b157c8c254159d0646d29dec8c7103e3b4c98b4effa62a3bfc46893bd12c24c0aa09d13311855046460911725a540c681884951181503e46391451e2e1704988540d840e41d2a05c5970b2a3c6aa04c54b01fe2312a03c205259d45c68b888d0a7bf15e492193dea80b230422992dd09c2139478b540388864b5aa00d05f1c06429a9ffc8db22124cba92ecaff24ba2bf29fec8c10e1a3b7c96e53fb9a8e35141c3838511b940be24a849b205e23029fccb4f235a2d429fbcc5b18b24fd434184a5095e3c5a9facc5b18b24bdc33e88dea7e7351c84d8d44a7e30bec13b831ea7df22f47ae806122fa19644694e41a33e390479253ab87324eaa8cfc21f233d4f56461811927a9406e393901aa7db023c0468f14a743433c3f850efa0b643ba8ddd1bb27423c529f5c54724c54fa60108027214d4f9e93185390a9a4292885c10f1c7e39242bd844326454ec6964812b266d42ce469805d2165403e22a900f265941ae7b2807d246a4b5a9f2ca53013e294297bcc5b0d1231629dccc2704563092723d0cb1c8e41b2859d0b311a54f6630688c30c76146428d850d11820b9c9ec8609118a0e3c9dc91972792433c89b88bd087216b497b93e50a72153483588db214a4ec446887930fe54ec69eb921d0f6e234a835c5190a36143446082e727b21824462838f232e4f2486785ad07b24df47f68def010641ac9d8910b27c6095c3cb88c711a615ec3f893b71e0a405a9f2c5ad200215e42c187970f121e4c46882bd236e4b9c9d888c711b648542ac90a522e94bde28c851b0a1a230417393d90c1223141c793b9232e4f248679137117a10e42d692630f2214e42a6857b25ee236c85287f2a5ef146428d850d11820b9c9ec8609118a0e3c8cb93c90b5a0f649be8fed1bde020c835910b27c6095c7ae88c711a6405c9c186590f5e4bda9dcc51b0a32143446082e70c12231489b88bd087216b49ec838f01fe42fc93185830f2e1e243c988d1057a45a49eb91b72762433c9dc88d2a7c7231483b891725e14f8646285410a8a22f403e92f0a7bf3bd485253d98c1a4f627bac53b0aa242929ecc8d90a3614642868609118a230c9ec80ff11721e447ba90cf10ee41ba7bac8c105ce231489b88bd062e3dd49a48fd7232d407e74d8e99261d4ede9db87f89d133a2480f53d98c1a4f629eec78f11a14f6e7509316a7b3236430488c50a1a2304173851b118644dc93188bca7af230403082791bf14f5602a93249eeb230418b831b1eea37e470e8f1500c20adc9e9d38311a54f4645e91f1128a4b6a9e7c81923694f3680b857aa32f23148cb88c0a7974f2c46950738c8e4f0a885c609118a143446082e70a36442c96c8079010641ca9e5c8d10876191c90d53c9862e0c6c70e8feca78f435498a8801103e3c5a9e2c1591f1d4f0e7b2807d22f94f060ac911aa77f3a9c78d51c7893a471a9d6c2b327594ef646888d90f024c5477f92c0a7771a7446f53b991b6231c3db855927494e363c99008a51f0eac86250898f5e3c6a9a5cced273a33ba851cd47214635127cecf5d00c2015c7ce509fa13e22f27ced17d0c8e234a857c8d90de242ba84fc43b213d4e76398939c9c27384c8365263887248fa730cd470fae3512946d28d1cc23ed47de8ac924c63efc57890911f8a3e748e68acb15be2bdc7ab8f5b15ca2be47a78b0f211a4d2c8448b0b23a62d8c5af928f16f62ddc5b9908f250a4a1c95192672106414494f934f271940963c29024a71b42548458f3d183a306460a8c37186630bc6288c4d18924a2c6368c6927194ede4b287f2a76b1e5c3f853b3a2d223429d8c31d07fa4b9a9d7c21720e94eb618e8e0b25cd4eae10692cea7530c74491831aa74f1a9c46953a5915642943fa53a39e1e44729c1c8d10de22344323878f08764e0a81ed03d21c54e866e28dc126614e7e1078f14a73b1cbc78b539b9b62003446e53999c3a3c529cbc4a71e2d)) (q (ReplayFast.packedGroup 6 0x44c4aa0c6810cf2237a721c8db10324c7a72bce571c8554fe462838f0346446aa06c7c325e543a645f849308724b5a86ccf5d08c64baa7fdcc5b0d0e3162854c57d0bd24b8a6d9d3191f1a36cc46e4fe7917e10e47f34f038bc2441aa73c643256954e67e68fcf1f5f530c9354da79b4e37b446e4dcd9b9a3c627a9c19d22214af60b092bd11913d6e7ab8ae91eb53d46a5d8f5114da29ac7a98faea98731cca618c749f2733249a48ccaa6c734f43dd8d3a9eaf3d5c7c8cabf293a2b02a5dc8bf135a110c4d54fafa6ee3ebaa0fd41f2976234274ec44125ad3c1e21c85410af154de92a942f281215f2a64d41d29922322a62d2430af653148715133902e4c52a35c7b928d5514e80b9452a8d7230c3db88d300c251ac8999537118e1eb4a178f0722e61e4ca5888d11e5622fca90904f0b0622f4a4e85cf1d3a01f410492571f1e3e3498c8db31b8e3e449b1816d1f2606940d992df0c1e525a783d46b2a6e231c899951f117d54de3dc95371e0e067446195390f6e473c959886311a64b7ca738f030f2e1f9c3c8879329624b944688f2b201a0eac1d290a91ff53c0e0ce95371e0e230ca3591330f7654e43d988630f6e234c95992df29ce473c45f95212a5a42fc921857924ae3c6c79a8f011e063bf43f990d905ca43a2a13c92525c943a689990bf11a6548403092d121e63974874807d117a151c9e09427281a439485450e9a0ee06342a38159117a43a478c54e791b21e4486a88bf2a8642bc4685539918654dc0ce95390fce1e443c988d911a21edc8e792b311a64b7c15e879311a21e4446c90c729ce40341d290a8aa7351ac46191332a6e3c1c0ce87bb2a720e4c3db87b3239e4acc46992df00c222fca90952d217e490c92b8f1b1e6a3c0477e94c71192213485483a51fe254ac72b81591e3154e6a9c88beaa6f1ee4a9b819d118654fcaa088c3117e54f403e88bd28d610e48999537033a50d49218579217e3bc42a3911111921eb478d8f011dfa42ac2ff92dea81b234c96890f31cba3c64a068e31043223448809302aa7f22fca9e807d117a51ac21c913311b21e44911943524863bc43db88d30f5a3c6c78093150de254faa9bc7b92a7a06040bb807d117a01e40418f65117e06743dd946b118644cc21c9537072654ec3db87b30f5a495c469812b2a8e1e4ca5888d11e5614e4827948f0aba3a7c7518ea123e2082ca8e90c72a563e1486991ef1e2a5214a569328aa8f230ca1a92431e363cd47808efd298e42ac46485ff25bd54de89988d9100a1e4491190af21aa490c77888d1207a550ca9b553d8f7254f2aa2c93d258d550e37686f52a2155063cb87910f264c8415e88d0aa7f1bb437a951111a154f6461819d0f6e234c030953b05ca42b2a9dd4410c1e4b7aa9cc8d9100a1e4485790d511a21bb437a95110f6e234aa9bc96511a554a6a94857e9feb1ab47fa5535945a4fb451755339e9222f2a98d017209d47a62a0912923d154be6058213181954ae80b952aaa5b16042bd9435293a54b2928d251119154b645e805929e554aea348f80aa533a8c9e85527a22e4cd2a92cbad037e2eaaa91c07d20ed5486030843923f653caa8fc7b911861edc4698061285e15ec85f94f3888253cc468551d91a60eb41d58f15290a3c6412690e6a9e710e4a79551b9b82432aa8cc7b9118553ce45e807d088610e445e820925854f1607a93c4aa2f439c48f92d0a8d722fc3dd87b924aa230ca359409117a545c46c81a325c253cc101551788721e44931857d25c250bca8ac19d118d53ce3dc92550f5a230ca359409117a10e42d6948f0bfe53caa89c53924c5544613c82e5062d543e46391ef26224c5c2df8819287d53be74f8ea31d42156c96d94ef2651543652984ed14a1542e8a285c5261954268a29142aa0f4f4420c8f16aa0b03d47c751efa21247ba987d0170b7e4c3aa81c43d243554061779104a9ff236440e9314a9fb3d74961522991860dc408d9228a9f706947c754f99186045407a92eca9ef0574a7ac0f91f1d53cea1c88c6a9e314e485252bb9186017495d54ef9cda237aa76d2591fe153ae10990a6a9d3153432a92f29bb722f46ed88c2a9cf50c47fd928f86964a3a9e0c0f5278153961a583a12189538e461834b069a510c95c54e189be2942a6fc78b29b553766a387d71a89536e40c87ff108d3fee46494d702ae3feaa6cc11b2345535e1ba940ca9ab309c4908c24a9a7302c10d8c0ca9a3232c0eb92dea99f072c96f54cd94a613a452854cb95a651a456854c995fe3fbc57e54c7a64a416408a8f189bc706946f154a5a0ee4c84a4e94a4a98b3c0478d540d869a0e4c07e940ca987316c4938c58a9830d3478c52018f1248028cdceed0f8e466c90b54bfa4c2106c7d054bd8f8e45d2a5dcc0b0c9e3032a5cc7870c9a4bcaa5bcc5b18b2094c12588dca96b0eb486554b38cb64bcaa58c77f0f123c6aa57cad31ee62b42980d30111b952b605092d8a957309c1138c24a9533fdc82a94a79e5e445aa52c7970af1528e39f912ea80f0e54a0354a1a4c210747d0549fa22e525aa4ed4090a8a230aa4dce391cae3c62a4cd0ad121e031aa4bd0dd11fa4b4aa4ac34b11a1524ea4794918a72153478d90a50efe1fe2a47c5830af21e2480b548d8b0625442be547596e651d2a45d11725f55226a3887130e2e44144695487a55e) (q (ReplayFast.packedGroup 6 0x579645e84932bc957d61ef83f8abe746b48d155f18ca24bcaaf7c7911032211a90cc96b243157b646481d107b6468aaf5c5db2919579621c95e4abd33cdc78d55e78d561fdaaf2c8bd08b645f2af1c791205942263da9088abc31aa490b87b50f5e4294a5893b6a897512c30988c4a897234c75c8eb7281203ec45e845b2896194c8be8439117d577e8e7887aab93312462595c9188140ae3db86a7205557768e78ff0abb736d446e55d987ca3c62abbc7c10c8a55da8e0d4d32382234a825d34f271d52a638b94a911813e167c2904aabaf476468355d591b21e6486a55d38a324b5aae8c8db22123f92ae7c2bd11a157365a792bd16a1527ea4f88c0a07f40341de903eab972014401911aab8301f4ae055c9987e535493855c79e36569474d9310ab8b0bec46e5567aace45fc18b831b05e23fb2ae1c8c7228a4c32960d4311e314c0e98189612581546e6e2951aab8322f421d9072ab7f2304adec2e5227141ce03e88bd08be41ca9edc8c710324f6c9e755bb80fa3e3a7cfc0991f3d56e67c88f20ab6f3f4cac48ca12b6b49a47e894c318c556ce7049170ab63451498b55af85f256ba9e7d3cf118d56be179939d1e523c52ad6d1cf234544e689c88c09d9f383476755ab8a1a124c96b502b91a6191c81555a98fe24a36a3f928cab4f370478a55a59dea3a6478d55a3918242b486e82ed222d56869908e0525c949d6806819326194d4e9a98c6b2512328c6339269194249d46318fcd193e49dc9378d0720fa4762830d3771f5a4184a9a559f872a0ae416e8215231156765298a51299a43ec464506194a64184528559b9f8656666809597a522352aacac8bd1f4a004c6d74fbd9f7a50e2993cf5d264d564e104820b117a250c8f8559195fe163457e5589994649d47d49588ab1f0e5478a558d892e3c5aa0fc043001a4c6a8dfd1bf11b1534ea69941f1179562e03d8f14ab1334149545587a01a46d2831cad320c62b42741d2d71d06441a9fccb4f16a24fe42de88c8ab0b2bfc57e95838b1a049c46452cd918e4c444ac930ca24f449c96892cd1eba45f432788bca96b4fb4a5a558180f2020c9cc557fa62a55f62f49106aaf722fc8838949228555e66828f671a024a42ab7c55f0ac6443c80b54a7a94e3c5aab9c8bf2ae655baabbc78d10164bcaabac70b0cfe4c2aab7c0d9118a433ca3f956e9fcf43bc568557381b222fc46284410dd61a943aa957311a64b5c7f382e51eca22f402c90acaae722fc24a850f25ad55c681988c8aadf184c308956b118555b68d885b30af14e9e1bb93a6a35f12ac8d7556b918211046fc90312ad3015c45e85471f39558624e9560aab7556c86e556785660bdc18c55659cda4c2aab1c8d905660e8c8625561a28a441aaafc8d91006555aaaec2e52159556e1709116aab341e442351af897a46bc9f6555791b21e6437890d4aaab1d3c18b519986de4662a4ecf65293a17547c7555391a612cc256914511be1c2c2288681230155462f493149caf374c72b507b873a41ea7a7c797078243527e0c6431e2d4a3635786ad062d52ee42690349bb34bb46ec92eaa6af0bc418e554fa19e1aa418b53eb87820f2406c93eb117a553c461951d1f27231407d9522a6c74d8c7c99356a71f4d8c7c9938e9f233e447c994bb26c64a3293bcf9324ed4a567c99294a4f33e44a5d9278a4e73e44a5d9272a4db52ec7c8926c9ea33d447e04f5b9eb63d3a849cf5b21254aaea5d92aa9f5b52ec7d64dada97636b28e8d4bb1f2247428edcf912976476a7dfcf911f7d47367a891cca6ef52ec9bb527b9f2252ec93d52a79f264a9a7d3cf9129763e9a93acf9324e949be9b1926ea5333e4494c52a9a6c64aa2948d363252147569b191d4a6ab3e4c9aa4fa99f263ea28eccf9323b150e67c88ac89ba33e445654f579eae2b92aa6cf5715c55476300860911923f8c96f5523aa4623126ecce511bb23c62a37c6ad28dd553e9f580d907820f241e387970b4e22b43dc87f12a9e23441a6834b01b2169c45687b90fe2553c46891e9117a536ca8e860d2a99547686788bd2a3a234c1728059041242d419092cb1c9e386c6e88f18a9b701142bc554d81b24b7c2d388ad0f721fc4867919323d20c5c17482e7117e16042bc8611118a01f4aa68fe901f24af478c8f3729b61ffc80b88c70c0a50e2a6dd1ef28e6515c43d88c9118e074480b88db29b621f426391b4aa9f4abca3751e9a3d214fc4624dd1917a1aa446980590d5a234410490671c124e049618dd125894fae9f588beaa9b184483b53eb81b20f041e483c70f2e4facaa688c30872553c2d99223248642fc2a3854d20ee22b4a3587f12306433c852955111b641ac8a686ed0631554606c879728d61fc48c18755214a0c648a688daaa9f10e406c93eb2a9a230c1e083c9078e1e5c87f954f0af242fc2a39077117251ac8379183219e4f9c46d914d06321d4c28c906aaa9f0f242d690feaa9b1e5caa653eba7d61e5caa653eb8792230c46280d90872151c91193eb25c155362d38f06a8df1abc353946f062d552e95e81572246231caa4c819295b45148da4f85900a0e5c46c551d8f223da274fc793088215faaa3d01b1e2e216c81a550391a2191ca81553b84f2433c90d4fdb91b21b8440f8fdaa06f47bc0eb92b3206e440644f88daa157016417790ac9de3403440c8ff0aa7b) (ReplayFast.packedGroup 6 0x4572983cf050fe5539ea7385b1034659c4ab987930342231cb3685590aca4c1c4699089117e23148048ae917062da47ea8441230e59a4b3992370b9a15249f98e7d202d4db6b1993809cfb4fe458b954d148622fc8c78fad14da3ed47a88adf15ea2c448468b6116f63d6c8d292932506470431f8be524ce230c437860101b2227c45988c9175a2a5446d91a919fa50748418fbd20fa2c2c84a8adb1aa21fdc8e98c1d15e23c345ae8b0718b6460497a8b771f8a39f48eb8b5925ae41445b9866d21164a9461f8c1926a24db2983c1a3118a22fcb3488c32ce211043c994e70b6240242e69569246e22f4b39889f05ca559446d54e7917e068cb3888c50f261104a1f89692cda068c4628547117a59c445f96691186539c030856f2ce655cc3c982e50fee25ac46d95658c02036445988c9215a4b6404b807f013a4df2a73c8bf034659c4a7388c50f261104a1fc63f01b255b4300889f287d539e6a881a1118e59b42ac856511a642242af88bf095a12cc9fa81a316d223149fc9669162e2ba48c3954d1486463c7d6967314da3ed47a88adf15ea2c448468b6116f63d6c8d28b8325264a0c8e0863f17ca499cb3895731cca1e4c2208fd50a8e15242e6856f27e6405cab787f70f923c2c4b58f0f11be236c8d48aff1616474c5ae8b7723ae49fc84a8c1d29ce33f406c907d152a3ef456d8af1160e3f145ac8b73254a4a048458c1918724d349b6d65b18e6234c45f84ad09724704437860110e222b48c092f5175a360c6b98643253e4d648a28f3d1e424db460a938f25ae19b461f54e791a622fc37592d70ea21d1ca7391812aca4512887c4f1265159b60d088c7117e12cc25681a3118a59a4b39967111861e4c220857b0afa504c2d685a50b6250242e685c72cda400cab481e923de1eec976911d221e1804464510f8a9214dc46181d1023a06b446d92d91046480c78d82e511a6443c4249306ace7068c30988c4ace3068c4628613118159062bd857d2826171cb2091b09cdb11049c69653291940ee881903b1e2d594e2b79652ab333ea48ec8d052b3139e604e911f1e2a54de1d18fe49eab50bc7aa9536a67f2144b35901723623d56a09857a9ccb068c4ab88c49de73bcc73252cda59a480c2b787f6a6db39f445a889f1166236c28e85210a3e4db47aa933f1cf239b4aba82ff0e6959be03f8077223d59b606c91b0acd7215c425943eacd31e4c2d3853f201159367b2964ca71345349c456678a321bac7bf52078106481ab32d11b016e3762b31c8c10bfe183446488c300c2452ab30c6a72cbf1edc3f854eda9da236ab2ed4492b1250a2b2dcc9b219e3262b2cc0611185595e8f792b32069595680688192189594e2ed9312aca31834302909d1191593e7c2838f28e5593624a9076ac9750242e79076aa0b0574a82510591820b9488254bb91b61894a5d5105a20a23027b3c45b1ece230aad8c8c7103e3af475b95b0a77b4ef4a16d42d1e2d59268068797106a4b92720c8c1019e024c96c545da8ba43caa04d4091c82230ab23cc2f24d2313c63356458f2e20e499054cfa99e232aaedc8d321e6439c13a95da9caf253c989509983aa073c84c55ed9192236caf683db1cae3fc2b21d0a5233958e637693490de223441719638a367232c85092e9244a236c8f788c723664f3a8fcc8a323f159068f79310ac7f236445b963d8dda435298cc8c928ce4bea81dd03b29cd3e267c488ef2631518e46c878328c558ee3c890e2ab4f4aec4694e0d9c3e3834ad3563984f20c5ab1bc6ed26920c72b1ad10b1f0158ce17b831cac63077c88488c70c5a236a9d9d0cf0d521a9c9d94de79bf2379c18e55179c8214fc7c755d3917e1bb4ae95303a6062342769d10725ae3b4c8e3542991b63e8c7309428a48b49149034e5d91a6394472e9516ac5f0af44688441117d50e63dd9438ac5b0364190562b917e55ec8a2849725694c7646d903512d64c72b14c0d311b94e667059398ac4f22fc8a292c6ac4b46bc8655623a66e396c8615621a346388c99b561f9882535461f561d8f26234277ccef90fe951a6a34948cac37068c2d688caa93f25a4a35514b9182452ca4282eb00f2527ab0cd0230c6e47bc96f537f91b20acc9bf56179196068c97056158632382c8bf5613a2fe452ab08cffd2345562e042958aac1f15e4a0985ad25c1408e81188beac1b236c46393cf10323a2481a560b8f9e1a843f956099e1640d2a09c5ab2825581ea3381cb266d581646d92b111be1ca498f56038d524902b00d1430aea4c42affc6a920dd37463c787f0a8734e9c3f84f6786ee234aa77c8bf0dc212e496351d5a3aa352274cce9929dd4a469488f669eaf3d5c57c554daa9a2be27d9cfb328713d467a88dd0a39b47346e84e418aa622f4083854f1189408e28d90231195551eaa388daa98f531c4614e499c923902ae3cef52b8d57f621c88bea377387c8dd538ba71623629d6d3ad11b1403e80788c2a83f507c45e509da13a232aad5d5ab117d42ae85588c0a78b4f1446254f7a9ee23129e0d3c11189501e15d9406a3e747cc46255fb887222faa72d4e511b14fbe02b93eea7431eec9d053e18a7e4f8292bc7b924ad55de2a49576aaeb2144aba4f4f900a3d3aafcc95510f53d4e7a988c4a92f525c4605387a8124e1aa50d4a1117957de98a85e90af950ee45b87b72875))))) (q (q (q (ReplayFast.packedGroup 6 0x182458b8be523ba3cf49508c151e7630d479f8c4d189231b46348f271fa6328c6a888b3113e33f446d91a905ca074483e935911a631ccb20926928263284ac48fa91e4234146a38d4525221fac3e58d012ada48dc8d591d9008a3ccc9798c9f288a195c7e680f722de478c93894ab22fd4f56a8480d911814df672d88d9117e0684463957126fa54244608057206623248e788c501b242b496c903100fe06c488b93132c823cbc2dc85b728264154459887b1fe61ecca5891aaa6fb396c46c88bf2ae2542446080570342231c81988c91d7a234446282bd01b2544418b831d215a4b6481888d3219e387403f807703624c4c3db937d2c8216dc46d9413113e48648aa55719cb6236445f81a1118e463c8c38b8314862ba46b98ebd118a55c49ea965d0c262302b2ed65b11a20af44628547117a54bc9fc8b692a9a14fc58b8f5b234a3eb48e78d831882015c06c9511152a234c63991cd15be184c300860915ea29b44648bad17ca2c447da941d27ca41fc933908d1f7a2c2c9558b6115b6474c7dd8b7b15e22d7494c9293160e2ddc84090831f8a475c8ee909516b241449508c1d16e6422c79d9351254a306494f8c391e7a314460a928b186a3cfc6268c4918da31a49449269194259743db915cacbb596c15e8cfd1faa0c748568d511c3a01fc03b937d2cb94f56ab88e5b11b2231475e88d1239e151c45e85490a7e14dca0481a1118e22fc30986010b9a171c30488c11192015c9ea887b28e21c4c38887091c82234c8a2820920b2385c1ba91c525da504c0f9815102a63fdca44809d0136027c0dc807f270252a415a930528023c64a0f801511ba4ccc98d8275043a416c02291710f2e15eaa00c8d104120d2c8cf917120ba09d402188dca38b0dd44688209117e451402b812d023206bc08a81111ffa46c4a71902301aa589c86d919f26f2011482e4e17a006487c0f981bd1fed4f5645e88c100ae068446388d10f761edc92a92570f5a4f5446981f303ce05440a981bd29623c6c10492d921ba3d5479a8e1727020114a6382b5238a0d3482e94011bca38246d48e11260155c675e88d11cb623644628547117a54bc9fc8b6915d2068446391872a9a14fc58b8f5b234a152429b8a43117e463c7d68b831ae6360c62086130c02257c4608a6d11922eb45f28fb5283a4f9483f8f51161e4aac56f908d1f662bd45b08adb16162dec57891d325262c1c5ae90831f8a2ddc84a8b5923ae3ce45b99051254a422c94f8c1f1e7a4d4460d8c3918a222ccb2d88c50c022324a0e895f17ca2eb43098a6d11822c5c62088d127f22da47ea8cfd057a0364a888a9518e63eec9459299210247749508f3b182e30d46268c6d25123cfc6248c6924d23284b2d8d5127e6227c46d91a920fa4d64ac48f20a10b467c7fe4e5b9cb6421445e9571118a59049118439117d421672d91cf1d7a421446856418c261824b2088c0a10b4214ab988c4a10b22b4462941303e6488c3c88581210a231c0d088bf21aa542426588c126264ebc75090cf204e40f2842c8c5285e490443d90cf0c2651c446080571bf242b4384874d0e921c447b29626aae323147f195709cb73af44628e5b2ae755cc30988c0aae70364300860911923f8c8d84e5b8a9214dc8e788d1282607cc3c888ad0c26230472d903d219e22fc9d7c8ad21aa58fcaa19349062e234c3db915c9cb7151c45e91cf0a6e1524a0987910c26230402b8601119222b40f381f3281206841e483bf07960f144638e5b0fe21fe443d90cf2406426ca38917111b64cbc8568e0907ce4e0272dd4130f761edc92b948111a6396c08a8f35275e3c62784d0171e1e3c243fb4ebd9d7a22fab20c0d92361542630988c49d7b399446c88ad2aad3ade75b8ebd2a1155a606c82e7206150fe7d280151b5d59a627988c8a1330e8c973566da3a63f2458a941d160d59ce61c8c5118a630fca6a8c32aa1322fc8819508ace306b496c4e658342068c73296712ce659b484c8969117e11044628b6915d2231c8c38a43231e3eb45368fb501b22a547de8adb15e22e0c9fc9669162e3d4456f8af5161a474c5ae8b7723ae4704aa68b11211a2d845bd8f5b234a4a4c941927f24fa426431f8be5212a3074a1f91430dd64d2446195690f2659042ac95731faa42142a385490b8e15bc45e93f3202e4b3446d91a92aca0b9c843936d21595596b2d88bf0dd641f43788d7319fa18fc5f293f92382360c43786012aca4d644648bad05ca50748288c73160e422c7e28d510fee30645ac8f211e1a2dcc62d92f5254a19b4334929f187e309c79e8c152095421646284410c7e1e4c989956d0bba421444f88daa87f22fc22087930b9a50fa84cc8bf0882036446296691186231c84c85cd20624e34a4694130b5a46c4a1782e522ba234ca419577202d426645f844101b255cc4628793118e450c86d863d2c8250bc84c856f211142662b385590dd64d24462966911861104ab48793271a4c4cab694130b6a16e42ee85d9213223248819085039a3cc480c88db214a4bcca5c8645117a234c17290ad25b255ac18e8de700fe4e047068ff9013609f446e8e09003e009499d566d834659c4ab98e65118a22fc3c981a1118e59b4a7380d9267e39b4b298549202e4c1c844c7930fe14cfeb3488c30f2611042e684a120624e348a282e50b5a234c7aa9577267e) (ReplayFast.packedGroup 6 0x2364b2391cf0f6e22b48ae86090c22232c46180d920613b2e765902f23cd47068e095c8aa1354247de565bacb64d4a9b1d1c12cb64d8a7c8d5092382596c7c853f9a7f254248e09278a4e74fe4a849272a4db542493651d1aa1247428edd65b2a124fe48e091daa537596c94d4fbbaa123eea93ed1c124f949ee8e093f92a1249ea938d1c124e14a9eb2d92a69f4f4fe4a848fa69e7f470479f5355acb64d52933d1c124cd47769fc91dca127424c9fc91a49f734fe48498fb8a4474fe45ac5301a38230526f2d65b193d3d5e7ab8b0ea39b4734570541f9eae2c42982d3f916b952a69fc8b60a38b470460c4e17a38230728d5d65b194156e6b2d8ca29fbb473456f51e78c22230a765cecb092a3d948f382e71fba42b272dc6a70f261fdaa92c23d046e4b0a8f3cecb2c8e22d445987b7113e3f7445688cb25be39944688c4123ce184446151e791964b7c0d088c7230e0af40d18b6915d2290c6c18d731faa46a49ac91b1282612547b291e7215a0b84a9a82e518e64374a9288db20fa33f4536849b1cb656e47c285d3101645fc88f90cd07464cbc973879723561f2c3fb4ecb9d9640bc30888c2acbb3544a144ecb9d963d9424a82e7215a036430488ca9d97591c24a8f651d9651c485680d90c12232a8f1cc4d185e4df6636937ca7ab408c9ec92de9d873d342f0857aa1330ad484c55b9917a56540488099012a437c52995b89d97473c3db85d110f5509ea1391eaac8f3d9424a86092c8e3b2c817861111853b2e46580d9215a4374170889f115a236473c8601119156e6b2d91c12a122f94465815102a635448b1813501ee04040948b17288a2bf4adc566994a64f94b34503387420d2c973507587160d341088373020241d2b23c60911960364b2391b1282623643c88f7d099617342bc5647ac8e40bc30888c2ac8f591c30488cb01b2068c24a84a1091e3d9485690dd05c21edc8ae94a71cf240cc46454a78c02212ca5388c8a1bf22f46e190deac8f1824b234ef9a8263be49164e7991b6025c73c555baab642b276bce0f22e1591e46580d925bd4e3e2a8853b1e355626b2d8c39186a314c63592891e4e56249c78ca12c3e591aab6c3a51f0149169228fe8a41f44349954e139c263e0279cc6e922893f9e7f38ad2a6fb3124adbd65b2b6d555686794712aa954e68b795389f67507492e88c2a2cb231c46d94bb0c4a482c80d54d3a39a54249fc91c12cb62b7c57a8b0b23a62d745bb91d71f5a3ed47de8adb15e22c1c7e28b5916e64a94940908b183223245d693e5253e4aac79e8fbb182a4a6461a9081189a477463692a11e4e3cec79f8c492b6f31a4adb55919192057c7adc8c9012e430a8abd15922fe455a8acc2f722b1452e7ae845f2296234aae6c08314864aaca9ad18f2a6a231a7a5cf4b118d424e7ab90932b9a23247ad9591162d57367ab90931eb6507458a4f57a39a2ba47ab53f9a7f2573446251c1a3822344a69916511a5424e5879092abd7447c9d453859dda3b9c80b948c9d533a8c754911ca56f236445687ff256d590e45e843b0c9a45f290fc5ff1195484ea0494c6aa9b036430688caaae322fc46c86f1262a179c7a651cda39a542654b902315294e7e7d68fb51f6e29ac9f292aa9f1701147c5939f258554be45f8f17228a1b6c8835165a2ca54bc45e55699b863c52a0cd41911793af672d88711cb63af4ab481f32a1223448fb95712a9a23240d088c710ee23041ed88db07de0fc446292130a6e487cb219384a42723041f888bf118a40c490983db11b60f8c1f083ef11a2491c2db9643215a4b640de93252bd610e445e81012702009401580f71e323d4615a834b2007088c82e564380c2015c46988bd24024eccb2155699cb60fbc75e88d123ee55c4aa688c90342231c45f88c52ad2542446090030b923d4402b88bd087257aeaf591429ea34dec0d79640aad32314ab48613118155a646290032ad2491aaa6c601118955c646c879121a9396ea8488c101b2596c75e8c411cb623640d088c72ae240cc5d68b8316d22ba48c3954d119250745878a43117e463c7d6950914da3ed47a88adf15ea2c2c7e588c127ca4aac7d98adb15e259b45b18b7b2526420c46293f916ba2ddc8eb90511e864df445e860917ca422c60f8b070c222c5c7e28b5916e64a9494f8f3d183630e46289093234a41fc79c935109364c4c2db84391ae6360c4688fd5152a3eec94c908123ba4a8479d8c17186a31349078d511166227c67e88db23520af40e8907d26b25444ab688d318e61faca588d471ff64e3c790520f8b7222fc21c849b239e483c8d891ef03a252342ee85db285e40d48a1887b1dae3b2c7618f16a41f596c2db85b9117e10e424d8d831faa504c91b85831aa252c43c485db285e3fcc9f9914328e2483c9a493d7062e234c63990cf22aa45947fd92191e7e236c8d48c4926b24d4c790537daa1223048e7937d28e24f5443d87b705ca234a9eac86d2cb63af46208e5b11b20684463957120662eb45c18b6915d2461caa688c9283a2c3c52188bf231e3eb4a848a6d1f6a3d4456f8af516163f2c46093e525563ecc56d8af12cda2d8c5bd9293210623149fc8b5d16ee475c8288f4311a254bc60e8b0727aa2a547dd929921023f1c5ac8b73254a4a7c7a08c19187231449be9093234a41fc79c935100ae35cc6c18fd50c22)) (q (ReplayFast.packedGroup 6 0x4e549cb56e999da56bc67756e78ab2413ab72c70b10f55b8ea38887aadc31edc83750398dd240e2af7c6ed2bdd5b7eb6d88c6adbb1bb496b56db917e566496b86e322893b5692a87b7285e502446995212919406e6d692ab297e294ca86901b0bee3b5498e56d998a259cc62056d7ab3217842c156d58f2e48f2a5acdf3221a188489194b5118d53c677a94f0aabb0184aae56d38ab2407c2c056d19b064d62b67d3b711a5582646d88192c12390ab66c1b511915b2ea04857ca027236c25491452036404a7ded2bd03223d2a79ec5a71e0d488e3c893df23253a6678793289cff1e4445e91930fe21f4c3ea87c7214a39fca488e990b09503e95e92f0ab6356c4a075289a51256e29fbd0951c2d5b2642588492d914e5e9cb93f69f8b414484591c521223f149118b73254a4a7c79e9301186a424c83f926718724d347de90311e423cec6a38d4525421f448ee940b210151966249464a97f52fc45e4dd18d5a3742accd1431296436ab62c8bd11864f4422f96c4aa73020ca0355b5ab6a54e4acc56c9a28a4f6c78d56c7a2824942966ca2d145e4b342558f16a1131e4485e550d94a2543484456c59d4e4cb2b61d67f2101530e28584ad258d4e4e5168a2f09624e4aa3acaf128e93c9eb1288c69bcf475c5b99051254a422c8e28c39269a379a945d28b1e4e530c635544f91a631d4a2756c18de23dfab5fcf6911a55af6583936cad7742948784fcd9e7e47046278c6918c656d47e69599a3563794acc56b9abf622f2b5bc79128a14e5e25a9396ad6b511479593f2a94721243e3919b29465aaab59cf0329195ac695e93cea26723643709132a6e3236486a90bf20f1379e4648bab28164a7c6f34e938e16471aa12c7b30f5a5312a3ad301160e51d27dacbe3175a3d5c84694a916f64a4c84190951c2e23249f293771f6a54248e68adb15ee2c2c8e9930516ee475c828908b238a30e46289093211e499c9a8918f11962ba4a89935d29a6509273dc93d118a23643c885ad217e3d949f192631e0a15ec7c2854d1d561794aab90d521c653143708f01238e4dd47cd8e751cf63a5c749882d2aea4dc2b57d0530bca5024a465041833e4102a74c7ff29d15ab67c293e2ad2b1464b4a53af9f8a4ebcac45685a5565a12b55c8490f5a21eab54c7b10f823c6ab53d2cf28214e461d58ffca0233c6c8089390ad4b51b481a56a3a02e4ef2b50c09b02324cda8e8d5b524e246aca9c91d0ad3f5784469569d8c0a230aa82d50511895a6e3c9843d0af13bf63fc94350af2490c7858efd0a9a3c6ab4ccffd2d323c62a74c78b0f8253a2b4cc3e52345479e46180fb23cd48ae95e930cad073eecb415375a6ea18ba70ace151c3e4b4a782c7f10fe6490c2bd8f050f6648aab4bc8cb20465a564ad932aacd35434b3456938db6471ab48c7b724ae234c0d99496ad1f3ed4a84544fa89e5622b46cc492cb539761b88e5cad171e3cb305689a5da06cc0635299842a36caacdd1d92b36413272ece5d26495596ab29298a9b30f84a6c56859f765a12b43cdc71e293f1e46481dd1f8d4d5e16b9356ab93572479d56859e765a0e94c95c9ab924a82b40d5091f6a3edc53694cda99a4aaa934d269235559fe7dd92989d973d9424d8495117a3b2c46980590c1259dc465567d9cba3c6285ac8d300b20b9485a567ba04614649705679a9da464aaf9d5f3119159de06c955ca0131c248045675970a17ac5c14e7d90a221ea804c84b10f54c1ea76919caa6f236c1ed9536a67f31d44698e2b28f6511499f5653945a46bc5174e6d91a60dd410b90f2a3031bac4684fc791923f1c9284de7a1023cf48ee9301254230d479d8de6aa8355048c053afa4463a1e7439300a5230eb415a90c49f8f059478a4ed791a20ad476b90c4a4db4d2437690c4a3a33794abccfa923b255e2b36cfdd15ea507c7d68fb52a122b6c5788b0d1f9652a45bd92932cda4c145bb91d724fe425470b91d124da3f1c9118b73254a4a0484591c51872314494f8f3d260230d46268c6d251256e4849928324ce4d4494591dd25423cec9b18f3f238231a493491ab1f5234149488d0123b23794a9c927127f2309c612822d275d4e8e9d1916aaa4f0e841d18ffd2a4d4cfeac48f20a9cf3b5478b533b9e2a447c158831e9bcf314ca5c556b917a36bc7d2800f00222372a5ccf3f189e4704a32cc6d28c950fea1f88bca8cb3c9cadb566994a23e7cb349464ab373414acd5089acd23c5aabbd3951e2d37566e98dd523454e367e68de4a09730cc828937da1164712a05caff28162bf2a3acfc51e7a488ca3a4f9f94a63e7c52855c585fa57129b1d3631e7e587c627937ca75f2bfc57e8125275d4db67e29222a4f3422c79e91c524f155969558fbaa59b28b425e8a2ea07b0e8478c4ea19e7a4c029d7c12311b955ce86e89112591469610792cea4f34c04ac45353acd229427ded0911f8a488c5b992a52502422c8e2958926023cf494ed29f253a2eac950941d2b9342048ee4f899f1222f28f3c05725d5591e463884b2c8d529e35388d0a0633cfc62791c118ce56d463191ab1f9a3ea46f28d0523b23404817cd512521591e78b91452c8d3b2e7b2849b091e128424a8ecb205e036445e87b70c22180446188c900ae40c40e890dd05c2236c44f94a722b940be30488caac8f20948da563f91b21e44b1f4ecb9d96) (ReplayFast.packedGroup 6 0xe4c1a5860d2cb23c62a56c8c51ec607e4a3594ad2dd95c261d18f191ffa445cb8454ada8264abab76c8c511925bb483b839507263e147c7815d20a63d8c0fc946b03de504c46882bd295a5c0430688c3291221ec8e795272bdf4314af796789dcf14e4a588efcae03231446488db2926188430695ef2caa22f4307901f1186015c90b90dd219e5c02a56c1f92826523cb078f37218e3c641d094a2addb3d8c0fc851928262324a04948f2c1e48fc3c988d12dda59149bc9006addb231430696ed01fa230a803c79311a223147c296451fd2568415d815f1e2a4b5c8838f311d924512b76cf37118a07e4a3581ef1192183446195050252522478c94a31fe60e848d18175284d3d8e4658f6301b23ddaa49d493209f50bc82796eca927236ca5194929ec723144648f6320ee0e4c7c7815d1196504c0f681a728d6401c3cb9249255e1aa446888d30696525c78c86152cb3596482c5007918a23247b190771f0a232c0f6946b03a2236c80496311f1e4af4829900726f21b8cb2a94aca00f23144648f6311960744b1888db1f1e07b4a3590771f0a504c8038439088222f44688045294658bc77351df975a3f74585941f16f64a4c84193f711924f949bb92ab1f6e2b6c5788b071f922ddc8eb905126fa30e4628909320fe499c9a88a6d21ba534c02b8b149dcf59547b78fbd1dce485a803c8c511923d8c83b8f85119607b4a3581d111b640247c781a72c624af48299413200e230c7fb94a32e22524445e805723be4372803c8db0c2a4b4ca3897112d56150c80388231e953d8ea0988c51ec61e5ca8f9409255e38cc46490bd117a53dc468834b1e32492435488d300b2082486782e528b952f60e89631290652f446d4f63a812232c46288c91ec64de4376926d264240347c2901301b23dda809c6eb11a21b8c9bc941303960744b1881ed202651ac98b90150ab2520ca4794b1087222f40228f6f0fe13d8e4658f6301b23dda7b1c8c92812232ca0988c503960744b1881ed28d64abc4688f6323365c4c21c88bd01f6011446197192e2e491430a830f25a55c5e46882b5218a383c30a830f20ba00a4856519b919623240e888c5039658c47b1941303da51ac95788d111b6502428b850b233610e421b88bd01f601144619717219e1fc43fa8ef90f124ac413c9702ae2f231407d88d111923b5cb8b80292d613d8e7b188daa337236ca4797110e9a466ab8cd4092826231446481d12c6207b446d97130872110445e97192e2e3b5c7b1cf632bdd5c664688045005258bc85357179186491430a90dcae2b057ca425713a20e3a0cb8884b920a94916462809d034e445c1ca9244ae23236ca47960f0f8e5aaca4191752119454e46388d9075a454c8624dcd918e37347c0570f923a4beab86c60d11955c2e30688c2ae130f9499a5707abee441aa2cd01728b13f3e31586292475542621c95091e06160aa7fc8d90f0653fa954cfd12552341493b8fafa71a3ebc7e7570591b21e2c3ff90d4a4df234c63993f524dd5c0e80788d2a9f7230c462919101f653ea6e6c8c9075a3732b80ced7222d3b4e45f84391da55ac615e90a69ec7236c463881910023d8c80996b09b9b0eac88b96231b9a4cdab7fc8bf18b6316497b93950cfa48ec96b8e832a5e3cb424e9117117a015cab956fd917e1c24389871111a64514a909106adf7431448c92e6adf340341d188db0c42404a99fd23b21b5469e24696daa6f34de48d35509917e10e496b9107093a404aabed57d117d4c1646280fd072641daa54c8bf08723c0ca1a56b99f0a20e483c8f9328125ae42bc51c5a0d622faabec4392afa50d2abfc8d9118a1e44a90957f2a59472646280f52391385e88681eb265546ae1d88f18ab730e548f5508d9f0a1e5c41c92e49f9704bc86e4de5821e3e02937d26918c64a567d4938d2baf575c9aa51dba3b64a5294dd29b25294a9e953926ea6ab4d5493752a9a54e4aa27e7cfcf1bc9507ea0f8fca9eaf3d5c8465301a83e42328e6d1cd15ed3efe8e68af49fbb3f7457a4fbb9f763efa94bd29726013f4e7e995b89fa33f448d54f439e86385a7a0cf4123893f2e7e594a8a11b4234a544fc99f924c128e9d1d326093ede7db95089c4f389c99f56d7adae22faa51d4a311b55a46b4888c09f173e2c45e5475a8ea2302808d01111b15a66b4c88c8ac27584c46054b59bde52d276bced711b1491692288c4adef17fc46556ddadba22faaaed55d11813ade30788caabc7578c46c54c3a98622fa948d29111b159deb3b88c09d7f3afc75b56638c1e598a8a5c4592295595e0eb9656a06740cc46c560b8efa582ab01c8b72c0557fe45d95fea9bf2274a6f5403a046500ab7ac7bb06f55bce8678282a073127481c5599ab3222faa9cc2eb2a715a86b5088c8aae755cc4605427a84e236286fcdbd21bd59167c296449caf395c4625501aa0223027cccf851f315bc63879144a3c7234462094ab23c551d68bf9410a177212485d56bd96e62bc4b5e539f90965b92845ce9127a142567ab908d29522dec9499083212a385c61b8c511fba2bd458591d3260a2ddc8eb9051211647146198c4d18da424c847926726a24a2c67e96532dd24e7cadb950918922b6ca3a8c2eaddf566496b86e3235d5bb6a8f87ad29615bae3c4854d0af151a6a0480fb217e22f43c4843928d159863c99660a72f))) (q (q (ReplayFast.packedGroup 6 0x2ba48c38fdd0f121dfc7d98b0b283e2dec949908327ee474c5bb91d720a24df461c8c5127ca4ddc3078a6d2d1e2b6c578918f14864aacb3f909126da2dcc84091dd25464a7c9509297186a31346368f3b1e7e47046348fd3212641fc93393510b5a598c4698c730d525bfc934875720fa318cb2d8fa9271a4764683902f1a064a6c93593f92b2a5b9c76991310cfe52c2acac8bd2b2a45fc89b5099a13223627bccf631192231446581a322e6236445f86ed1ef2236c0e895bf282603648d855bf9ec6231446588c90346236445f86ed22e63de446d81d1262a5bbcadf80d923615bbe45f8f6500fa22f421c94350bd25662adfcf63119607cc46288bf22e6547c46481a311b21bb47bc88db03a24c547b687ff1f0a56fc85f960325e2234ca90952d248617a4b77957b0372525aadfcf63119607cc46288bf22e6230c79e88bd0c2a3da4adf88d2addf40348689192aa3353b48c94f639ec6546446c87912dde16b445f937191b22314b3d86ed238a4dc4b8556ef919603649705519aa3222fa71bc7970f224c82a8ccf63118a2324b3d9519118e055c91285ad241e38dc7b2807d010641ac45e86ed08725bbc7234e37919223147b19519118e48942d6815720a63fa471b83951dce18344615519918a3d8cb3d8ed52a3216b4b258f6500fa020c03c906b2cce22f49bc86ed0dc6234421c90db2db63cc438496f8ac9754647b188c51192592c21c88bd29f65c3430788c301f6015c82b9572a9f753ec7b180d90405592ea8c8f63119259ecb258f8520ee502491e96d5247e59149bc9006ac972eb45b5909315d2461c7ee88c927ca4ddc8c78a4325563edc56d8af1161a507c5bd908f29f654642d68f63118a3b54b3d964b17c65c3499592670c1e230c58b86212d5e29b4a0e9505260a474c5c1967f160e5a445bb929321024db4a0491d7210647745b9907720a24fdc95192a1072a4df494f9297187230d49a68c531e220c4caf7874b10f6473ca5655efaa32188446d85ad1ec6231476a967b220e5bf42f0887b0af6473c3cb95eeac9753ec7b180d9040553eea8c85ad1ec62314464967b221a4cac0e881f10c1a236c46194fb291222f421c96e72dd65c44b258f852d564f36a5893ccaa333d8c87f4ed59daa54627b1c8c9118a504c7b188c702ae423403e88bd117e374c46c8791211258f4a0495ca9ba7231484688bf00fa22f421c80831eca23247b188c702ae504c6e985192ba65bbc9078e47a1960eb488b96231c8e4cda6e9c8c91ec6231c46580d9299d391e45f88c725ae5bbc9bc86eb1c8e41b44688dd31e320d341c99320a11b23244628f63118e055c7f48f85211a23643c888bf2c7b58f446c508da11a58c484688c511923d8c46381571fd20e547c78e37282622fc773c8c9118e055c28c9469241e3732b18c60d1185483e0e5920ea11b23247b188c711960364a674f63a82623147b18f6500fa22f445f84392b32423446c87910dda5544a1a508d918a504c7b1807d117a22fc8278f650872566425c84a920aa01e4041908d0a32599cae9906b2db623449bc86e31e625be678a96f9284e431c7c28efd10f5423646294131ec601f445e88bf209e232446288bf11963d9403e88bd0872566425c84a920aa4abc468908d2d1a21ec06c8f85213a3ddc46d9631244653c48ba9426ad1b22fc21c968d1dcd423646588c5117e3d9403e88bd0872566425c84a920aa23242bc948f2d1a21ecb22908d26f252f484b91c4ad1b232c42894832db6425e8118f769ec722fc7b188d90f22504c46286ed26e2230c30688c51ec6236446487910dda504c9b888c3212e236cb8680d921393d8e7b188bea95b236ca9390c729da1fe27b1d413118a23247b18519295a5c3499588c32c621884a82930511b65a3421c9521117a234c7c986a90e261edc7c2839510f6473c3fa952729d95a36a568be3175a2dac57491871fba5c3458b930116f62324461941d1616474c5bb928521064fdc849908f24ce4f949bb8f632826183c536968f15b62bc4583936d16e64a1c828937d18724d3428c932b0c424c14a8296312d5e2e0c952929f1d4230d46298f112d2250247c790772d1a495c0d9812b2ae55a3646283951f0a232446d88c328264abc468968d2d724de437695ef29ca5762b5cc8c5072a3e1428c83132d715a3646d834b0772460c78c83e529d95ae646288c92bde43b4b7e887aabdf549caf756918c42236ca47948d0af248fc79b85e10f263c6446894e526f2441a788c60f11923c44a17948d28125a447c74f11918a2324a4486212c623c4443d8f852d725294b2593792d653c4646288c911b64c14a82860f1b06473cac88f112c960e54a938fe529da38543fc8f151c02431aa93d52711913c4646d94451faa46a4a47960f247e3cdc7858f110f2635cc78c919d18b623446209359277235443548c4d1e4230bc63a968ca95b3d8c46281f928d652b4b2c879724921aa446995210c1a230ab2cd4ad087222f47b196591f0a3e4c30688c2acb310e445e88c503f251ac464965920a63e3c83b92bd072a183446196ed24da131c31a9586addb10e445e81f903de1464a0988c511925484a44805711a621ec354860f239e1fd43ab957310fe39e2b2cc0fb0c1a230aa56c8c51ec607e4a359413119252b43cb96d52492502495786a91f1e41dc46888d302ba) (ReplayFast.packedGroup 6 0x231446581a3117e3d8c86992350f761edc46987b911860184992904f036e56ec45e5235a1a6231446581a3117e3d8c95788d1246a548c88d9077117a06ac0af8f65010610e47bb9599204612e425492d72db65b743718f31284e3c542fc900d0746551a91ac8cb118a068c45f92351ec63e14b2794710e2e1c24389871111a65484a4988bd00fa43dc0dd8f8ea92722fc4629493213a469e81191a72a5d434e46288bf2812434c3db87b90f5a234c4619521291d434e46588c5034622fca049235217e04c407a80fd01f61e5c3c888bd0872523c79b8f1921a638dcb2492e526f252f41d08f7720465422869c8c5281248d407e80f5034603ec45e90bf0872523c79b8f190f2623443c88f631f0a593c1ca8181292651c438b92c929ca434c88b52359ec618144614db998b6095462c56ada39e5642a9ec8d30d5254f27bcd563222e55caa1ec8c520ee3e3c7c2943d1f793d8e4628f631ef2231c0cf819d11b222fc465970d0f221bb428c85ad118658f48e290bf2d593de67bc88beabbb43acaee887a9f67234462094ab24e245ba7bccf790b5a3d8c46488c50a323ecca8f8db911b21bb4aff88d30c1a55fc4614db98a3216b446281a312325c349958db91eca01f491a92389b73188446d88c50b5a230c85f951f239236e49bc86ed0dd623448198f0300c24164a6b8f189e07234c35487f09b7316b4461951f0a3236e446995211e0654b26dcc6a90fe13ece7bc85ad1ec6146470b918f15d2461c7ee88c927ca4ddc4628bad1b063f545b590930f2e1dfc8b987910f261e247d98be32e1a4cac46c8d7311a23104585860f11862c5c310819f1232507c53691d311b646a45c18a4316f65a3c5bb935920fe4aac9498adb23ae499cb3f908315e24144848908127ee4df49b691dd26a230e45b992a32542314494f92971e7630d484c96c7239236e4b5993792066503c03094d724523c62a07c8c51192230c3cb879126f24b9c806940f0c42236c3c988d120661b8c8e49099188231345d68b6b162e2ba48c393e526ee183c536968f15b62bc48c78a43255659fc848936d16e61e243bf8fb321024774951929f17064a8494b8f3f238216b476a924b281215cc978815f257a570c7988f1512224b3c1068dd91ffe3c647fe80b11c9a4cd2925c8d318e6523c9c28ffb27e6596c6a88f209dab234c38986a9118a1e5c3c8937925ce4034a0786db1daa1e4c468862111b6426430785ad24963b4c45e948f2dae471c33f9130ad6723147b18f790b5a146470b91732656188446d87970f221e4c46888d912324264b63970d1186183c46496b311922eb47b18f79118a45cc5f185ad2e1a230c58b85192656187430f879111b2188446d819f1706360c6b98fd523524d643cb879311a2246484c8e172d8e36e476a95952dfa31045b58ae9230e3f743c4877f1f662c2ca0f8b7b2526420c9fb91d316ee475c828937d187231449f293770c1e29b4b478adb15e2463c52192ab2cfe42449b68b7321024774951929f25424a5c61a8c4d18da3cec79f91c118d23f4c849907f24ce4d444698c730d525bfc934875720fa0c24631965b1f524e348ec8d07205e340c94d926b24e24fe46138eb51da239ac88384b31f2e19849b593690e721ccc75c8edd1f3221eab63c8c9010601e40b896c69b7323147bc85ad0f2623446dc87bb0f6e413c85a88bc9b733d8c46291732e1a230c464879111b224648e48be3175a067c5c18b6b15d2461c7ee87890efe3ecc5858b1723a62ddc8eb905126fa4f949bb8f790b5a183c536968f15b62bc48c78a43255659fc848936d16e642048ee92a3253e4a8494b8c351e761e4c620941f16f64a4c84193f718723144849907f24ce4d446c18d731faa1464995862123524d6446d88d10f2e385c6dc937925ce40ccb8a94d72a725c22b8ac8c511861e5c3c8937925ce4034a07862111b61e4c46890330dc6472484c8c41189a3cfc8e087890b5a5c5476494090ae64bc40af92bd2b863cc478a8911259e083c10688bd1e325b9c79b94b09d9331cc469948f270a3fec9f9965b1aa23c82b8ac8d30d52230c3cb879126f24b9c806940f0f26234484c8c41189a3cfc8e087891da65c52a07c8c5087215dc26388bd261a03eca074ed391a61b6c9bc88c5281215cc978815f257a4c34254917f2c2644dcb538f5d117a3b6632c8ed8ae2b31cc469948f270a3fec9f9965b1aa23c826dcc7970f221e4c46888c51ec6236448c8f790b5a14648b9932b0c42236c84c970d1186183c4648db92d67548403095392d66445ca0492c92e2a4bc26dcc8c9175a3d8c7bc88c522e62f8c2d6970d11862c5c28c932b0c3a187c3c888d90c42236c0cf8b831b0635cc7ea91a926b21e5c3c988d112324264aca8db92dfa31045b58ae9230e3f743c4877f1f662c2ca0f8b7b2526420c9fb91d316ee475c828937d187231449f293770c1e29b4b478adb15e2463c52192ab2cfe42449b68b7321024774951929f25424a5c61a8c4d18da3cec79f91c118d23f4c849907f24ce4d4470b88d318e61aa4b7f92690eae41f4068830918c6596c7d4938d23b2341c8178d03253649ac93893f9184e309475a8ed104423b4c43d8e6b25ae441c76484b31f323e5c9b788129cd710e491d8daf1cd639cc8964ed3a39e3b7497e8ed31bc255aaacac8c50a325bf43c98c4116d6)) (q (ReplayFast.packedGroup 6 0x402c469952d2bfe068c0ce9315118e17a4abe92c7117a13f485555ff91a61e444628fd71eee49347f49409217e422446188bd00b242ac06381a70c062322962c791117e23147b186ed1fae3abc17385ad258a57fc469945d03ee4cacb019215118e067c43a963cabff1edcaff545da58a16b445f88c51ec61bb4757906b28ba22f48558eb703460674463957f0c16230aa2ec7911e7a498c46194092a02494c0fa8eb6a58b16b43c888bf118a3d8c3768fd71d5e0b9c835924d1fd2502485f8dcf24c6446446188bd11a23da43dc810529b6234c83780590412433c962945d25963c646da967b227243dc6e4970d01aa07c40fc96ef119206cc724937120ce0f1c82f56ef8bfa230ab3dc60b1185580e1fc8fe12e153abe3c888c51ec6408c45f85190a1e232c75788bd00fa42ac469900b0b4e230c17391369d5f22fc28c88cb0f221bb4462902308723cf4461946b1d5e234c3549603233a59ecb0b819d262a231c77d88d329d21c4c8bdd22f1ccf3c348984eaf917e1e4479e88c30a1e408c4628f632a023abca09925302f659ea757cf6305de1e4445f86ed118a3f5c79e88c306ee0fe480090230a1e54047b284392b32018496c8519119651ac2858517286a5bac85f91930fe23abc7878e67264a1a8c46f81bd119213c48bd81a3033a4c54b7788c6a2f72314b0c911b257a4ca2805c6a928d61fc2a8ad43129d95516383870f228a55128f0cfd11f523414acb8d011f5e47627fbce131e2952264a9932ca717117c9c7932ca357236c8d594ecad273ea4aeb5545917e5514b4954e7a08641147f851c19e7e4702a49c0791f1d3d8e7b185ff1196036446588c528d622fca4988d90f2258f440086ed29ce2314465938b28e21c2438994891fee234c83580b32a421d348f09241228a5454970538b919623149c591b129262364376879125c206744638f7b11b607447b1963d0ffe200498a91ef29ce1814303895d20163d9403e817b20d645ecb7794c3117a145c2d284392b3245142ef953d00c24bac97683751fde4ca417284f325b1402e46588c527164b840ce8b8316d63d8ca4988d90f2258f43ff86ed118e53fca058ae9230e290c8c78fad10024c5440f950d25563edc56d8af1160e181458b936d16e64a943038a6d2cfe25745f291b11ef6236c0e88bab1fba2c2c7e48b7723ae41449be8d831ae23f548d4935923de539c8058d5128363c846a38d4527e61f6c3ec85bf0ab2543cad884b3095a237c2c99442a0172eac5c18b6b281642048ee92a11e764a7c7508f3f238230d462788c7230e3f74585941f16f64a4c84193f71872314c849907f24ce4d34805538ba92623643c8963d0ffe3e14376931529ce23144658f63282650ec92090bf2716464ca0d88d30d4654b403095211e1e15e491195a511b6214c3039107118e06740eb8f76a20f23142f185e90bba5bbc88392f121ba142c0dd910f2309539e7b1860511853a0e74194e6a01755744698c732cb64e547fd90172b61524e7b185ff29254b96a1392e520162342a49c8c51196524c06c946aa927524c45f4e5d9cba234aa49c8c52926231c0cf8db321fd5a4eacc9693220d36ce46580d9282636cc95788d1118a524c463819f1eee534446d94852bb63e4c88d88bd031e509c84491930f8e5242aedcf632926231c6d988cb28264abc462819f1eee533ca6888db0c0e29b45f28b8516d6424c5d5907f24ce517c95991ef2bb62c5c6208ae91b063f547c2964f07260e5480494710e261c44a44913711a631d496696691eca22f4a9093772b32290cb75968f206e406ca6494cb1f7e2b6c82a967f1eae2c2c57894bf094a42445bd91d327f24db49498b7716e6420c8eb92a527ee414494f935126fa3a8461c8c351f4e31446268c49251631b4634916f251249a49c68fa923b2341c9aa965d1ae61bb473f92d6a90b524c46388c5033e3d8c85f9485057a38daa42d64f03025222aedc6051ec536ce7b186051185524e7b185ff11962314a499413034643faa49cf630bfe231446581a321fe231446581a329261eec3db946b11a6035406788bf0f72230c0a880612a423d543d6904f0f261e5c3c8948f117a2344a04807d04124c947c78f891f1a36cc6e395db04ea3b5ca425493917e232ca4992af11a205440a995bb21a623140d18f63234e548c88d9077117a4af46df8f65010610e4b759599097212a4b7e968d1bba3ddc81191c52db65b749bc86e31e62509c71b8f15201a0e8c91c95469bbb566425c84a920aa51cc25692af11a247bc0c88ddd1e623c5415a8e3724921fe4a0d857b0d463c3c8c2944389de4ca26eed599255e2344b6d91451002509c806911d0ae61d5492456fd9ec6231446581a3292656ec0a98151255e469ca9188bd087241dc7b29599097212a482a947311a215e415e9644a34f3d8c462964f07261c24389871111a64514a9091a71eca56628d3c8c50e26234ca9080610e221c2438b947111a2068c7c794892592408c06791a72dfa22f4a0c8f8926f208240218ddd1b625004a2195daa9273d8c30288c2ab7722fca0488c51196068c7b195bb217e03d407e80fb0f2e22f48448439291e4e1479b8f19292638dcb2492e526f20e84a8488db29761d0c90b549381f622f4b2781810e121c448d39488ab773d8c30288c2a46b46d44049144a1a7231446581a321fe) (q (ReplayFast.packedGroup 6 0x42fc7c7930720460364488932b11965a5c30788c92d2a055c7ae806100ae231c46988bd28c6178c2f387b7276e10e4a74858521b614e48e3841f1e361c2c7869308a60f4b149a488ad118a550c46987b7276e1fc4867955528e621ec464887d02be54b68ab88daaa0317fc9cf954baa962322b4ad2c903664c92b86cecf24a13d8e85f8f8eab832b6c8e652a9a2de4aa2962c8b3118a4b1446c95c12c36231496288d92b82068c7b1970d11853d8e4628f63258a2364ae081a3119622fcb4a95011c2e067c463932b242a188446d838f286254b43dd837706e60dbc4698f190d520e84983552d85ce0fe2ae0d5c10b4e2314ae0952d0f2e3da403e88bd1e0e22fa7b4cf692b8254b44628f63258a23641c79077241238ccb5f94951fc22322b5fc7970f765afc1a59486ad7f5afc78c4fe18c0a5702a4ac3f907c23c64a4a87b9255d5afe1b696be9ed33d8cae0952d0f2e0bbc7b488d2ab8354b44628f63258a23641c788c32b823f84a0996df1efe38ec8b288c923e64f0c78c8e2d0b5a4ae405b96169eff23147b192c511b20e3cae088bf2a02509c8f588d126f23dfa8b2cfe128265704461952d118a3d8c96288d9071e38ec8b2837306de3c642d680f52cca585a8b2d00d118a3d8c96288d9071e230c7c988bd2b8222fc21c807901063d94a8091652dbe23147b192c511b20e3c1fc8fe111863e4c45e95c1117e10e403c8f652a5a540479895f507b2487c9e08e3b2826231478c8e330b5a47d488d92ef2c2e47bc6e5818f1bc55b7e1738f629fc323147b192c511b20e3c4618f93117a570445f84391eca54b43cb950105ce3f84b6f8e3b1c6223248f993c31e320d348c092d6adbf3d8c96288c511b20e3ca8095c1117e509c8f588d126f23dfa718d52d1c7640347b192c5118a23641c7950111863e4c45e95c1010601e445f84391eca38c48b2cf15075a0e8c8b286e325ad38c67b192c5118a23641c795012a5a230c7c988bd2b8222fc17383f908723d9479895f51c4238c49e0d3c12dbd38c678c834d1c622344b3088d300c2439a9e1c36f07c20fe2ae0d5c1282616b487f55c1918a3d8c96288d9071e41dc461952d0f2e42fc45f552d918a3d8c96288d9071e54b42d391e9264222fc78982bd11a13c4e22087930af154b6a8088c51ec64b1446c838f26424de446191c52a5957d61b795f4aa5b54b4a0985ad21fd54b64628f63258a23641c79077264222fc46292c511b242fc3c982bd11a1540696288c51ec623641c788bf0a32232c0d1950123d254b478988d32b822344a13900d00fa22f421c845f278619543298f652746408cb0c941312961ef48b08f6d2d8a232499e8eaf11b6231c85290191d15458678988d30d5254043de92c5118a3d8c46c838f117e146446581a323d254b4ae088d1284e403403e88bd0872117c9e1865500f2020c7b293a320463ddcb0c94130a16145c09a953f22c251e4ab74f13918a3d8c96288d9117e4e8c1c785191196068c789900b05de54b403e88bd01063d948118f772a0247a4a0987b925ca52248b0d5a10f2e42f2a44c8bd0872146446596192826142c28b850f204652248a586051191595eb2b88c6a91340344659489265a4b6c46491611d4e39c499e94bd0b0e5814a588e5e9e27231495e88bf2046146496288d91196068c7bb8f63071e54049d194130f724b940c788c51ec6540496288d9071e54b403e88bd117e146446581a323d24e8ca098f132b421e5c85e4f13918e22fc46292c511b2146446581a31ec654041c787b92746504c972900d2c3246d425c84a9201654b403e88bd00f2020c8f490231e2a3cc478b8f13229618144644f1380fa22f421c93c329124cb432d88c9267a3c4a805cf6305de231481188bf0a324b1446c88cb2746143ca80838f027604d409c83f92a7e4b640dc8605119154b67b188c5258a23641c790232a0222fc28793a30a32232c0d191e91eee54b44698fe9257a41dc09a96192826402c88a87bd25ca1e2471b9649031e381488e912b28b554b683b81351fd2504c17794972a5a42b40d387bb1eba494aa80c8c5258a2364a8093a3117d54064619023118a3d8c96288d9071e504ca8088d3117e146428785170a16232c0d1946b2c321aa48058f931eee4abc3cb87892c9238dc45e92e511a2568421c82bb27aa3d9403c8f151e620b6cab7911b026604c41fc8e2325b155be46992bd031e4474463956f2b325bc489853d5a0ee3fa409890ad21ba0b6c17691a0aa03504c4619023118a3d8c96288d9071e0bbc1bb806107f2400445f85190a1e232ca8092d9034651ac04180791c464f5478a92e52b4247fc3cb87430fe13a968528f0f1d4a4472929d48911914e8e81185192c2d3c4e7a58f13274544ae89582ed08c63d7489590dd05b646828e5c8c5033a472a7b6c54108be5222757c8cb033a533a987c8c7261e3c6aa96cfe907f206a430288c8a913522446152c5a58a232c06c952d0b4e230ca0992c511961e4445f88c51ec61bb47eb8eaf05ce41ac97091b12c2e51ac7b6819d23de4c5443388c7103e206446d81d11192494c46986a92a8a22f48f3919101f6015c89b837325e2526438a92bd265213fc7798feeaa8b234c21c954522624b5c3ab8edb238d494e46192532a425024b83552da58a232c06c92c511961e4445f88c51ec61bb475782e720d6) (ReplayFast.packedGroup 6 0x183cab95209916241c27e3c8bf118623149318f392a0e236c96288c51f8e2464ab392f102be17fc4644fc78f2222fc92f88d31f8e541c46d88b1258a231490488d122ae3ca473e8f8525e2057c2ff88c89cfb53a421c903928c6435491786e10f623c5c3858e7ca41322fc92f88d32a0e236c45892c5118a555c7c292f12706455c0af92089f8f541c46d88bf118622c479c92c5118a231c7e388bd01f6015cb4e88d122ae437c30790dc9f8f231445f88c324c63ce445f925f11a640e446288c7033e541c46d88b12d3a4f8c4688f850f224b148ab8df71be23ca48ac90e321aa3b342ff8f171f8e1c2c8e787b710f5541e92f88d3219e5b82b4ec8c5033e4f8c7c29556a4bf230c307955cac1f22c486787910b5a3c127c1c7ff1f055a964628f8510024bc4ad796a4ada7231c40c862111621e442d692b7276e5b4c85256e191625b829e9c2e500c2031a8f4c4031a89577e464915f2b2251c4aef51198c1e557279ccf39223247a445f93d31196231406c8f7723de43fca0987b9115a42243c89193117a583c03e8f931fd24af492f88db2d3a1f1c4648f5f1d5e231c9e784c729bd497e88c93d311960364b2853d38c1a446645f8f39258a23144618f93117a446446590ff01b2504c21c88ad0f225baca359417217e1fe492190cf20ee429403c93d2a233231488c8083258a497c48890232a0e22fc45888c31e72498c88d906f20d616b48679349213f44a418f5119917e3ce446188c524c641da9e8cf65117a10e49e888d10de25b043cc9119213e450c28485152a06168c2288e6327754c0e88888c69c0710e44699039118a01e47b288b1258a236c8a691572ace0c6c18c88d122fe4d2470196c10f323cbc8a185152a064c549818eff0d3a39a47ca9373105e3e6c2f495530b4650d2ae8d17f2751497ea8388b11e72230c7c988bd117e4b14462926320ee01e42d6906f24be433c9f393d391b645348ab900527a5552e425884d2a95541e45f8f391186541c962891101b2408c45888c524c649543db90772236495ca0988d301065b048949697265621cc46888c9224609e40da831f2ba24d2481f5507917e3ce4a8388c2a6131e5cb655507918a498c92a87b72236495c469812b0c1e0b9496c81b30bfe2322a96c15f1b8a232430395729e7322b44628f390302502445f952d11964b1406c950711861ee47c28f7728ae231c8f790ff28264c241e083c3072a4e2c18b831928e20b94afc947311a6594430a948311925a2c46d88d11fd6409445e9171291e38240229117214e00a4ab95025918e40e481296c8a717504c86787910fe150f6af891449e7354b446588c5258a0364a8388c30f723e147bb9457118e22fc8f790ff28264c241e083c31e723e3c03c807d117a50f418b83192ace51c4172917f11b65aac46982f91fd620649c5938f263e4094752543d8f7250f279cc8c5258a03643dc9457118e47bca0992bd287a0c5c18c947105ca57e4a3988d32ca259ac464968b11b6057c9e7917f228a382481c9171117950f6a0990cf0f221fc2a83c8bf2a5a232c46292c501b23ddc8f790ff28264c241e183bb1f0a22b4863946b248242fcad487f9219e55544688317063251cc43d951105ae2324b3594832566234c84e88c72a0e236c7c7943d10324af4a6f8f39236954b645f88c50c1a230c93192c52a5a244445f88b126120f0c462839507260eec46193dd0b5a41bc92f90cf063e44a47c7807d229a22f49f388daa41317fc464512981b2408c462969726562324891815f1ec14ffe18390cf01b2408c462969726561fd446491232a0a236c92c93feaa27036481188c52d2e183c99588c92ae6443489181b91cf14f76962891101b2408c45888c50f6e495492b87ad0f66234ca09812b2d2e183c99588c923ca3ff408a8f351e364f748918f8f2a2644a29eec8db223e4ffc18f9259219e09e49ee87f2aa5b22fc462952d24c618344615263a81203ec93188bcaa5b22fc98483c32a5a1ee4904552d8f2216b445f88b126120f0c46283951f0a4b14837925f2b52433caaa88d1062e0c64a39887b2a220b5c4648f0b11a6541c7c790532a5a057c4638847223e48caa83c8c51eca01f48a69207117a236c797843929d240e49cf94912a0e4292904c8c30f2216b445892c5118a1edc46982e52a420c5c8678f04a60f17fc46453a18bfe232430781b925a54c269848f85274243fca0988bf260e230c456879121aa438c9a49208a9273cb48a25307a1fe504c46580d902661e4498353a18c1a22b49848e350f763e1496288c5118622fc2d6879121d6497c85f90d521c64e849a4930720460364488932b2d2e183c18f910d1112232446d914d1f1e54140ab94ed118e06e42f1957300ae50d445e5307915a438c86a90af11a2231498394931ed154b637485ff2a5a2322983c8ad215e234486a930721c55b96b3596e49e4f438c92194c5102a3c9aa96d2c5118a057ca80952c9e4f5aa4424887aa6134c24a0985ad21fd4c267c288bf115a42bc468879121aa4d2437490eb21c6231490493091eca020c03c807d02ee22f421c8f692046036499590db119644342f38f269ed34b149a488ad2a86234c3db93b70fe2433caaa91571ed221ea904c791115a1ee4aa691930fe2555443d96511ed321f446d5309915a42bc468879121aa1b8487188c51186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fc220920b0fe155de45f84410f22504c920920b8af651fc7fa96e58bd255eab39d5071196036446188c528d6433c92091b123de3ce43c8819d118e22fc0d1913d2ce620647bd87c70f9a4adc80b8f1b262e407cb4ec4c7291959ce7ea9507118a4b1446580d928d6433c461913d1aa249048d891ef1e7206745c18b6b15d2231c8c38fdd162e4c045bd9293148622fc8c78fad034635c45f28d8319fa236c8d4907d03a24d644648bab2d02420c56d93f715e22c348e98b7723ae41449be8c392ce62344620827918a2234c639969d0dd21b84a8692ab0c0e2574536967f21224db45b992a5253e3a8461a8c4d18da4a24b7287ff10663f149059576adcb23248f788c72dca51cc78b95b128e2170489b92d3117a13b4a748e98ad3b3ce44629507119606745c18b6b162e2ba446391871fba22fc8c78a431f5a4b1406c88c328d6433c92091b103a22324b408adb15e22c348e98b7723ae2f949808b7b25262eac84193f720fa1e443f8913d1aa247bc0d18cfd2e0a435498a8801103e543478792ab0c0e4e545368c6b2cfe4f469448fc4ace73f54a838be5258a232c06c88c3118a51ac86792412362236c0e88bab1e7206745c18b6b162e2ba446391871fba22fc8c78a431f5a2324b408adb15e22c348e98b7723ae41449be930116f64a4c84193f7034635c46c191a926b241f43c887f1227a35448f78cfd0de242bcb399705262a200440f950d25563c3c3038a6d220a59fc4698c731d0b4e547e2960198d64a22787c8c9118e3c5c2e088c9118e22fc78b95b1228a405c787960110a63a12a83c60d1e72541c0fb92c5117e035c0688911204622c446288c327a25a747b2807d015e22f4a54921f238a10e49a490db063e23148e286e9119201f445e817100f2020c3c885ad2656385c31096a121864cdc4638e1d273204448d79207286a4cc417a8ec2a953541c81188c5258a22fcb4e93d11222236c8a6831f269241aaa03c6f10f323dea761c10d11b95a769e888c3258a541c45f89111e7207dc81188b1118a498c3c885ad2d2e4cac70b88c92d3a24640cf83bf07964bc48e488c7063e448c894951f259e3b0c4689407041e083446988bd2a3210e4a5491cf24721b8441d8e9310f53b0e45f86f108823b0ab4ecf392a0e07dc45890230b5a4cac3c888c5118622fc931969d22464bc47c290e31112464c9db925724aa5094469812b29e55a767ea8f391162541c81192c5118a230c45f92630f2207dc2d6932b2d3a31044688d712d2e2324a0e860f14da35449e88b17148624446c188db235241f49ac8ecd230e3ed445e80572ae6479489a809d063e0bdc88f8f8b041e15ec8c485e31f0a438a7dad2c519fa2daca1a8fb50bca2e0a766c8db20464b140fb85ad26565a7462088d12d2e23243078e1711862f8c48888c5118e245c9f18f8521c643547669349063e0bc417b8e7b117a4fc402b91e723224954a7c95731ca238d40de91ab0ff14fc65d68b6b162e230c464941d1eae2dec53693e526ee5a3c5748fbf1616474c5bb928521064fdc5c291d720a24df461c8c51258a236c48888c727c63e1486a934927e2438c76696a120fa424c847926726a2354452188bf01ae034467e93b10162445c6fe8f8b1f1a3c14a12857b27f623743fc8eab1e023c846ef8eb126ea2b4473a8e772726534a73dc8c70b5a22fc21c94351cf63aac78090db1d2a4dd2b4ec8bf2d3a55c446350858232421281cc8bf207245148e390daa7a322fc46293d100fa3f1c45e53d19e72230c4628791117e4f4446390cf116241bc2d6951ea7a322c44628fc7117a03ecb4e88d11e4f09e479388d2aa0f1834a8393d128ee4014b6988c500fa22f446994e9117e01e496287910b5a4e0c8ab945127ce42eab69c8c3258a0b94030860f1bf14016462950728ee01e445892c511b645348ab900511a2234c3cc9070a8ef2314a83807d117a3f1c45f53d18f222314a8388c71e7222fc03e88bd11623f1c9e888d3033e380c77fc5ad27ce4eda9e8c8c3258a0b94030860f1bf1380e96288c500fa22f47e3843900f222c446d914d22ae401418c88d31c064d249e894e90f623bfca3b4fc78872583aa83c60d118a230c45f92632a0d497e96282e1056e0c5aa83d5071e7222fc92f88d3118622c496288c51f8e22f402b96d31232067c1e592f1118e4af48918819223a15942ac96a92dc20c5c18c947105c25404a6f96a528da20e443d550191621ba441d9500ad4b206446294df108e5a94a96911eadc3433cb7056d3aa0e497c46996d311863f1c45e80571e7222fc92f88d311625a7446885ff11923c9c7b487970c1e437486f88d1258a231486e9613226a56cc18c4f699e7222fc458969d11a2541c9f18f8511863f1c45e8057205a438c7b490df0c1e55ca7b4cf8511a216b47b44f27a19e5b827e3d5071e7222fc92f88d311624b1446290391f8e3c9c3108819241224641e592f1062e0c64aa582e12b5e40d42068409223e17fcac852098f22541c79388190c424b1492f88d31f8e53a445888c51ef6438c9a4831706320b84b52911f081a10242ff95909e4f1e4479c88bf24be234ca8388c727c63e14462819f11624b147e394e9087240b49a4831728e216b47934fc7a19e5b82a83d25f11a6236ca838fc71cfa23443cc92089cfb230c45e8057118a03ec962915721be) (ReplayFast.packedGroup 6 0x408c8608f4d117e1304b0756899186031cb4481b3282650e499256739e4e234421e960eaa0f0dcc1fc4fd587364bc2822d04525f95976b2e8fd4a85350a47ea51a9a3523f527d1cfa31fa93ce696288c51e72541c46580d9117e59cc89c86f10dd24d24468951111a61f1492e808300f201f445e94e9115a231446588bf087223440ce88c703464b1406c91ed22ae390a92ed673258a541c46580d9118a3ce445f91390de223449a4951111a61f1437086e903460674463925d11b6227440c91ed062e51c430288c924be1e2c41b939f10f63c5c42490172a16404292fd2c511b6232c06c88d124be0c64ad788c71032227487187ff1fd647bc87a960928593fae96288cb01b2234444e951111a61f148d894130ff23fac3e39458a4bb22b4b3992c52a0e232c06c88c51e7222fc89c86f111a24d24a8888d30f8a47b48ab925d261e20dcaee525d83a2181446451eda19e47b2987d673258a541c46580d9118a22fc89c86f111a24d24a8888d30f8a46c4afb91572bba1ffc98755dd8f8a185430295dea61f3f544628f392a0e232c45f91390dd21b8437888d1258a0364b3993492a22234c3e291b12bee455c7948f1706320bfc18b947128263c1c45e907d18820674463918f034635c45c18a4317ca360c98791a926b257747c2883324ba3bac7748565279a1604263922b27c149766a8918715d24b1467e8b6b24ba5164776957527e60264790860523bf18548ef55dd8ff257743e59452abef433c9245139ace63ce446295071196067446388bf034644e47b2807d02fe05c445e93e10872450c3c895f712da42a289cc8c51e72541c46581a3033a231c89c88db113a1e447bd5139915a3f544628f392a0e232c0ce88c7034653fcb39970524ba4b1483e9187117e463c6b88b8314862ba406c8be51b0633f45b58d510f721e442d391ed1e7a3dec3fc9459219e22f48d487cb26b23514790913911a659844688c4124be456430286151192445c8ef5139918a0b9430a9138ace722b479c88c52a0e232c0ce88c7117e068c96280d928d659cc041807d117a10e49a986f10dd24d24468951111a653a4b1b8e42a85b405c425942c9c87236c40c88cb0f22438c9119413236247bcad8921d1c8656bc18c55b18f8e1f3491756379faa2314b39807d117a3ce4a8388cb258a036445f93530de223449a4951111a653a46398c410dd210e40418079289251ac4618a43033a231c8c78fad230e068c6b88b8315d22f946c18cfd16d6447c8ab9637219e1e44a3880b9016a490489e913114da29448d88f0d2d1e4aac8f781d1202e48bc56d88c92b621f34578939523523f149ac5353918a3ce4a8388cb033a231c0d1935311b61e447bd5353ace62c5c7ea88c51e72541c46588bf033a231c7b2807d117a10e48a184a9034653fcb828083258a01e4a248be516d62ba48c38fdd26022dec8498b8325264a0c9338a43231e3eb46b880d91b0633f46a887911ef64c549e3922f235217a479893531dda4d64a1a95cd27e63c84a098fb723622b6c0e88af111922eac586940b0c0e420c8e98b0714da4fdc5bb936d2cfe379ab39cfd52ce64b14a8388cb01b22314a358be516d63ce4574819d118e461c7ee8b1726022dec8498b8325264a0c93388c3148622fc8c78fad034635c46c18cfd0f223e7ca03881922663dec4688c41256e1ba49a4925f2a860c5c18c96e911a631ccad7930f2cba52ec4648bad27ca507484192ab16164fdc7db91d326a22b6c5bb8af123ae2c1c828936d26fa2dcc61c92a518a24a7c9458ea1186a56248f19395231a45fa987c8c710321e4496288cb01b223142069157081246c4ac894130c4a1fe47f587c7261d3e7e4628f392a0e232c3c89673258a0364a3588c3033a231c45f81a311b63e7c86a93152a1a3e142f191092362504cabb90bf286a234497888bd22ae015ca964f9f9faa231479c95071196068c6b88d8323524d6496288db20fa1e44b3980d928d6230c52188bf033a231c8c78fad230e2e0c5748be519fa2dac37886e90dc24d244688c41062e544492f915922ae51c44698c731f3e3ca49558f171f6e4e5456d8af11f8a07440af91b1282642fc9788f8528e65ab443d4fc59fba2c5c9808b7b25262c348e98b7723ae49fc9fb8d51118623245d594730c0e41443ff8a6d26fa59fc61c8fc518a25802a86c8db118a3ce4a8388cb0f2259cc96280d928d6230c0ce88c7117e068c86a93151f0a54340e891b1282655dc85f88d125e2057c8ab550d9faa3ce4462950711960674463879103464c5440f90d5100253fcb828d711b0646a49ac92c511b641f46a8967301b22e0c5b58ae9230e3f7458b930116f64a4c4618a43117e463c7d68be519fa23245d59681281654348418adb16164aac9fb8af123a62c1c5bb936d23ae2dcc82892a526fa4a7c61c8ea1186a314c90588d11882455c6268f2918da3c5c3038a6d220a59fc4698c73272a4f42905cfd52a0e2f9479c88c5119606745c18b6b15d2231c8c38fdd162e4c045bd92931756420c9fb81a329fe5c14464940b1616474c5bb91d720a24df461c88bf231e290c7d6968115b62bc4583936d16e64a9494f8ea1186a314c3c89315103e4354400950d255635c46c191a926b24b1446d907d1aa20364a3588c319fa482c3038a6d220a59fc4698c730d4e44f47428f0ea417)) (q (ReplayFast.packedGroup 6 0x4774840967f2b9a4aac6f9944f145e594c92886530e36483c26292b4ab231e44ac8524d918a49343108f609dff236c88f831f25fa433c13c925911a61edc3fa5591ab22504c9628eff26923ce417388c51e4e3ca480095eb11b6228c2d688cb21fe03640ce831d2362231c70191ef244157ae77f88c51e4e22fc37888d101064b1403c95911e720b9caf580d90b5a232a794cf291dfe231479388bf0de22344374807d117a020cac89413258a4d2479c82e707f222b43dd906f263a232c87f80d92c72586c0ce88d3118e10e4a748e42a63b16b4ac8506f9e524b1479c82e7118a0fe43dd8eff1e4e22fc37888d100f2020c9a4914d2bd60c7c06c90cf20de232a794c8c51e4e5644a09817f0b5a43fa793d59128264b1477f93491e720b9c4628f27119643fc06c961b033a22fc18e91b1118e1bc4374963923de23444698f292002101c46d88a3103247e492d931d1f0a1f343e3872f2b5e4e748a293bd259e50549e795c70aea083c8454f29ab22231479388cb258a504c87f85a711863bfc79c80d9117e58e446991b123de4d241738317219e0674463961b0f6e3ca41fc88ad06e60dbc89e917b25e2421c46d88190f8e4adc7de5087a3de3bfc79c80d9117e58e40e89086a2f7234c09e80f501f642b478c88bd0e3e3cd421c94e922f5421e4648f39258a3bfc9a4908705ce58cc45f86f111a20c5c86788c71f164c4430388d3117e1bc446886e1269223148569137232e3d7445e95eb20724b3c7608ed8a623231479c92f1257a4b141738eff269258cc84386f111a23e2c46484c509924c442b78607258a3bfc9a48f3905ce2314856919727de41ecaf54f299e4e232c4629591282643fc0ce88c72c363e148fc88db1dfe231479c92c52b22504c79388bf0de2232c87f85a70dd21b840be839d11860364b1c88d311a24d241738317219e586cb1990872bd63e2c7948f17115a232c46290ff033a231c0be8f85227a518c7c288c307e61c2c97591e7227622f47869201245d3c9e2d69591918a564403e88bd1e4e22fc06c88cb1e723f7cb4b88c91e7a0f6c46d93e710ee1fe279ed2c51e4e03644658eff20463f7c995910d2d2e564405788c501064d2479c82e71e7a427c86155919e4e22fc06c88cb2046231479c8fdf2656564490a88c707da4f8c85f860d1185564679380d9119622fc8118fdf26564434b4b8f3905ce2314ac883f90c1a21dc43a88c30ff242fc1b9907725e2448ca8a900d077e438aac8d2c51dfe4d2479c82e7118a3c9c45f8fdf01b2232c79e831f20464cac88696972b221bc44688f8507360e741c7911f2252438c46d90c32346403440c8889016246ec46393b722163754b3e4f27a58a3bfc9a48f3905ce0c5c86788bf2c72234c3db88ad0fe13cf686788b910ee1fc2837c8b920dd54ce462940901f654cc2bc4eff8f22231477f88bf00fa22f479e8f269dff1e4477f9263119603644628e7d25c640b40d192271eed40b679c8eff25c60f6c46d887520594b8e7938605119139f679c83ed1dff1e4477f88c724c6232c06c8f271e720b9c4628e7d25c621c430a887521aa211c8af924f03464fac8068fed07ad4b8e93188cb01b23c9c79c82e7118a3e141ce838f205a4b8c46d81d1267a470c0b9911f22be180c7ad4e7d9e4e18144644effa4c6232c06c8f27118a3abc30288c8a7af22747bd52638c1a3c9a701c8c505e60be4903524da21a185cac8503b9e2e125c81d53899dee4ad2afecff524354ebe0b18f18a5072c5c57491871fba4c045bd929321064fdc849928324ce2c348e98b7723ae41449be8c39269a230c90094c9245e2c1c7fd93ae9f1710e445e80571f16031a970d57b228644dc20f88bca7b312ec97f55d59e424d648d44f27915a3c9c46580d92baa4f6446188c528d622fc9709173118a3c9c46588c327b2575406c946b1e7222fc97081a310ea4352970c8c51e724b1446580d905ce0c6c9708f93282622f48c987912bfa42fcb75924327124932aeac8ad2ba94686a8188d2abab3c9c46580d9118a3ce446190cf28d64904b0b879110ea43529ecc8c51e7222b43c88fd69e4f1e444618f2727b257548d088bf118a408c8e280d911623ce41738e030f760fbc1b992630b5a4bc4b4b932b1c2e21d4891943121aa0efca8c4e039162230c462926307f24f8c97888c7242a17fc99588c928264f2a8d0c8c511623ce43c88fd6abab230c79393d911624b1479c82e7118a0c5c1e595d5117e1e448d0807d238a380c45e850d27ae3bfc46951a1918a4b1479c82e711863c9c9ec83172baa468445f83cb1162498c96282e7117e4f8c4638f7b11b6455c73e9197087256aa8d0c8b10f223f5aaeacf391162230c79393d9258a0b9c18b83cb11a221d4aea53d9918a4f6481191c5117e46849319076a34322c479c88c50f223f5a9ecc8b1258a3ce417388c506364f6445f91a11f2622f4afe95ab27ae234c91f914d11b61e4477f523f9f2622f4afe923ea3433ce445888c50f223f5a70acf8f25a638548d053d9a58a3ce417388c511a21e3c7eb8f93117a57f491f91c5117e56ac9ec96c11bf204f41fc523fa0ee502491f53cb87f206d497756c1918a3ce47eb88d105ce49347c996c1117a4f641fc93a706ee4f2a793c8b111863ce417388c50bfe23243c88f271fae2344b3988bd00fa03ec02b92f12d12) (ReplayFast.packedGroup 6 0x4f94955967f21223f245be929321064fdc5b5909320fe499c5bb91d720a24df461c934d2b7a3d24b718d73258a33f40af81b9036a525c9698afd11a60b8417396612892360c30688d11882230c58b904918a2534cb2e548fadc6564446c88c520ee16b471b88bf217e183446156e3a232231c7a4959111b223147c28393071e246445a860d118616b4b71940901ea03ec45e95fb2d365baca47938511a23cdc7f987ad057a3c64aaa93a529ca236ab71c8c52b2223641c78f49116a24647c796e328d6495cb7b96ccadc7473c7c296e327414466ac888d9118a067c88c8fe902ae17fc4645119918a564446c819f0c1a230c2d69119260e431ca9990530bfe2322983c8c52b2223641c788b51f0a3d248e7860d118616b41ca92c5075a4c1ca99879311a2544446987b70c1e17fc43d88c928e2457ca3a5307ab2223648299306a23316b445a82bd11a2598488c88d29e9322d47a45561917e4d247f692d71e625582b0ad2c52c2a0c5a705ce0b11b1522e7f690c49c170acc8628e0b06393d26ac888d9118a3d24a45902301b222fcaa685ad11865a5c99588c9221a50c489b819f118e188446d95071eaa502407e816f1e265c34b4c88d1057240caa83c8c52b2223640cf88c7010605c4b864f55a91616b496280d9117e5a5c5d68b6b1e92553458b8ae90c1e29b446493e526ee5a3c462959111b2408c461932b226e067c463918715b62bc4521918f255659fc848936d16e6507484091dd25464a7c5c192a1252e188446d907d19fa2f8c7ab8b7b1f7e2c2c8e98b77250a420c9fb9093211e499c8eb905126fa30e49a68c351e76314ca5c91a9221a50c44888d7325e23d5446882bd2066541c45e8057234a544aa83c5ad1aa210e4b7396eb27e64f347908f3726b23c64a838d829eab236c46288c328622324ac888d908821e4cb308f5511a643c403090592d2a0dd481e9514a26f22fcac888d9118a3e4c71b88bd217e10e483b91111eca48e4463548b8b5a522c30688c2a91718347a488bf14862ba4ac888d9258a33f45b59093118a2c5c2ff88c9175a4f94a0e93771eae2dec847948b033e068c4638b8317c6183c8c791872526499c53692ab1fba420cb47967f1f762c2c9fb8af3212242048e9936d23ba2ddc5b992a32542475c940929f1e764a5c9be91c11e7e30d461c8c4f18a64d34636928b2b7a44dc041807900fa512445e95b708725b9cb758fcb289e594c8a682bd11b65aec4684fcb9aa24fcc79095911ae6236496282d705ce45fc7f68d8326b250a48d490cd274944de7a488bf118a564446c85ff1192522c0cf88c70346183cade8be3175a2dac58b941d1eae2dec5c1929321064fdc849908f24ce2ba48c38fdd1616474c5bb91d727ca4ddc536968f1486463c9558fbb2cfe2bcc848936d16e642048ee92a325024df461c934d253e4a8494b8c3518a64a2caae88d32cc244dc6f88df51bee057c04b914f1f964bc289bd59111b24b1446882bd2aba234c45f88c52092236c84c8317226e553c8aa88bd2dce486284ccd512b2235cc9628cfd05c20b9c8bf94491b06478ca145049ab22236496282bd239222fc46290332ace433c3f890490f2e1e2484c947522fe5a9c89b820d117a3c64b7395e8ab7b23143db904f11a656f445e548b917e564446c88c51c6e522c85f951f2605522eac888d9258a23147c988bd117e10e4b758e370fe21fe485f9243219e41dc85280792ace236a71bc7932b9e38da7a4c5ad1e91493645f84a9091a436a7a4c60d1e915c36464959111b24434310970c9e93564446c88c5072a0e4c4618f4920460364b4b932b221a493446488c52b22236448c83950726231c0ab948b24a2468c7c091531c7e3ff2926d24d0c423f94a9388da9e93230c7a493010bfe2324462959111b20e5496288bf0c1e44dc8af88bd209e5b9c21c96eb2ca60acc15e941111a205dc0c08ff52ce1594e18b831d219e447c9d288daa6032dac58b8ae91e92461c7ee930116f6230c84982d705ca594c469860f0bfe2e0cb308a6d11922eb494988d118824f94a0e907f21064ddc585927d2d1e474c56d8b7715e2475c583905126da3d0c5b99351254a4a7c7a08c3918a24a2c45f918f1c0e45fca558c33276a4a5c95091dd210259fc52192aa9c0f2324462959111b224641ca8df500f2057c04b914f1f963e3a9dad59111b24b1446882bd118a0e3c17288d30f6e360c48c83951ae633f4a24917f23c65974ab190cd276959c6b389250ae1b39e48614f4991862314ac888d912320e541c992c5118e594c7a485ff1192055c0e5948b21965c349288e0706393d2646188c7117e594c5748b85162e2314ac888d9071e360c1ca83931aa235cc9628be30c1e29b489b88bd1e925baca6494cb0bfe23240ab915f29165124a27911f2852380452195cc9c03231448c83952822414c70090c7217d594e462959111b224641ca839305ca234c2ff9661119223440ab82bd2916431c86295330696414c7fe80b525f5522e46483ab075a3ff4a4556718f2659843f888d324ae0184b38544fa7520c7446882b32cc2598c46955cd975a2dac7ab8b7b2526420c9fb909320fe499c46493e526ee5a3cae08b0b23a62ddc8eb905126fa30e49a68adb1eca23140ab959111b20e547c292c519fa2bc4583936d16e64a9494f8ea1186a314ca5c8f3b2542))) (q (q (ReplayFast.packedGroup 6 0x236c2bd88bd00ae42744648f8f257a5574a3f8dc50c0e4372a3fc8c52b02232c96280d92b2223640d188db29a2231c2af85630aca527cb0b941311861e4ca3f87f728e2427446488d302a60e541c98f7723de45fcab3911f1e5e558c1d18de925f2473c30395731f823b9432292f5257e3acc3f087e526e63e54118822f2de53f063c987f71192234c80b8f091e1a4ca497a84f309da3f026f4ce391bd25bce9a096f326ce0d529e9d471118a560446592c501b2564446c81a329a2231c7c7955d11a6527c1c98f852c2e504cafd920127a62344a7288bf2a623cdc9d78f19218e058c8bf9567219a399caf35531aa624f329e9c8c52b02232cac888d903460364aae88d31f0a4804afd947129a2231ca4f961728261e4ca3f969b0fee44c429c8f0d27995576462959111b2527cac088cb01b2230cb0b94132aba01e403e88bf117a4f4c9a482bd1fda2344798952111b6227c87887c729223c4aa90c8c52b02232c962959111b2068c06c8793117e5484172961728265344ab388c72a7642f4325914525c14f4e96282e5118a564446c949f2b02232c06c83952c2e504ca88831d062e234488f90cf0f26236c44f87f0aabb2314ac088cb2b2223640d180d91eee3e3caae93d3034e181c464549f918a560446580d9293d5b8e462959111b2560446581a3258a03647059410a8af515c4655581ab021e5c46296e300fa22f445f8e23281216b485e4e23916a16b446296e300fa22f445f84391c4656043cb8f652b2223647a4902301b25a5c99588c92472231c0cf91109e93564446c8f49118a5b8c45f958100fa22f421c910d00f24b14a7893c8a21b1e5c8678f04a9e34b1417288d32b22236446296e300f20b5c7f6917f05ce01f445e88bf2b021e5c21c8f49239e41042bc8f05276e4334a7888da9c4722d42d688c52dc601f445e88bf0872564446c9581077205dc48c83930f2e3d94a1a8e232046036405796972656443491c9623118e43bc7c04e23918a5b8c45f807d117a560421c8f4900f22314ac888d9071e3e148e78797258a41049e490cf1e09560646296e32b020604ac8817b11b25024990934900f256848bf82bd11a23fb47a48e2300fa22f445f843b1eca4714ad5902325b23e74b8555818b5a257cac085ff11921834461860f118a5b8c03e88bd117e10e403c959111b241ac0cf81a3118e4a5c81195611c2e4cac973862111b60e8cb635297918a564446c96e32b0222fc307860d118617fc464906b03462f8c5d68b6b162e50747ab8b7b033e2e0c949908327ee29b49f293772d1e2ba47df8b0b23a62ddc8eb905126fa30e4463918715b62bc4521918f255659fc848936d16e642048ee92a3253e4a8494b8c3518a63cec79f8c4f18da47046348fd301064b1403c944919fa424c8479267269a52e403e88bd08725bacb7393f3209e3d246b98fcb275a481cb318e2107c60f9c6398c591b063e8c7e68f4526b13f2e46296e300f23f2a835c8c500fa22f445f843900f23d94ac888d9264256848888e3726920af47f6917f118e41ac8a188d11e624514811864b2bf9560646296e302ee564446c8919071e0e4c7c28f49239e22d42d6860d2082230c2ff95812b223d2446296e300f2020c464914111b601f445e88bf08723d9446c902301b2471486d932b269252d48868621218a481cb109391118d5606b718f492b22236496288c51c165604a275041a8e20b94908887aa91f52e479056e3a58a5b8c06c8be30bfe2eb4462948f2b2223648208b8316d6183458b88c3119250747ab8b7b2526420c9fb8f49117e2ba446391871fba2c2c8e98b7723ae183c53693e526ee5a3c8c78a4325563eec578967f21224db45b9908123ba4a8c940937d18724a7c7508c3518a64a8479d8f3f189e31b48e08c691fa6424c83f9267269a257c8e78911204635cc67e85ad20664cac9789123242a06e446d91a91b064b2483e935900c2015ca5c88d318e622f481884392dce3fecb7593cca91f523c30688c2a91f231445f948f0f2e41c4a0480fb117a10e491e50718bfe2eb496296e301b22f8cac888d91192414c5c18b6b0c1a2c5ca0e8f49291e257c46289191222183c7c781b9259201844698ae914da4f9452188bf118e463c95591872cfe42048ee92a11e760e540af944919fa3d5c5bd929321064fdc849907f24ce4ddcb478fbb239a2c2c8e98b7723ae41449be8c39269a2bc4583936d16e64a8c94f8ea1186a314ca5c81b507721e5c1c78d83072635cc838965d0b5a495c46883e727fe4ceaa47d6e31e92523c30785ff12be3de446d88bf118a05d4ac888d912320e541c980d9204616b4995910d0c42231ca348dcc9ef32324462959111b224641ca891d22823de40979150a91f2314ac888d912320e54b7180d920463d247c785ff12be23240af914111b6448c2d6932aa283558c8a05033a812236445a85ad20663c4cae753afab22236446283a307424ebc8bf5119a64238ec8f556e3adc644644638f492b22236446291cf116a523c0d1961b117e5bdc46495bd25e2502478988d1057a40cc30688c2a067502478988d1118a03f407d90bf239222f43cb87892dce10e497393cd1e6e3c6481990b8ab7b2314ac888d9291e068c5f19119118e586c45a96f7175a2e0c57491871fba22fc8c78a431f5a183c536968f15b62bc4586941f1192) (ReplayFast.packedGroup 6 0x1f445e80792c2e504cad49349057a3fb4798969b0a9a14e4b5d88db2ace548486791a0ad77227cb5d569bab2223644628f772b02232c06c807d117a585ca09969aab533e4ca4f92c52b2223644629581119603640d1955d1c6e3ddcb0b9413063a56a48a691009f27527cac888d9118a560446580d90346557471b8f7700fa22f445f843900f2585ca0982d722fe3fb49bf91eb2c2a231c1d190cf26ba236cad887f69eef5574962958111960364462959111b2068c7bb96171f26230c7f487b929a2234415e942727524c8418b840b0f2e5b8e88095f6a9a3564446c94d105723e4c4618fe9118a560446581a32aba41dca0480d92c2e504cb1785790c0a1e5c46486152dc53fa67c988c3118a564446c95811196068caae90771fd2373ca0492c501b23ddcb0b941317ca35cc67e8b6b05ae0b841738d8328aa47ac9908e3b031e1e5c7198f19118e2e0c57494d12b0a461c2bc8c412bf622fc45e953514864264464909d034e057cb2e944923bd42667c98605118551564618fed02be5152a68c8c52b222364ac088cb0346557406c961728264d14a524f93918a564446c95811196068caae907728120364b0b94131f2622f471b95fb0af15576ac888d9118a560446592c501b2585ca0981a31eee3e14aae87b929a24264a37807d117e22f421c941111a20af418b9511219e234ca2b889f24021fd446387c72a615046462946f00fa22f4aae959111b2560446580d92c2e504c2a0969aa8df4264a6888c52b222364ac088cb258a0364aae87b9072a585ca09946f11a20af418b90cf113e18143f8861511921e5cb71546fa1322314ac888d92b02232c06c955d072a51bc159860511921854a08546fa8de22fa84cd4d1118a564446c958111960364aae961728260b9446990991eca01f445f88bd1e0e150421c845f22fa3bbc9595099aaba564446c88c52b02232c06c9617034642647c781352a2e0e3c3dc94d11f0a18144648eaf118e594417288d328e23ddc8f79413113e4e7c45f8f132e222344afd962f087e10dc45e804520821e5c3bf87890aee59548079317098e1304256914525624ad490e94eaa0832314ac088cb2b2223640d1955d2132545c96280d92c2e504c1c787b929a23e1430288c91d5e231c44f9041239e22fc78988d12ca251c47bb91ef2e2257ec45e80451f1e03e4b1796ab026a0b9446982d7072a0e4cafb85810632405ca068213214e41941a58e09282e3c648a7868b2b064cb284cd58117ca5574462959111b2232c0d180d90c0a2eb44648eaf17062dac574861514da4f949bb968f118e461c56d8af11eee585c0d381a521ba2bf409c8b07162a4db45b992a5253e3a84ac08be52aba2314ac888d91196068c06c8605175a23247578b8316d62ba430a8a6d27ca4ddcb478fbf118e461c56d8af1161a507c5bd929321064fdc849907f24ce3ddc0d28afd160e3f245bb91d720a24df461c934d186a314c94582d702be3fb4b2888bf213251be462959111b2534444f958111960364aae87b92c2e504c3c9946f268a3c4c92187fd0a864292a68c8c52b02232c06c959111b2068c46d96512abb2314ac888d92b02232c96280d92c2e504c0d18f7711865574a048181026203ec45e95fb29a246540638607119215e492287971c15534646288c329a2236caae80fb117a3e1417288d324024acc45f54d1918a564446c95811196068c06c955d118603ec45e95fb01ea585ca04839328265344463969b0af223443c482bd29ca3c6479b9531117d5576462959111b2527cac088cb258a068c06c88c31f0a585ca098f772aba234c9e9807d117e22f490084392d02227cb3088d1057a4acc18e83171c064524afb87c7218e54c48069656a5672314ac888d9071e227c21c8f852b02232c06c96172826068c7bb947120825aac9599531118d5a0646293d3117e01f445e84392b02232c962959111b2068c06c955d11a63e149008a43072a01e4a248c731aa22ba41c78d830726585ca098be51ae633f45b588db23524274a68914d2d6a4d644648bab118e2e0c7909187231e54c47d696811dd22b6c57892830f2e1e4cab195d111a14f4eaae88d3118a564446c949f2b02232c96281a301b2230c7bb91ef2c2e504c7c792bd27a6227cb3088d1057a593c18b91492bee1f1c8638789201a063c7a5564fab222364462958111964b1406c961728260e3c0d188c32cc23104468949f162e2ba46c183951f0a3ddc5f28d7319fa2dac84994712082593c95988c9175a22fc4638b8327ca4274a0e815f231e461c83f93772cba3d5ca24917f1fba499c5bd94ab16164a4c9a78a4323a6420c9558b7727ee3edc8eb8c3715b641446288af126fa4a2c5838c3326da3a1c8f153d3918a5604465959111b2068c7c792bd2aba234c06c88c31eee47bcb0b941311b64274a6888c727a64d2415e962f11a21e4c353921b2a0615ec32288bd28fe405c78480572906526499453d3918a560446592c501b2564446c81a311b64274464839527a60c7417b86071c294f4e46d88c52b02232cac888d903463e3c46192c501b24f4c45e805726ae23447c48dc722fe559cab1823504724b0a9abc8c311b64f4c45e8057258a560446580d926ae2314ac888d903463e3c1ca934528fe54947c495632d0d51feac888d9118a560446580d92c2e504c0d188c30f26)) (q (ReplayFast.packedGroup 6 0xfe41d09198ac4b3e14b1d838f10f5439688885eb02ae3e146ff90e52c494f1e93e8be51182181c5d6861316d6424c58b88c3119250747ab8b7b211e499c46581d1129a3d945358a43117e41f485091b1278e068c0b8817b01ba034c4638b8315d235c4a77918f252643048c390e9087242447ee908311a2310437486ed21b63d649b68b0b27ee33f48a292ab16e6474c9a8967f25462ddcae4929d23ae3a8482891c126fa5b6461a8c4d254231b46348fd32186462c3c88111022a04648b1927122de3ebc7e891d91f52341c680902f1aa249947e195971a8e3514a2287d10f963ccc91752659ae241349329347235236148fc88751b05430e8e08c4d18d2232446088d318e6116c9ca926925ba318c8189437271a430cb8791d907b6044408c8d011b06458c9ac9271268e46a49358d85080a4a6c8268d4519fe3f348ea8f46a78f232c0eb819d25d140a67a988c69ed71e4c7b5538595d2231c5c1918f27f255ac21c8539270955e68b78fd11f5e55e2950d61f2972519479d92a123ba420457f8afd023e044c8b14ee3a046036487488c09dbf3b7c7719034a8bf517c5294f679b5a3d0a93cd27908b23d9a93ccf5d08b24baa8a6cae92d094a06b418f6eac7758ec46c5213929a21ea72bd3131cae484a93fca53286e29427e4d413289939b602e8e6ca99b37fc78a547399de41f4a3950919f5a5a3c56d8af1160e4244a0e967f299a2322a32cc37185e3144a32541f9fba3eb4b478adb15e22c34a0f8b7b25263f245bb91d724fe4fdc9b68b73254a4a048a69278a1e7234c16e8279040a43cab0fcc4f189a587c61755d59aa25974b5a888d2ba95ba683e96e911b5597e354965e9d7343443fc5607ac0e2322a76c96b29d953d678a958b02c653d275dcebb1d7240a293ed27d0c1e23027eac0fd1fa93a3674688c6a05323643cc88d920524f1aae4c8c9175a5074ae44f5994a629442758f58aca333f4b42558d89165632741d3151d0655eaac0ce4522e15576a1895189f275ba4b4254d9a9b223228bfc8d305c642cab42cfad2d1e3efc58591d316ee475c828937d15b62bc4583936d16e64a9494f8ea1186a3d5c5bd929321064fdc849908f24ce30e49a696d92516478ca5c959d2d09575eac588bcac9b068cb26545fa8ce2942a9bc2df05aa236c88f95371e294aa6934916f25524e3467e927728be575a889d5911181453694f929d175a5334b3f51579ffa462a87ed0cf0d5a43f2815c8d30e3e40aaafac2d52be95c3eb8793369eef418c2bd5589adb231b49459295189231043568cfd2892562294acc6724d23f4c63194492529462e8c588c2ac3b433c13c961d0fe546f6461805d23793dae2209242a07712a425c903aadb330e4b6c556daada231ab37c7bb0f721edc46188d31ffa017499255a78f761ee43db95a6a4234844afb558fa93a59340af958ea4635bac29c93cc9df7231477d92c4ab6b49c4ada56838872011445e569f86ee5a7a906c5372419559608c92eca547290c45f92a525462e148ee918f2aca4202831c439088222f446880451ee149f63049590a2cf459c45e4e9d917e1bac74e56c3a54a4a8c5c291dd230e5b0ab7dd6fb26420e841d188c92b2205e41ca8393222e3ff497d83ff266d3d0e7ab8b7b2526420c7df8b0b23a62ddc8eb90511e86424c83f927d26fa30e49a68fbb15e22c1c9b68b73254a4a7c7508c352b12314ca5c8ffb1e76418cb41555b80ae556aa3ed3492c5e4b5a77dc6092b2151ce44288daaaab03dc0808f18a75b3a84a5c4e1f862e0c7496c90ad2bbe387c9d69380abbf1e5c86787f0aa871e4c2208f049e173c2c45f4f7d87b60fe29e5c3732795557e26293cea2d345a44685363a6964d8aa7ec21329f9556eaad82d7013a4b62aadc0572702556a785d2c7128e436a7f6c8c311b23fb478588ad117e2364ac8955f11a2232c7b288032c7e1e447be90e32692550c46987b72bbe4b14a0992412bee1fe4aa79555063202d48ae82e728e654748e78efb1192079ca3e93129e171824ac84efb9df65644785887d2462236cb3788bc9fdb564446c880311863fb446588bf258a504c45690af2c7e1e4487188d11ed657dc8c98f7722ba184c300951d239e21f446481e711b6455c04b914d2225577e46c95911196200c45690af2c7e1e4487190d511a24d24aa188d30c261804a8e88c9033a3f8c46391b110324924afb88db2a9e455c17395de9fdb1824ac852c5919646c47f1860111913dae46c959110061edc46995431ed53dde46c963f0f220c5c9a490d4a29b04ac86e5591ab2223648a682bd11a223147bb88bf00fa22f421d959111b201e4962914d1fda0acc8bf8f930f723d94aae958111960364b0b94132ca2236c44f90f10f9a1f1c7ba9073245a43e48a58605119143e687c932d2c864efa916d6171196068c09d8e37245a433c18d8e1b224d59467c988c52b222364ac088cb01b2068cb28514da2fe3e4c7bb955d2b222364462958111964b1406c961703464c8418e83170f2e4534a4f517f9f2623147bb80792aba564446c958111960364b0b81a305ae45fc7f695a123d658543cb83a3293f433c46d889f24593e4e7c9949f258a564446c88c52b02232c06c81a32aba38dc7bb96172b52234415e93a9062e4534b7155a9a93e4b14ac888d9118a560446580d91186068caae8e371eee) (q (ReplayFast.packedGroup 6 0x43141ca839329f23ef499192ed263250ca991cbad119250747ab8b7b2526420c9fb8fb9211e499c9a888bf231e290c7d6968f2b822c2c8e98b7723ae41449be96d925162b6c08c81ad22c6294461992ab189a59fc6368af325122c1c9b68b73254a4a7c7508c2f189231a4954927115d2572298ccc4111a2232497792fb014e43ec8b183a918663c646268e4f18da316494493189f7b231c8c388bf231e290c5c192bd02be3ef488e91b528921e248a295f10ae25b6c5749650a633310446888bf11924bec98c80a7014a43ec8b194491c1e30cc6268c6724d23ea49538d0519fa0c543719403264553e646288c11192230c7158e292a0a53e408a815d1ffe3d7497d96f525ba02941be90fb26c2383c9a180270042417281dc8bf11823c2c81d8edf273e4b743dd90d89d8b227c4608613118a49f4465955f11b222fc88988c9244a231c8bc88c301f622f42499617204610e486d84ad09664934a3e90e901ea50240d190a125d2253480c914522063b14763944b11a2459c8f88f5d1d52538ca4690c5285e52f4a5892f3202d40664608edf20324b7422784572561557e93e8be522262eb48bc8b1711862324a0e8f571182184c5b58b7b118a48945c1929321064fdc4638fb9211e499c4a68a6b11962274aaf9187117e463c9ed80dd01a6290c7d6968f2b822b6c58591d316ee475c828937d2db230e49a68f8310021ffc43a88651b0647ec6b8940711a231047bd86ed0dc220dc67e927f255659fc5798b0726da2dcc952929f1d4230d4b0f8c6d227e03ec07a80fd117a537457484392b924934b6591c12696405c63492a11e6e3f4c78c93b924e245bc7d78fd123b249dc6838d012b2e3d149ac93471b0a41346a88fc2a27f49f48bc88c10c26231444e91131192489446388bf2abe3e0c3ff8865129a20048fd913f2d3a45da89fd27d17ca444c5d69179162e230c464941d1eae23043098b6b16f623149128b832526420c9fb88c7230e29ac44e88bf231e232c9ed8a431f5a5a3cae08b0b23a62ddc8eb905126fa5b6456d8f831002557c3ff8865129a47ec7bd86e124fe4aacb3f8af3160e4db45b992a5253e3a8461a961f18da2ba4ae491c118d23f4c3768cfd280e31044688d7110ea360c7c28fb9211e499c61c934d01a6037483e92a1227e22f42498439278e436c97891451ebe3bb485196a3022204648b1927122de3ebc7e891d924ee341c680902f2b2e4d649a38d85209a35447e156a3913a45e44608613118a557c7c1886523164bb44698f5d27fa1f1c44d513f913a49f48bc88c31182184c46291131192489446388bf129a557c46593db1f06200443291fb280e31043ff8f7b0dda33f45f28bad17062dac58b941d230e29ac8c78a431f5a5a3cae08b0b23a62ddc8eb905126fa2b6c370927f255659fc5798b0726da2dcc952929f1d4230d44688f5716f64a4c84193f72db203740698fb9211e499c61c934d15d241f4950961f18da57248e08c691fa620dc730969d227e583402e88d318e6354479092651f863f347fd93952d4558368bc91131192559483e8c4111a249f446580d301ba489446388c325da04448b1927122de3ebc7e891d924ee341c680902f2b2e49946a88fc2aacb230c02995649ef71e447bd51fb9f0a231446088c31196068c41d92e9214247f487491fb2c193e0e93e88cb1182184c462889d2226232491288c7117e557c4a68f8303464ba48508791108e1ba4b359177206a3a24b1295a70fd2513445e4e898f22230430988c524fa444c4649225129a45e446191fd2c1a03ec85f88bd0b6210e486d8e89285644bab06c8c522364af40d2960d1d1b50cc976566b913a184c462927d2226232491288c7108e1bc446886e10dd24d244658f8303464ba4aaf9179118621a4b358e8d228a46ccac690db262e4af421c85750ae25a0c45e90bf204e4bcc88d82130782429a7c1c89d2c754f6e93e88c10c26231444e96172c76444c464927d1196230430988c5244a227446388bf2c2e46c40e887ff10ca45dcb4ec8c70f2242949eb8559203e5a749ed555fa4fa444c46492252abe22fa889c6070c02444aaafd27d2046585caaf95911182181c7c188c8aabf22742e5955f237d45e630a861122253e0e44e8f83118e408c44e927d11961e44b1d93d710ca13149ed90a522f1510646591ef25d13dce21c8607119249f446596eb286a490c85287f90f7650bc3d690f3118e3dcca2091af033a055c836512f91b6504c2d29225118e451425984ad10964ac446f872d225d4f1e58b88c3115a3d9453588c1148622fc93e86130c0e232c5f28b6b11922eb4a0e93c72826354457487912112430487484390a72153486d943511a231049a486ed1eb23c149f9967519fa433c83e9093034606740f98d71118e0c5c8c78fc9230e17a46fd919321c65a1485288751e425b448d45093a4fa2f944608607175a184c5b58b1711862324a0e8f5716f6232c3c89413117e50d4b3a929321064fdc5748a6b26ee5a3c7df8b0b23a62ddc8eb905126fa5b64849908f24ce4d44376907d19fa42242a6853927e61ba485f84391aa2054c0e8894d115a290c96f80d321ca231c8c78fc9230e17a484892ab1dfa464c9b6967f214a2dcc8d496c3253e3a8461a92a11e42589488d91f31b7e54dc41d88751ae25b42a9bd0a52c7621ec1ed953721a2) (ReplayFast.packedGroup 6 0x23244608613118a2534aaf941322f2230cb2a88c7033a533c52180d32046055c0e58b850926227c574815102a62daca0e8bad162e2f9494891b7218a3e141ca8393071e0eac1d28d832d563ff4b2e9607266e468cb1092dd21da3c547ae845b2426028c6de88d30f761ecc8b1950504f252bc78c90951cb20c4496856558872227cb7595311dda1eb442487c72d76464c3fc918311a223648b982bd1c6e5954b12555f9182184c462927d1196557ca2081a311b21e4489953d79f0a484a899d27d17ca444c5d69179162e230c464941d1eae23043098b6b16f623149128b832526420c9fb88cb2abe510457488c7230e3f7458591d314d6290c45f918f21224db45bc91d720a24df4b6c8b73254a4a7c7508c352c3e31b40d188d9113a44cc9eb86e924fe4aacb3f95c9238231a47e9895921c61bb467e88730ffe47bc8d880d301ba46e4b0b8fb9211e499ca038c4126a2234431586291cc23e4c45e8493087256c49269239269616c4a5c8d510ff63c849328fc31f9a462c088811922c656d27c9d27d17ca444c5d69179162e230c464941d1eae23043098b6b16f623149128b832526420c9fb88cb2abe510457488c7230e3f7458591d314d6290c45f918f21224db45bc91d720a24df4b6c8b73254a4a7c7508c352c3e31b40d188d9113a44cc9eb86e924fe4aacb3f95c9238231a47e9895921c621d46c186ed19fa3e149a491ef2362034c06e94071ae23e4cb2e91131192184cb0b88c524fa48944638959119651040d188d9113a438c73088bf27ae1bb467e88730dd244cca03862b0c5247bc446907d22f2444c464961f238231a493e91b12372236430988c5244a231c461960d00ba35443fd91931e423a049328fcd1f8545b6462807b22d93f3645f88d318e61a7c7e6939525ee4e5cac6933e9f273f7458591d321224db45bc91d720a24df45b992a5253e3a8461a8f5716f64a4c84193f72db23ee4847926718824d444688f932542083c67683032311585e30988c524fa232c45f9179118603ec45e84390926502488988c9244a231c8f791b921b61784a46555f9182184c462927d2226232491288c722f2230c465955f201a206446c81a32c2e408c45f91cd01f622f4249843921d2436c9a485e9261243128e6c8c10c26231493e88cb2226232491288c72abe206446c88bf03464ba44129179118647347b291fd2b1a41a47c78f851096069497787bb113e484a8e6c8c10c26231493e91131192489446388cb2abe206446c917903464284b0b902325d240345c18a6b17ca473444f914ca39b22fc8c78a431f5a5a3c46c88c5034635cc5d68b1711862324a0e8f5716d62dec949908327ee3ee48479267231606940d6953f223629446c183932556455c7dd91cd1616474c5bb91d720a24df4b6c8c39269a461ca3e967f218a2bcc1a58e3d160e2ba4b2e88d1184a4db4ae484411d3a3c2c6198b7325ae33f425492a50dce4a7c9a593aca29b557c46987b722f249f45f2911311922eb44608a6b0c2623145b592251706231c40c88d91ae6232c0d192e92142290c45f918f230e4034b0b902328fa43148f58f85072a0e3c8a690c9129a484c8e7887d1192230c7628ffd0696529c8ce4ec5917e230497692fb1eba460c8ce92dd0b4a3a0434f84e709be48ec46f84b321b545366c188c3283a2c5c0af81a528924bbc3dd965d242621f48ce86a70d5233f48a6555f9182184c462927d2226232491288c722f2230c465955f11b2068cb0b92e92142408c45f8ec5113e44647c2886523fa446c8b59035257a06943e3918b25da234c7ae93fd246a3d2a88cc89f1d8a230430988c524fa444c46492251196557c46c88bf034644647b28493092e122c8348f8f117a4af4ad396472425446644f8ec51182184c462927d1196557c46c91131192068c97481cd2c2e034c06e902322f242849128b83118e2dac4a68be5223257048c581a522363e3c1c98bad162e230c464941d1eae2dec949908327ee29ac45f918f14863eb4b47918b035a29449558fbb239a2c2c8e98b7723ae41449be96d91f72423c9338c39269a4a2c8ab8d831ae623648c3947d2cfe2bcc583936d16e64a9494f8ea1186a40ec83190c525ae436c72283a9096612b425490192206234462082791fb259749918c7504ba096c97550199e624064aeb503b917e230c6c18b1706962ba4b2e88d12b92110481d8e9d1e164b5c63a8cfd09521b9c9b1511991b223140d188c3071e54fc8f981a525de4664a3e9118ab83227c46987b71182484c8e7939f129a5aac6c18c731d8a29ac30988c524fa444c4649225118e232caaf88d9117e463c5218fad2d1e068c97481cd2c2e034c06e902322f2230c8508d7317ca2eb458b941d1eae2dac5bd8b832526420c9fb8fb9211e499c8c3903b2b8223446208b0b26a2474c5bb91d720a24df4b6c928b2cba53e43cb834d06963ff457492ed21223d749b692dd16e64a9494f8ea1186a587c63692891f7a446c97d8395014e029426f9163289230bca328c4919fa31a4b6d86a92cbe506c21b919d1d5a49ba7dec8c7117e4af47de9493236953e68118bad162e230c464941d1eae2dac5bd8b832526420c9fb8fb9211e499c620935114d6231c45f918f14863eb4b4791872b822c2c8e98b7723ae41449be96d92516234446c947d18e6234c46288c12642))))) (q (q (q (ReplayFast.packedGroup 6 0x423c9338b832526420c9fb93511fba2c2c8e98b7723ae41449be96d925163ccc463918f11b223140d18d7301f645b4b2691f3223641dc8f58f19257a02148068e0f14865124ace8f1521224aac79895f51b724db4b3f8d83242631ac5b995c92166220c95291b52cba4a7c8a28ea12be230d4b0f91c118ea4a529efd1791186230430988c5252203ec93e88cb2abe227c574941316d625345359113119250745d68b1717ca3e1443a886510e645b47a98d830fe21fe44638b830f8e1f4c3ea9187231e4f7c21b843f0882234474d88d91ae6068cb26962f23e6446c83b942726424af4042900d069a0d2c52194491e323bd42c09017101242cc8da84b9095a130c8a292b12842501496e88d31eba4162859ca43111a1784b0c965d258e5756b42875319f93bd646188cb08822344463918f230e433c5c18ae9162e2f942b88ef5223a47bcaea92df2d0a33f418886a9216604dc72e4e9b918e4f7c3e987c7118220043ff8819214a405c2c0901f1d36222c7e7930d2b86139426184c11cdf4b74737930aacab227c45f84392caa1e44a3088732445595645f91791186184c46280fb129a444c464927d119623640d19655118e072c0ab8f532222414c7c2839500f651843cb879322a6234478a82bd2c424a3c7fe5461a2f2230c30988c501f6227c4a69113119249f446588bf08725954463819d0396055ca3091112a7e5aaca4887b32cde3cd46f28f1b0a7215faa48c94d113e5aac8bc88c32226232430988c7118a49f4465819d2222055c0e59491242615fc8e78de52c21518644f88d928c24224a3d9490a8c323643c8843928494a4645e927d119645e4461955f113e504c4608613118a253488988c92522128ca3088bf08725954463819d0396055ca3d94912112236488895e511a63cb43c986e71d3e192ca9d8de521de45f47ae94d89e5b49f446588c1129a184c462955f282645e446188bd28c222fcb2a88c7033a227ca3d94912112234446c82bd251e4a44af28c7522262324888815704f23cb46c183772a7e04c4a6c55e5917a194caf2547b913e21243e391930ff2236471b8f85071e484a796d27d1196444c46488c10c2623144a6955f282645e446188bd28c222fcb2a88c7033a290c0e592911e5a227c6a88a6b162e2f94a48947b10121e24a595461918222f494884a31e5a49f446591791186557c44f8d5102a6504c30988c5129a29ac88988c9162e2f943dd87b70f661eb443b887311a631d46c188bf08725954463819d299e072c0ab902314865184468827928f6502429c8f8f2962429478d94c50fe63cd488882bd1ffa531c99b96211b7a3c549a18e131d9e0eb404590cb26ca023c6d58e1125aa011c3a9906504b20c7aa3dc8d1118a23244638157170a22f421c94af15d22dac84488d922220af49478ffd266e5884a3d906129423e84a588f1b1b863fdaa3dc8c71e564f14a588f1b1b7a3fde2bf85691fed51863739460a0c335cc46c8bad119250747ee8b0b23a62ddc8eb905126fa4184b478adb15e22c1c9b68b73254a4a7c7508c352c3e234462082bd251e3ff478c962128f654d46d6967f2b924704954969928514aa66338f5716f63f7458591d316ee4a1484193f723ae41449be96d918da4a247dc908f24ce30e49a6928b252a4aa46fa959d27f14a3e94788d8a52322fc45e927d119645e4461955f113e504c4608613118a253488988c9092610e4b2a88c7033a533c81192910f224304b7590db217e490c46890a51ea6464c9db8f851ee650940959606a523444c46488c10c26231493e88cb129a557ca099179118622f4b2a88c7033a533c81181570872124c44f88d925221e4c81591111d5615fca0485390a9a3d4ca9f96bb1f0a5aac3dd8f1b1e6a3ff4b0394c69d5745e4461911311922304309927d11962534462955f282622f4b2a88c7033a2364888889f252259848158793299e408c0ab81cb0872124c7558de521de3ff48d1960721da4c94a0480f51e325a6479b8e592162193c8be91f1089e115c7518e5f21e61ecc8528f1b2a5645d4870960b1d2e237a879c8c31192231c462819d11b24444a0987f1219e43ca888c8c5072603f488850f3918a231c0ce88c90396055c46c8de51182230c8778ffd2c0e53626f2c8c707563792877c8c51192231c0ab81cb033a04cc096837120a63d4c99b962121de37fc6de8ff6a523236488988c91182184c462927d11962534aaf941322f2230c45e9655118e0674a67902302ae072c249889f11a24a443cb834d06963ff48d190ed21e61ecc813960725a2234ca6c813306ee4f5c7a952d1917a153432a95e4ac0f2314464815711823d7409892dd20a63d4c6ff9606a9b3232446281570396230c7fe91a321da4cdc0ce932501ea3c64a6c8e5924264b447c2937f21ae472a879c8c10c26231488988c924fa232c4a6955f282645e446188bd2caa231c0ab81cb11b22344948834d06963ff48d187970872124c44f90f32306577c3e390a529223caca94857f1e32234c7518e4d1cb24b6cac99326a1e749f446591131192072c4608613118a055c46c834d22f2230c1a58ffd2c424cdc0ce94cf204625343dd87b70f5a46dc888937f239604c46de90f31e2946de3cb88c902ae072c0ce941311820e541dc96072a564b749c3857ea523236446882bd188235cc93e88cb2226) (ReplayFast.packedGroup 6 0x407c98b965d19de160c2618a430eae59428e7d27d22f22c5c8898bad11862324a0e88c114d6184c5b5955f2826232c44f88c527be45cc3c987911ae6236471b83950f2e234415e90c5201a0e3c6c1894d2c8a5aaca588789295e4a441c9928f118e405c07d961d2426560442591cf2caa45243fa8ed722e239147fe96191e96407c95e858325024beab0cc8c7201a230446488cb23de586496f91a3266a4af40bb927521f6570c7d892dd256a500ca7e5581918e463c5c18ae917ca5604440888728e61fd4b2e875314865942ac0d01f262e131c2c1561d8f2223643c988d1057a1e5c88988c90f6e1f9cb3788d32c3a5602947d1791186184c46280fb22262324ad6928f2cdd4f7e8bc88c31182184c462929101f649f4465955f113e05440a99413222623249ef8db92dd206740e581571ea63e3c6ff807b1f021eec3db87ad11a6578c9a486f111a2481413c82d31c5e3c54831966f076a47e4b1a55e38f6e234c44f95e31e9e0f0c6f28f769f0345e44618613118a03ec88988c924fa232c7a9889f0fe21fe48678f81108e3f5c43e92129f031f1c8bc88c30c26231407d9113119249f44658f5302ae072c0ce889f26921bc44688e2f1f0254fc1e094cf242645c406991cf210a468a7c0c613118a444c464815724fa232c0e5819d113e45e446191f921c643ac7c0887d2216484c7fe83ed234538be4688f330726084471794c52d06429ab74d179118649f44658db927be230430988c5252203ec44f894d118e47e440c81a3108e4d2437486f111a25ba479994d720ea0e4c1a688d32d56446c1eb87b7273e405c95e914524e95ba66dc927d119645e4461955f113e4f7c4638819108e1bc446886ed19fa1b84374934923f2230430988c503464a4407d815102a6504c88988c920c61fe4afb87d72dd23ff483483c122da47cc88d90771e324af40429549242647dc8cc95f5264a4ce478a8021004e014c8328deb1c120894b148318a0d349f44658613118a068c463881922f2230c07d889f222623248b892fb257a0574aa4921320d246649f49324aa93231c440884b2a914bee93e88cb0c2623144a6911322363e3cb1291cf23464bec0f68319062e382486b56e9a4fa2f948898bad22f22c5c46188c9283a3d5c460861316d62dec5c1929321064fdc465955f15d2231c8c38fdd1616474c5bb91d720a24df4b6c8a6b24fe4ddcb478adb15e22c1c9b68b73254a4a7c7508c352c3e31b47dc908f24ce31049a888d1118a068c40c918f28264a44b2a889f1cc235444a693b9069630bc8b88c491c8a31a41eb8fd3072a0e3cb1296e91b062204441884b28ca3e8c8a28f171e424f3c9ad8e911f8636bc521927b27f24782831d1791186231407d911311921edc6f2966f11a615ec1a590629b7345e446188c10c26231494880fb2abe504c88988c911b236e43db88d31bca15ec220962f11a2418ca6b834b2cdd379693e88cb118a068c8bc88c301f6444c464942f118e072c0ab91111bca59ba6dcd55f282636e42bc8db924fa232c8bc88c32abe227ca0988d91182184c46281a327be4a4407d9113119251ec0e581572222533ca9f949d2046484c8e791a31ffa15ec86d85eb1bc951ee6dc88c10c262314aaf941324fa232c8bc88c311b2068ca3d889f0ff21fc49ef92912caa03ec57491131192231c8c3857b202e3ccc77b91eb11a230fcb3092af11a631d467e805d2b3e58ac909838f2a7e4e9c1719325036a0fe2b15c8c7231e49f446086131ae62dac4a68a6b22f2230c88988c9283a2eb458b8be510d62204441884b10fa21fc6c1965d19de290cb1586e70cd6440ca2f9145184e46d47c88e911b5d47ae8bc88c324fa232caaf88c7230e433c6b988d91182504c9488613118a03ec44f8ae9129a29ac88988c9283a2eb458b8be523d6360c90988811106212c43e887f2cba33bc707866f2c55383e463918f170623140d18b6b1c1e0e5452195d52c55383e463918f17062dac462911b20ee4af404291b5148658ac8a2917fad0a1b8c67e51eb91b20af493e88cb118a068c8bc88c301f6444c464838f20d247cc99091eb06963ff478c91992bea45fc992958b2cc200840138e0f20c936e693e88cb22f2230caaf889f28261fe43e988d91182184c46281a327be4a4407d894d22262324220962f11a256b44638db90ae24e24909838f2a7e41d4b2691f3264247ac95e834b201a49d488e8ffd1e32466426191ef1f9e0f849c3933509ce4b729c4c8c71102212c43e901f262e42947d884c727124512ad6d27d1196184c46288d90346444c46491791186072c0ab9111251e54fc7fe95ad242536e68bc88c324fa232caaf94130b021104468968311b258bc21f8437113e1fc486788c10c2623140d1947b0ff235cc9ef92912caa03ec574815102a62dac535911311922c5c5f288c71706461c8c790171e664bcc1099065214e0d2c7fe8db9072a0e3c6c19213239e2204441884b10fa21fcb2e8cef287a01eca61543d918e23147c79419257a234ca1e91b4a9872eb4464941d1fba2c2c8e98b7723ae41449be8c411eae3ee45bd908f24ce4a4c84193f726a2234407d8f6502ee468c52181cf21225a149b68cfd16e61aa43a994c3254a234c63a92b1253e017478f8ea12636458c61a961f1b5230bca5b95889b7331045d688c9283a3d5c7dc8b6b16f6)) (q (ReplayFast.packedGroup 6 0x37445f81a322e60674463957b11a25a0cb7284cd099610e45b58be5162e2e0c574918714d6290c8c786e90dc249fc955967f2b921bb467e9349188235c494888db20fa07448d4894d175a506478b93591b0621d48fb90eb1dfe0e6caae4eff90ea43ac8bc88c30c26231407d927d1196236c88988c903a245b48e492f11dfe546488f830327553c5e58b88c3283a3d5c5bd929321064fdc7ee8b0b23a629ac460909126da2de48eb905126fa5b645b992a5253e3a8461a961f18da47046348fd318e649a47d48d0511a63ee4847926718724d34a5c927f206240bc9ca8d011e2e47649c6916f24e24fe48b18daf02223a3c74656e591824af430988c524fa232c0d19173033a231cabd88d117ca444c5d69179162e230c464941d1eae2dac5bd8b832526420c9fb8fb9211e499c57491871fba2c2c8e988bf231e29ac521909126da2de48eb905126fa30e49a68b73254a4a7c7508c352db235c407d92912352435498a8f8510ea200440f8d8324fe4d64955967f2b925b9421c96831bda53fc81192c71eca56347c792f0a9ff37b446092bd0c26231493e88cb22e6067446381a3262a5b946b892912352435443a8d8326b2200440f927f222623248bc88c301f63e148b6887329fe5c14abd88d1148622fc46d81d123624924afb8d510ff23ac47a18f65010a448496391c30a1e0f9c8ac8f149e8745e4461927d119605440a988d12d0610e45f29113175a2c5c464941d1eae23043098b6b16f62e0c949908327ee2ba446391871fba2c2c8e9918f14d642449b68b7923ae41449be96d916e64a9494f8ea1186a587c63692ab2cfe57248e08c691fa631047d6968f2522236c83e91c92832234c639943b19fa3d0c8188f21270a4bdc6a28f230fb648ea6f6c8c10c26231493e88cb257a22fc0d19173033a231cabd88d1262a5b94b41843f086e10e45f29113175a45e458b88c3119250747ab8b6b16f62e0c949908327ee2ba48c38fdd1616474c8c78a6b148642449b68b7923ae41449be96d916e64a9494f8ea1186a587c63690d51002207c93f92ab2cfe57248e08c691fa635c494891a910ea360c9ac900d10e621947c28fb9211e499c61c934d01f6236c83e81d1129a12ec25684c3098245146f691b1249257dc3fc94212832234c639943b272a33f4b2d9030a8433ac479888db11824484ac5932f22b21f6c3a288df284239ba6f6cf31118a49f44659179118603ec46d91131192074406e80d303e655947c792f12242562c99782b125fe37b411288dd070e464a7c7d61f18da47046348fd322f2230c07d88db20fa05c4a0c88d318e64e54b2d90312cbe33f2b72d6e50af555ee45f84410de255462bd95512af54af68bc88c31182184c46280fb24fa232c94888db222623240e892e9213a504c45f90230f224af47c78157118e42bc468844121821bc47a6857b1eca17a4aac50af8c26236c8bc88c3118a03ec88988c91f1e057ca018157118e057493e88cb03a21e4445f92e92826427415e90af0ff257dcaec94d72c9a598446955d991b64964aec5403918a448488f839520ed576646d932f25fa0e84aec564d917e408c46280fb072608441a6964d20ee429c1eb804528060e8c86d86e9228e562a857c2bd118a45e446187b720c6535c4694f8f8c26231488988c924fa232c46d81d122f2230c3c888bf213a408c974941301f6446c7c7953f1f0a0eec1c983c31eca44847f290c121da23448319212a57b230430988c52226232493e88cb2522236c0e8917911861e4445f909d20464ba4a0980fb129a4af488d8f8f1f0a44849e390af21aa43ac46893491fca4cbc87683ed1fe6484c3dd87b7284a48144699683125201741048f71237a376c717949aa57b35c44608613118a444c464927d11964a4446d81d122f2230c3c888bf1aa22ba484e902314864ba4a0980fb23522f945d68b17283a3d5c7dc8b6b16f6423c9338a6b257a055c0ae88c71706461c8c792931fba42448418b0b26da4fdc8e98b7916e6475c9529051253e4df475096d9187230d4b0f934d18da4a2c7ed8f65224253bc86088d11dfe21d443988010ffe360c3fc95f724fe4d64955967f2b9247046348fd31cda562c79883e7228a4bf47f292750ab2426a736cc4111a241f48bc88c329563ecc9388fd11f5e3ea48ec8d07254e3c84abc944519fa50ec1888e6d11a53bfe30988c5222623240ab88c724fa232c8bc90d521c6470c87681b523ee484c3dd87b72c7f46f44694fdba4fa2f948898bad22f22c5c46188c9283a3d5c460861316d62dec462815717064a4c84193f711964a4446d81d115d2231c8c38fdd1616474c5358a43117e463c848936d16f2475c828937d2db22dcc952929f1d4230d4b0f8c6d1f72423c9338c39269a05740af8d710f22354484e80d325d205440a9941320fa46a483b9079215e3f6cb1f90d528c623446208cfd26921ba493f92ab2cfe572495091c118d23f4c9c293591b060e741cd83ed07ea3bfa9c2c8c7230e3c84abc8d471a8a51143e583851e664e1478d5291917e45e446188c10c26231494880fb24fa232caaf889f15d2504c5b5894d14d6444c464941d175a2c5c5f293df0f2e1e448b987930f1223646b988d1057a38dc862964507260e541c7900d1b065aaca5894af251e231c5c1918f202e58749099581239e1fb4440888310fe) (ReplayFast.packedGroup 6 0x6d47c695c523855506aa088d2a1ab49f4465911311924a4446d81d12dca504c8d880d301ba230430988c52b4e45e446180fb2aca46e495e85b10b4a2f945d68b17283a3d5c5b58b7b033a2e0c949908327ee2ba446391871fba2c2c8e988bf231e29ac521909126da2de48eb905126fa5b645b992a5253e3a8461a961f18da3ee4847926718724d340d18d7122e641f48d4894d188243546c19359257655747c288012772410c8e482111aa253bc97891d1224a462c71688d323124c54771900d103e4cbc93f92ab2cfe572478b8cfd062a0c4c35490a71fb21fec1c38da69e2f29ac460927f255659fc58b88c3283a3d5c5bd929321064fdc7ee8b0b23a642449b68b7923ae41449be96d916e64a9494f8ea1186a587c6368c732512234c7dc908f24ce30e49a692a11e2e40c49ca958ca313310483e88c9283a2eb49a486ed231233f418f9685243a3c846a293fb070e3c748b193f4a3a32eb4464941d1eae2dec949908327ee463c08881b50366458c8e18a51185e4c549558c490dda59fc6348cfd2b923f4ca3291d0a9df49f4465911311924a4446d81d12dca504c8d880d301ba45e446188c10c26231407d956523722f945d68b17283a3d5c5b58b7b257a06745c1929321064fdc57488c7230e3f7458591d3117e463c5358a4321224db45bc91d720a24df4b6c8fb9211e499c61c934d25162dcc952929f1d4230d4b0f8c6d20fa25347b28171010a4f1ca77945f255659fcae491c118d23f4ca1b811122c649c48b78faf1fa249dc8ec8d07254e40bc79095791a06351c6a28cfd0fde0e1437687572ad6589c76d8c5b23b550de46088c925da5c3c7ae9436a393231446088c911863ff49768f5d1e3247240ae8f652e1e53bca1bd43725b9410e8219044a773310446d907d1c4a38a49dc94451aa23c84a328cfd0dda0c541899315233e403499752bb9882034c06e88c91186231407d9565175a2c5ca0e8f5716d62dec949908327ee3ee484792671fba2c2c8e9909126da2de48eb905126fa30e49a6907d03a20c1c89082fb06120c1467e92bb1ee236dc08893fb231631cc8328e4f1c6a3c641c08e491e4a38fc8b84e35918a38d4108916d2312447a727d0911c9e354462c941f1e41419646288c9239250c47c290ed24253dc662088c301f641f44648b1722c6237478e804327ea08247b8837520ca38f48ab53f5975a2324a0e8f5716f64a4c84193f71fba2c2c8e9909126da2de48eb905126fa5b645b992a5253e3a8461a961f18da30bc6248c691fa63ee4847926718724d34a3288d318e64fd295dc8c9118603ecab28bad162e50747ab8b7b2526420c9fb8fdd1616474c848936d16f2475c828937d2db22dcc952929f1d4230d4b0f8c6d1f72423c9338c39269a41f495d92ef240a31cc088928922c6237461794651e3a312463493f5a4d23ea4682902f1a0247649c68c6322de4fd493895c92cfe4aaca708a52a1ab49f446591131192236c0e891b101a6037430988c52b4e45e446180fb2aca21d41ed90d521c643acaae8ef128624d24a738307233e466478c839b07f1467e1c0919f1c7245c2b72c8c10c26231493e88cb257a067446388bf034635c48b99179118603ec94888db222623240e891a92af6234462096e526921ba437686e124fe3bfc2bd942f0aca40848d8915b26b2360c43a91f721d65574a18951906060e6c89093cb1fa9456e93e88cb2226232494888db03a24af44608613118a068c8b9819d118e55ec4688c41117e5b949a486ed0dd21b8493f8eff0af650bc2b290212362034c06e9179118603ecab28be5175a2c5ca0e8f5716d62dec5c1929321064fdc57491871fba2c2c8e9918f14d6290c848936d16f2475c828937d2db22dcc952929f1d4230d4b0f8c6d255659fcae491c118d23f4c83e8cfd1f72423c9338c39269a52e46a887f91e4255e46a29271070e458a810d27d17ca444c5d69179162e230c464941d1eae23043098b6b16f62314465819d17064a4c84193f715d2231c8c38fdd1616474c45f918f14d6290c848936d16f2475c828937d2db22dcc952929f1d4230d4b0f8c6d255659fcae491c118d23f4c94888db20fa33f47dc908f24ce30e49a694b9034635c48b981d12352054c0a881f3204257dc6a882fd062e456c6c19359270a3c848f49430a2b745e446188c501f6444c8ad88c89dff230430988c524fa232c95e88bf2dca1ba4370927f0dda33f49a481a322e60674463957b188223448c791871706290c6b88ae922f2230c07d929111b641f488988c903a246a45b58a6b175a2c5c5f284392d063bfc8d8815302a2354481082fd22420beca0c956b11a631cc3db966d249257dc9ac954f1b06456e1fa916d22b5408618c902124213bfeb7288c10c26231493e88cb257a22fc26684cb08722f948898bad22f22c5c46188c9283a3d5c5b58b7b033a2e0c949908327ee2ba446391871fba2c2c8e9918f14d6290c848936d16f2475c828937d2db22dcc952929f1d424a4446d907d186a1bb467e8fb9211e499c61c934d0dd21b8493f92ab2cfe5724a5c81a322e655ec62088d11ae203ec0e891a9129a037406981f32aca569c77f91212aba21d46c193591e2e462c95d81151aa20dd4a23555da1c6470c87683db24253bfe4608613118a49f446592bd03e6569c8bc91131192230c07d956501a6))) (q (q (ReplayFast.packedGroup 6 0x427481192e9282635cc8d48393072a0e3c7fe8d8326b23e14a228f192d323c841f2817502be055c99a911f17063f9497e92a507463954725929f2b3a43ec62c93251d424aac7ae8c352c3e59fc96e95c90926470445e965b237a31ca7c2c613118a0e3c1c98f85057a444c464917911863caca1894b121da5194909906311793fce46c88c511923cdca608f8507260e3c7f992c0a983236499091f329814ab6950927d1196230430988c5257a23640d1929111b6234415e94e5222623240e8917911863544574909d20464ba46b98a43117e41f48d48b6b129a29aca0e8bad162e2f944638b8502ae44441d292ad2ada3ff4b4c90c521963e141ca838f20b658848d193c501ea4fb494795351b062b4c7f98f652b5a22f49ac87bb0f6610e4b5a91b725aa45fc79052a1a4fa232c4608613118a4af446c81a32522236c46882bd29ca310488988c903a245e44618d5115d24274069902325d205440a994131ae6290c45f907d23522f945d68b17283a3d5c7dc8b6b16f6423c9338a6b10e222cc6c18cfd26b24a844638b8502ae44441d292ad252655b47fe9699218e432c1ca908320b64cdcb1080f51b823834a9a93f715a6160478a932f21225a149a88fdd29564db47908b0b186e2dccb5a91d318a215345bb928b287e475c82552a1918a23640d188db11a20af4a728c4115d2290c45f907d119207445d6941d1eae3ee45b58b7b211e499c8c3918f1fba4244585936d23a62de45b99285250e420c82893f726fa4d44b6c928b25422e0c0ab9111074a4ab47fe9699218e0e5499b9621278a03d46de8f65223e3c5499794ab186650fc21c94350bd6436aa1fcc41189a31b446894ab117a50fc6d696c3253e3a848f18c2f1e4231246a38c69070a3f4c9cd9579266649c40848f3b27f649cc0538a52a5435b648c791871882234457488c9283a2eb4952929f1d4230d4b0f8c6d25423c846a38d450fd60e143e594652ad636b4b3f95c9238231a47e9957924e24fe48749162a8cb10e49ae9530a543587c620941d1eae3ee45bd908f24ce4d4446892a128ca59fc8b192ab21d3294c0538a50a57b22b494888db1182184c4629113119249f495e88bd21d2489446850e9917e124c46581d10de210ec87481a3033a4b5c46391b928261e64abd50e9a13a408c8745225a57a22f4620922528261e449e388c71f9249643fc87cb2d6e4d7445f53c7a4fa232c94888db1182184c4629113119245e4461819d02ae533c81188bf278e3d8a92ccd4511824a4495e88bd24fa444c8bc88c3162e29ac30988c516d631049129413119649646c1879111b641f48d488c9283a2eb45f28fc92bee1fe477890ed24261ffca288f0d18b6554483c90bf117d55468c38ae91aa2504c0d1819d03e635c445f8a4317064d6421c918f1e4255448488c411eae3ee45bd908f24ce3f7458591d316ee4a1484193f726a24d24376941e9de3310493e8be522262eb48bc8b1711862324a0e8f571f7223043098b6b16f6423c93388cb15d2461c7ee8b0b23a62ddc942908327ee4d443c89413257a22f47e487f91a8a4a4492c8d831aa2236c83e81d1235223144a68a6b117e3bc421c9089231e42fc77e9231242658947868f5318b62e0c83c81a303e635c498a8a4326b24d2437690911e42507e67e83172d0a507c16e8c72a0f349f494888db1182184c4629113119245e484e907920464f1a92cc79124fa232c46d91131192074430988c5129a45e4461886b10ea21dc1ed87f92862496497e8ff1201a58ecb1281a3074242748cc830307f149663c888c50f96496479980fd073651448145225a4fa444c8bc88c3162e23045358613118a2dac94892bd117a232c46d907d119207448d48be5175a50747ab8fb916f6423c933894d244a42848d891b9118e2e0c0d1917301ba034c45f8a43231e4a4c5748d71092610e48418ee3230e5b7486d8f5927ee1ba47ee909119fa4514955935116164db4b3f91d316f22dccae491d7254a414494f937d1d425b6461a961f254247046368c691fa6354493093591b0621ac43a887707b6438ca318ef10bd25b2c2be92790a72153496e909b1e3613ac770942326694986463918715d2463c5c18f212af2351c6a2927127f20e1c3e892611f42458c00b9384a57b45e446188c10c26231407d927d11964a4446d9113119207444a692bd034606748b988bf118e5b94a0985a50b6246c48dc95a701ba034cab288d108821bc4aab8ebb21823d3498a8ee31d063e147b284fb096612b48b692f12a82462c02e8111036a470c17d9299223d559693e88cb2226232494888db03a25b94a0991b101a603744608613118a569c8bc88c301f655948dc92bd0b6216945f28bad162e50747ab8b6b16f606745c1929321064fdc57488c7230e3f7458591d3117e463c5358a4321224db45bc91d720a24df4b6c8b73254a4a7c7508c352c3e31b47dc908f24ce30e49a68fad2d1e068c6b8917320fa46a44a68f8d18824354186830b06220c0c67e955d20863e1443a88010ffe360c9ac93b9239208446a894ef25e24744892918b25da38b44698c73214e010c011801d27f63e947b38f209f1b49f44659113119207448d880dd22f2230c30988c501f655948dc88bf129a110437895571d7643047a68e83262a3b8c7c28f6509f612cc25692f12a82462c02e82090222) (ReplayFast.packedGroup 6 0x2de48eb905126fa30cc6268c6d1f7241fc933934f251637d46f79449057a1eec0e888db113e015c6b989571eca01f490688bf14862da48c792ab2cfe3eecae4929f24e23a848e08c691f663f4c7d78fd123b23ea468392a72cba360c17383f32d3e387a7d1d27d17ca45e458b88c322262324a0e8f571f722eb446581cb170641fc93381d111b6398444f88c71f4635449a2908f00ae35cc46c95910c2629b49f293772d1e255c57491871f7e2b6c5858af123a62c1c5be936d25262de484191d727ee41449be96d918724d3494580d92ab6407494682bd216a3c146f78df52956504c6208b69289230cc5b98c4d254a31b494f8ea1185e31246348fd32b6e3d9490688bf148657848c792ab19fa5444b3f91e318e65724790926924e23ecc7d58fa91f5e566aadbc8cb01b256440e588c703a2236c85682e71b0622fcb2e8ecb2b6e4834af08cfc9e0b230c02b807d01f643740d69324a68b2364468928da4fa232c732908f2b22184c88988c922f2230c06c955b203a4b7c159941303a24a3446d8793268a227c78256bd887252327ddcfbb2d7a5b0ab75c4392dd654c2a32d46526ba3bb43d68eb8a11f49f45f29113175a45e458b88c3119250747ab8fb91182184c5b58b7b211e499c462894d14d6232c94888db2352074483e88bf14864af446c8d7303464ba484e941320462ba46a892a108821e4c78988c7170a055c88883a5252655b486590832bda4fdc6c193592a364cbcb108ffd2d323cbc6f78df32ac6023c7088e2b01ea54146eb905b2a6a30947f38f650b0230dc7ee909125aa4d34585936d0dd61b9c8e98b7319fa581c93f8b77254a4aac943929f2cfe414475095c926fa30d4b0f91c124e25b646368c6929723f4c79095792d6a30fc2a68237047a4c6aa8dc8c7074a231446481572a3636ecb87812920a5588646d88c511924cbc7fe96992c425414a6691f29e27444c464927d11964a4446d81d122f2230c4608613118a4af446c81a325421e4c45f84411aa22ba484e80d320464ba4a098d73148641f48d48be5175a2c5ca0e8f571f722dac5bd908f24ce29ac8c3918f1e263f747b5857b217e4244585942f0ace4db48e98b7316ee4a14943908320a24fdc9be96d918724d34a7290c926663ccc888839327e62e0c8fe911b20ee4a94785947d1d3a3afc96b815f253e12a49908cfd0dce440c7508e2d24fe3cc461a92ab1e2a59fc6fd95c929723c849ac8f7d1b054cce5d68b1711862324a0e8f5716d62dec57491871fba2c2c8e98b77250a420c9fb8fb9211e499c52188bf231e42449b68b73250e41449be8c39269a5b644628793217e11042bd8f131aa2408c46c81a31ae6236c83e81d123524ccc7149445265e37c46fb815f2b3a563c95592a31e163a74a9f967f253e59d467e8d832b923a849ac8c35291d4cbe46d88d907424cbc18295b9223d4cbe46d88d907423f9499783e71c72522a999c793088215ec2b388c5118642fc46d88c91ffa4ccc78c96991e6e0f940af9465117a500c97e95d91c96396cb1f5333918a23240ae950523e64ccc99b96211bfe55a2864c8bf0882236446d88c1119237bc6f98df505660e8cab182f72192394c9978e3926823ff478c835302ba4ccc9af9337293a36c405592d70dce519aa72d27d17ca444c5d688c10c262dac8bc8b17118a2324465929111b6074446192bd11b2068c8c38a6b14862ba445f918f21224db45b9941d1fba2c2c8e98b77250e41449be92e928264a843c984410af6159ca1790bf1e26354484e90231ae646a415e94e529aa30ccb3088711166360c67e9359279a3cdca608393072a3ff4a188f1904660ee40ae9333266e5884a4e8dc31e16447c9ec8f14a79b33f45d68b6b230e290c57488bf231e42449b68b73119250747ee8b0b23a62ddc943905126fa535461988db11b20af4a728f6b0882354446293cd1e6650c411994f507460bdc97f8e5309763c647858f652a0953d64628b6b14862ba46a89187117e463c46c82bd175a42449b68b73119250747ee8b0b23a62ddc943905126fa53546198cfd1ed611049e68f33286208eca728ffd0f26519445e907d29ea5304a5283e52242562c99a8e19063d53d65d68f5716d62dec7ee8b0b23a62ddc942908327ee3ee48479267250e41449be8c39269a354446288c9072a0ee4ace92a3253e3a84a7a8f1907ca389ca768e5aa9eb2314464815d2c4253d2a18cbad119250747ab8b7b1fba2c2c8e98b77250a420c9fb8fb9211e499c848936d16e64a1c828937d18724d34b6c88d920fa4314ab19321074a0e545c1959d254a4aac94f967f1d425724a5c8f211a8a51141fd9430acc349f44658613118a23640d182bd29ca444c46481d125d2504c45f917911861e4c85f8f1308824274811894d2cc23fccaa188d328ca19bc87e88bd25ae01747b2958f2a4a558a950d113119249f4465929111b607448bc88c31182184c46292bd11b2068c9749413117e253446882bd29ca4a849568ff31f0a38dc99091f3217e51941a69077117a4484b3795d90ff13e16889917911862304309894d119249f4465929111b6074495e88c511b2068c46882bd29ca4a847f98be5175a2c5ca0e8f5716d62dec57492ad230e3f7458591d316ee4a1484193f714d6290c45f918f21224db45b9928720a24df4b6c8c411f72423c93393511aa2)) (q (ReplayFast.packedGroup 6 0x464ca8c90cf24064344a6d94eb25e557cea04951d24fa232caf981a1118e423cac889571d9648348bc88c31d7a399446891ef077e0f2c7fe8f33222623247f188ad0f2243449a280d92c825444a0996cea68b49f4465951d2be6399446891ef078a3b2c7fe908f2b22255c8bc88c3268a22f497682110202411c09680d91df557ce847927d119603648bc8fed211d3b2e84795911d9622faa04d51d24fa232c0d1908f22f203647f64ffda22623248bc88c31ffa502493e88cb211e0364a8e9113119256448f78fe312ae45e44618fed258a3af40d083cb077e3994a0995f3118e2344989920d2a2222b43c8854911a643449db5409a22623248bc88c31ffa4bb445e91ef211e564493e88cb1fc6255ca0495f30a8e4c4aa04d51d211e56444ab9179118649f475e88caa5db547488988c9211e564493e88cb23de3f8c4ab917911864bb4a0493131d7a57ca976d1791186423c02b91ef115e547488988c92b2249f44658fe312ae4bb4992941302a605440f9943b0f76234c7f68ebd248237448c983c907960efc99a90cf11a222fc7b7809b012645c4b418da71fe15476847927d11960364847959124fa232ca8e91ef917e47bc96f94cf118e236493e88cb23ea21c47d188bd211e564488988c9203a504cb759237297a1e5c3c995cf218947be88988c924fa232c96f81d111b647bc8479591299e231c76588d923ea21ac4388fa3117a255c0d18e65268a07a44688547241a0af417396bd248e0c74a8885dd24b6234c90090a4a5bf533c46388d924fa232c8fa887910ee21c47d188bd211e56444ab917911864b7c732934511a20af406c82e72c820c5ca889413219e45248988f0d2dd54b7e93e908f1196036496f54cf91b249f4465908f222623240e581a101b24b7a8fac8d924fa232c8fa908f01b2533c73288d1057a544463981a316d2444c5f29179162e06845c18ae91186231c8c395910c2629b452188c927ca22fc8c792ab2cfe57245d6941d26ee5a3c7dd929f1d4247047df8b0b23a62ddc8eb905126fa30d4b0f8c6924d23d5c5bd929321064fdcb6c8c6d251231047dc907f24ce4d4494589571d963e8c45e8547262646b4469920d1d7a33f46c18d731aa25af43db92010aca4fcc78d8ffb18c64e3493b8d05254e597479081d126b259047ad91a92ace227c8529148a99f22fc46c927d119647d484780d91f4622f4ac89113119245e4461901d25be533ca0981d1118e5bac91b88db0f5a1f1c4248793113e45748a49168a3eb3e8c45e88d9211e56444ab9113119245e4461927d119622cc8fa934501b24074a6788bf2826231cb7587ad294547d646c95911192232c0e88547268a4b7c8fa9023117e3b2c21c959925ae5234b7d857926f24c4c86385db1f0d4d16ac885470346068446388bf1d9610e4b5e93130bb656627d1d08f24fa232c06c8fa2adf722fcac88ecb11b215e496b879726f25bea7d1cfa324fa4d1496f5683a826232446187ed240615e498996832be63dbc094812d06960d34a6353459f464d148bc88c3211e015c46c959112ae184c88988c924fa232c0d181a11cca3af446388bf1d9648347e990752b460ad417391131192423cac8861322f2230c02b95a31bde21dc438927d119646c40a881532826255c72092d90136500446993b3233a486473c540191920ddca008ffd2be6395aad1d5a300fe4e0488b82db25b13f4e93e8be522262eb446c88cb03422e0c8bc8b1711862324a0e8f5703462da45bd929321064fdc84795910c2629b49f293772d1e2ba47df8b0b23a62ddc8eb905126fa5b647328c41118e22fc8c78a4325563eec94f8ea1186a313463691872cfe57248e08c691fa63ee483f926726a24a2c4ab8ecb241a3e8c8d894131d7a360caad8c41268a52ac7d992711f5e3f4493b934511b20ad46fa8def1f4635446b9908f24fa232ca2491d91a0e4a9cb2e83a3223e3f9444f8e611e424d649a38d85209a3f0cacb8d0119fa578446982e504f258b27d1d3451ae6236484795910c2629b488988c927ca4ddcb479179162e230ca0e8f571f722eb493e8be5119607440e588c7170641fc9338fa3034639940f381e916d22ba462088bf14862dec8c38fbf231e4aac949967f16163eec84195c923a64a7c9fb8b771d424d448eb91c120a24df4b6c8c35251631346368c691fa642b46c1965d2ab637bc6fa94ab1f6651249388faf1fa25a4a856d1791186423c02b95910c26444c4649075215a4dec97590b7035a3ff416d90dd06964e04012802b056a400a856d1791186423c02b95910c26444c464836f07ee42b496c807f1ff2445caaa802500563d427d1cfa32226232493e88cb03a2236c44f81cb1706231c9a291791186423c02b8d7311b256443098a6d27ca50745d68b1717ca0364aad901d251a504c5748f652cee42b446983f71b0622fcb2e934f2cbe0c3c3cb8ed6a69f463c7ab8fb920fe499ca558c41269e4ddcb478ae91f7e2c2c8e98b7d2526420c9fb8c3718a24a2c8c38adb15e22c1c9b68b7923ae41449be8c331bea37bca248cfd23c63a8494f92a516ea4774840967f14864aaa7b2c8d9251a31049a2908f24fa232c06c95910c2645e446191131192556ca558be5175a072c5c18b17283a3d5c53693e526ee5a3c7df8b0b23a62df4949908327ee30dc62888c7230e2b6c5788b0726da) (q (ReplayFast.packedGroup 1 0x389479a8ecb2a3a444c464908f2b2249f44658fe312ae45e44618ebd1fda4b140d083c907960efc7329413118e234445f8791241a5194a4088bd2482) (ReplayFast.packedGroup 0 0x24fa232c84780d923de22b4a0495f31c52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002000000000000210002000000000100010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000000000210002000000000100010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002000000000000210002000000000100010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 128, 169, 184, 189, 241, 253] 0x2002000000000000210002000000000100010002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da394718c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb8d6a236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1aa2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3d479873)) (.fork (leaf 0x102a03) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd7da8248)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4d88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10ae0e41a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120810)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfedf63ea)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf37c)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1622bc568ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11562326a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde1ac2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x6704e)) (.fork (leaf 0x16e27c4b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf85e925a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e634c59873)) (.fork (leaf 0x15224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12681c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744c821) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x140850))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd0d9a244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1318b2)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x129822)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb0d5a2b2)) (leaf 0x1171a7)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11c63126e)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3b472865)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbdd742e6)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7)) (.fork (leaf 0x1aa2744a815) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x20220438861) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba16c2a853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x101163) (leaf 0x10de14266)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1025fd260)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5250)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11862926c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce38c63867)) (.fork (leaf 0xee1d439853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11f80e)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe05b9370)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1358ba)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd45a1246)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xee19c1b827)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x108e0a264)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x13625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12a8a4)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb4d62234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x139842)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfa1b435865) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbbd702de)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023c460881)) (.fork (leaf 0x16a2744c895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xf25dd256)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021f42e83d) (leaf 0x142854))) (.fork (.fork (leaf 0x101147) (leaf 0xd9dac248)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x13e25c4781f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ce12266)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1005f93f0)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d46a875)) (.fork (leaf 0x15a2744680d) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe45c1380)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x116e2626c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [126, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c53867)) (.fork (leaf 0x108a0f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10b13d) (leaf 0xc357f2fc)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x7506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e8ac)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1922a444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdf5b736c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16629451883) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b434)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd259d338)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1422741081d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea5cd252)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb2d5e2ba)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11e635270)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x5702e)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12d82a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdcdb224a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f89d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x134838)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d439835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xced96242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10615d) (leaf 0x1035ff260)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c7250)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11a62d26e)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12f82e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2d4568a5)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11462126a)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1181ef)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x105145) (leaf 0xd5da4346)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x109e0c416)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1a626c49883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d53a8)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6d66234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12263d272)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea394718a5)) (.fork (leaf 0xe21b435865) (leaf 0x125643274))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023f460881)) (.fork (leaf 0x1aa2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f63d479873)) (.fork (leaf 0x1021f43a86d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd8daa248)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1338b6)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc29833) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x15222414809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3d472875)) (.fork (leaf 0x19a2b44888d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe3dc037e)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2ec578ab)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13683c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [126, 114, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc2d7e23c)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf95eb25a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844e891) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1d432835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x105e04262)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1388c0)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca31452865)) (.fork (leaf 0xe21bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x4e01c)) (.fork (leaf 0x10e195) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf55e3258)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea19431845) (leaf 0x10e615266)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d439835) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcdd94242)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xea1541a815)) (.fork (leaf 0x1422744d895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x102dfe260)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11018f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc6250)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13783e)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61d439853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfc5f13e0)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19626c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17a2ec4e89b)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x113e2026a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0x102145) (leaf 0xd55a3246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10960b414)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1a625c49883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xed5d3254)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb5d64234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1b43584d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbcd722e2)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x107147) (leaf 0x12589a)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4781f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10d613266)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcbd9031e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1308b0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1288a0)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f63cc5d8b3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762744c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1021c434851) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc4581300)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2102202402803004)) (.fork (leaf 0x10d197) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xfb5ef25c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdfdb836e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c629c51883) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c436)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x123816)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x107607262)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeb5cf252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11a804)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11f637270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf75e725a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdd5b324a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e899) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10fe18268)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1cc32835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x150870))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x103e003fe)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11b62f26e)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc39853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc7d8830e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfe5f525e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x114e2226a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021e43a869) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x124818)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1be2844f81f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10a60d418)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x13a2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb7d68236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12363f272)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da39471865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb956b236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63d4798e3)) (.fork (leaf 0x104a07) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd85a9248)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1722d41c835)) (.fork (leaf 0x13e26c4781f) (leaf 0x154878))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x133836)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc31853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x120890)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d88b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xff5f725e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744888d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x115623444)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11e88c)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf8dea25a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12689c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x110e1a268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d432835) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd159b244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x105603262)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1298a2)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb155b2b4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x138840)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea39452865)) (.fork (leaf 0x10616d) (leaf 0x128649276))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x87)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf4de2258)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdbdb035e)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x15687c))) (.fork (.fork (leaf 0x10a163) (leaf 0x10de14426)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a2540e815)) (.fork (leaf 0x10f19b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd3f8)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe65c5388)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc31853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11f88e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19623c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xe0dba24c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c4e89b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe3bc738af)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd4da2246)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152874))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b264)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x110a1f)) (.fork (leaf 0x16625c49883) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xecdd2254)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb5563234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1398c2)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca38c62865)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x20238460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x14a864))) (.fork (.fork (leaf 0x101153) (leaf 0x12c828)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x104147) (leaf 0x12581a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ce12422)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xcb58f240)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x130830)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x128820)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11762726c)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de39c71867)) (.fork (leaf 0x1021c436851) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc3d802fe)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x79072)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xfadee25c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11e23445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c629451883) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd2d9e33a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10aa13) (leaf 0x106e06262)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeadce252)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb355f2bc)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11ee36270)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc05792f0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5b036)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d8aa)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc32855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcf597242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x4207c0e81b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x10915d) (leaf 0x1035ff3fc)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe75c738c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239c728e3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11ae2e26e)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc29833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc758730c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f8ae)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da394568a5)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114621440)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023c4768d1)) (.fork (leaf 0x106a0b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x10c145) (leaf 0xd65a5348)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2844f81f) (leaf 0x153876))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10a60d264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeedd63aa)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11b806)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122e3e272)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea39471865)) (.fork (leaf 0xe21b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xba56d236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023e460881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xf1ddc256)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021f43685d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd95ab248)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10c611266)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xca58d240)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xffdf83ee)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe45c124e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2ec5a8b3)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1368bc)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3a473867)) (.fork (leaf 0xde19c2782f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xc357f23c)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e82c)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdf5b724c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da394668ad)) (.fork (leaf 0xea1942a835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c336)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x105e04406)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe9dcc252)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb255d2b8)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc3582f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbf57723a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x5602c)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf5de4258)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdc5b1360)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f89d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10e615428)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xce595242)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a26c4a88d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x102dfe3fa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x12223c46889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe6dc638a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1378be)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 23 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc31853) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc6d8623e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12789e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x17e2ec4f89b)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x113e2043e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0xfe1dc33837) (leaf 0x141852))) (.fork (.fork (leaf 0x103145) (leaf 0xd5da4246)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2844f897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x109e0c264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16626c49883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeddd4254)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb6565234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x121e3c272)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239452865)) (.fork (leaf 0x1da1b43584d) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbd5732e4)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x85)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf3de0258)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63dc79873)) (.fork (leaf 0x2022043c871) (leaf 0x14167b284))) (.fork (.fork (leaf 0x109147) (leaf 0xdb5af24a)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x10d613424)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x121812)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x101dfc260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x117e2826c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc4d82302)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x610a212422843084)) (.fork (leaf 0x13225c4a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe05b924c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c62cc51883) (leaf 0x2bd))) (.fork (.fork (leaf 0xda19422825) (leaf 0x13583a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x123896)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1328b4)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16625449883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a824)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb4561234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11fe38270)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc157b2f4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf7de825a)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0x13224444809) (leaf 0x143856))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e899) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x110619268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23b4728ad)) (.fork (leaf 0xea1cc2a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x122894)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744a88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x131832)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11be3026e)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61dc39833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc8589310)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfedf625e)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x114e22442)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x124898)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ae0e264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2644a893) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb8569236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a844)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3df67a38a249ef7244c2ef4f79922614aa7bbc90f0a253dd648984d29ee724441434f71921a09c27b7c90d02513db648880849ed70d2c4924f69917a143c3484f6786860cca7b2c5cd0c7d3d8e32185bd0c393d86398884b10393d7e398884b0ead3d76607874118213d6e5f88f1317e53d663b88775126d3d5e0bf89189eab247c15c8ddd05813d4e48b861d134a186a7a8ca5d14be3cbe288807b12453ca65708f1115c53cae57e8aff1e733ce42ec85db123605244934f39923205140a3891b0bba249a79acb1916363cc60b389170bfe2462796cb0b1e322c3279dc54b017a24727a5cacd15962a844b48aa29e9f039c55b4f4d9e9a2b1c55b8f411e9a3d1479b8ac71e9e29dc5438a991e9a3cdc7a18ac71e9e2b245578ab115422a8c54a8a851e9629d27a0ca8b12ce2a327a7cab714da25645374f4d9e9a3d3c79b8a891e8a29ec7a08a6b1e7a296c79d8f2d1e623cd479c8f2b1e5236c46d789ea9e533ca44fc4f2b9e56281a79ccf3914213cd679a8a1e9e633cc45174f2d9e5a28fa79dcf3b14993d3e79b8f451e863cf479f8a9d153e2a2c5468a8714ee29e45368a6714aa291c7a78f331e5e289c5148a23142e39c450a4f4f946e03a45184f4d9e6e3d147a18ab3156a2a845518f4915322a1c53c8f4b94ca29744a98a5e9e932a8c5508a8b12c22a327a3cf4714263c3450a4f479e5e285a79bca7d1e2e29fa7a2cf431e8229a27a1cf431e8a3cdc7998f2f147228ec5198a271452288c50b8e6f14293d1679f8a489e873cf452b4f419e823cfc79d8a4a9e833cf452c4f3f94823c545214f3d949e3c3c5284f3b9e5a3cdc51e4f2d9e623cb45164f319e6a3cc450e4f359e723cd45074f399e723cec6d78dad13d13cee79489f69e733cac5024f379e5a3ccc5154f2d9e623cb450d4f319e6a3cc45064f359e6a3cdc6d68dab13cd3cde79489f49e6b3cac5014f339e5a3cbc50c4f2d9e623cb45054f319e623ccc6d58da913c93cce79489f29e633cac5004f2f9e5a28247978f311b4e36944f04f319e5227ba797cf2b13f93cb67968f2f1b52369c4f14f2f9e5227c2796c9ff1e5724444fd4f29921a27b2793c0091346002a792c0091342002a791c009133e002a790c009133a002a78fc009132a002a78ec009130e002a78dc005128e001a78cc005128a001a78bc0051286001a78ac0051282001a789c001127e000a788c001127a000a787c0011276000a786c0011272000a785c913121e24ca784c911121a24c2783c90f122624ba782c90d122224b2781c00b12160022780c00b1212002277fc00b120e002277ec00b120a002277dc00b1206002277cc90100153bde47f800a9deb23f40054ef391f2002a778c8f700153bbe47a800a9ddb21f40054eeb90f6002a774c755000d3b9e3a980069dcb1d440034ee38e9e001a770c74d000d3b7e3a580069dbb1d240034edb8e8e001a76cc745000d3b5e3a180069dab1c8c0014ed38e42000a768c71f00053b3e38e80029d9b1c6c0014ecb8e2e002a764c5f5000d3b1e2f980069d8b17c40034ec38bde001a760c5ed000d3afe2f580069d7b17a40034ebb8bce001a75cc5e5000d3ade2f180069d6b16bc0014eb38b5a000a758c5ab00053abe2d480029d5b14f40034eab8a76001a754c539000d3a9e29b80069d4b14d40034ea38a66001a750c531000d3a7e29780069d3b13e40014e9b89ee000a74cc4f500053a5e27980029d2b13c40014e9389de000a748c4ed00053a3e27480069d1b139c0034e8b89ca001a744c4e3000d3a1e27080069d0b137c0034e8389ba001a740c4db000d39fe26c80069cfb135c0034e7b896e000a73cc4b5000539de25980029ceb12c40014e73895e000a738c4ad000539be25580029cdb001c25480049cd7001c25380049cd3001c25280049ccf001c25180049ccb001c25080049cc7001c24f80049cc3000c24e80009cbf000c24d80009cbb000c24c80009cb7000c24b80009cb3000c24a80009caf000c24980009cab0024248800a9ca70024247800a9ca312240044e4f890e0022726c4850011392e23e80089c9310b40044e4788560022722c36f0011390e1b680089c830a7c0024e3f853a001271ec29b000938ee14c80049c730a5c0024e37852a001271ac293000938ce14880049c63097c0004e2f84ba0002716c25b000138ae12c80009c53095c0004e2784aa0002712c2510011388e12780089c4309340044e1f82b6001270ec1590009386e0ab80049c3305540024e1782a6001270ac1510009384e0a780049c2305340024e0f82960012706c11f0001382e08e80009c13046c0004e0782320002702c1170001380e08a80009c0302640024dff812e00126fec095000937ee04980049bf302440024df7811e00126fac08d000937ce04580049be302240024def80d200026f6c067000137ae03280009bd3018c0004de780c200026f2c05f0001378e02e80049bc3016c0024ddf80b200126eec0570009376e02a80049bb3014c0024dd780a200126eac02d0001374e01580009ba300a40004dcf804e00026e6c0250001372e0028023000d37260028021000d371e002801f000d3716002801d000d370e002801b000d37060028019000d36fe0008017000536f60008015000536ee0008013000536e60008011000536de000800f000536d6000800d0005) (ReplayFast.packedGroup 6 0x419c437892907f61fd446c8838a17342b46ee8dcd218e402480689270e8224841688875006200d46e78dd9205603e448a8033123e409c6e889171fde40b478a8f0d217221bc49483fb0fea249c84188d9108641747548e9f21854176785905d1dd226bc86150b9a15a37746e6900d124e00c401a8dcf1bb240ac07c89150066247c8138dd1122e3fbc8168f152171432e5a88b64a1932e640f78b9aa18f24648568ddd1b9a421449450c58e5e3c2a85cd01f11b2420c86189af1d3e42e43d950c391b21eb43a09008a18323643c490bf8e7a42f63d989af0f5942ee48e85fb0dc542e676b8f0aa16f24a41be841b213142d634185c503de070c22f846121671e9449150b1a16224aa809c875213d3abe7498eaf1e0d42c685883771042230c4629013124542c64958447089a0bdc49188c90f4940561bb9014a15f24a41be841d213142b6490836112493b3648f8ecd1da61d92855c91b0e1e148433a9046a153082c48e50a1a1422452835d06b122d429e30090a58b7216c282ed05d124d427e84f8928a147245c31686310c3142862ba857f0ad5427e1fc899707f941c6494841b20e1417646c873b20ba20e42e9903aa1330fe4494502f9aba3c846af505d924e236439d8ffb0f66148c82e8fe710853fbe37686fb1fde2474846c97f04154176751901aa13b090407d502b922e00cc48f88672056373c6e8909d1b9e37346ec905d212e37748068927211a40248178031122a00cc48f9027122e00d478a86ed0bf641cc837901f213224ac6e68ddd20ba403449390031b9e249419883050afa3faa84ec95720e940de3769036a1373c2c39787a4a133373c3a09003124a0cc484989230f0e23643d6509792ae03d284ac8a7139a22b2849c925066a2644198502f9b9e00c4019891f20ba245c6ec80351ba2373481789572057400c82e8ddd1b8a37046e68db91b6a40aa848cc8519353db66798f1f19e941fe6bf907ea05740ac7b6508da11a24a2847cfd10f59423648c905d1bba3734842508b93261132844c6a31235421e1bb8448a05740ac043842905194216490842105a1420e3c69032a1033b5c77190769e473c8c6c4507f9e46361a82cd059124541f64248847126d3fde2fc85d31fed416e1ba905aa0f71c3c38387132002246a83cc44f12fa111a83bc83f124d3b8e48f8ee31dce1d8a83ac91d041a25ec8085073922a1bb42a2856a9daf247c76b8ed90ec541c61b983f8a0df245c30c8ebf0c2d419e8338916a0db249c41d89df107d407e754901ea0d73b147608614a03f407c785504ba096245a823d047123540868108914a0d3150427d50679d8e3b0c30a50658b7e3c2a831c92108420b4a81fc33312494086810903f206e40b280fc91f203e3b943b150618cc216c282fc45f0895417649083611249416e4958473202941164729044a0b30c6c4c6831ca03f3aa480f50578c8a18fa82ac91908423fa2829c6450c9224da828cd2d07c234ba827c6450e313c8e6c18f231b0941362eb8838a05f40bc48a504b9d6e3ae430a50498cf219dc783504791b641162eb8698a0771e2c81d50438dba273437150418cea19cc783502da05a245281fc9150dda15142b44e9d9d3a3c1a81ec5d71231400648e81b1202140be813902f0dda400281dc7891e0d40e60c48918a06f247437d81a5041540d631b89c10c7140ce1988924a0633c2c3978762a05f247448a820d01ea1bec816c5691366159a815d009201a3dce7b990298e82249a813c7e1204b0cd44924fef923a1bec7f75023922e185c4e08614a02b24ac0ce9014a04324943ec87e112460bdc199501f9dc23c2a80ec7b113b21eaa80dcee91e15406639a88b7103139561ab8e550821405e106891c9fa73f4c491501588ba1132809c2f708954046104891ca01f246c33788db0d3140364909009131e0b42805c92110ea0b42804c2d51241401e337892aa00b3c8c23f5003810614a448d5001924a245407a83350a8a1f842b44fff9232050c20e8f569ffb245c26286470c3d3fee3d48edb0f5d3fe648d88dd0d313fde78886670b6e16c27fac14307993fce48d813703c93fc648c85d30c6d3fbe0cb82129fdb1cf43d44feb8f62274c3d74fe9830624627f3c7f70ff23c1a7f2c91d036e05b41044fe385f60bdc3d48fe191b224aa7efc56d12293f761be8fdb88e6111a7ecc47511d6246a7e8c7b71fa13f5e492834906663f5618083031e093f4e7dc87a11fa31eec7854fcf8ae224527e6c08103b93f2e2e987f90b613f2648c8641137e18ea7e0c37d124e0ddc1c688cb1f813f1e07f81011e113f164c186909f87233445e844c9f831ccc425881a9f7f1dec3bf8f069f7b246c0f2897103c13eee1a489149f73248c3ce8ee10f413ede17c82f51e093ed67b389249f670bfc17e8f049f63108c2004faf85b60b847844fad9b4636ca7adcf5b17f93eae7ad8bfa9f533d6c5fc4fa79eb62fda7d2cf5b17e93cb67968b169f473cb458a4fa19e5a2c4a7cfcf2d16213e767968b0e9e573cac5844f9b9e562c1a7cccf2b16093e5e7958b029f2b3cac5804f299e522bb27c9cf2915d53e467948ae89f1f3ca45734f8d9e522b927c5cf4d15b93e2679b8a869f0f3cdc5424f859e6e2a0a7c1cf3715013e067a18a649e7b3cf452a4f7f9e7a294a79fcf3f148d3cce79f8a449e8f28dc7a38f331451)) (q (ReplayFast.packedGroup 6 0x1b6448e51a19e4e12328a5c3e307d224d27a0c86721f620628c1c03b123e132c48b4f919f22460c56a8acd15963d048c18ad51e962b2c5668ad70b362adc55d8aa722962a2c79d8a8c9e83041c48a4f3d816224928c1d1831e7a2adc7a091a12306467c8a58aa9151e3e0c89a8f511efe3ccc8a38f7d1442252c51151a1a30624545518aa7233e452a7a0caa1154e3d048a5519f95160294546519d832e08dc10a50ad996642b465a519b923a1b6c4e286dea33302e405a8f04a32f0d3c81251959232058409e8f56a32724542639072a3232d2c3258b4ca31f0dec782518d9e4e12328c5c9150146041406d4f659232190c7b2511592323f2488a86471e1546263e487cf126d461e1ff8928a28f451c51a4f3d9e7a2afa89ed13d1af1461689e8d76a3073cf45604f519ea2298289ad13514e1460649187350fb61e728bfc1c512da07228bec92306920d3c48f917b8e6a1e928bccc6105c6318a8bbcb990d562e6a8baccb30f7a32d28b9c9190e0e133c32051719e363c228b7cbd71e8a2f528b6cba717522e645cd8b8d130a2e128b5c699123545a6492833112be0ce28b3c2bd123d459614083d6a2c71c1c36c51618dd21b6a8afc423124145760a183d4a2b7247c1608949057945667ea8450a2af246c0f1913907aa37d4873515592520e0420e83f8a2a702ec10a5151830e24628a7c92106c244128a6c7b90f6a24da7edc77d0f023f6c4954f8b922a03844a480dc9e9f246c0f381e29e93249419e835d06713cde48d85271ff13d167a282490e1624627a2c23f123941e683c892a9e8724642eb8e209e9b3cb48274e8d923e3a1474687629f0f0c8c3de89229f130b4c4904f2987a2249a795cf0d09713cb62e289169e8f31841798c62a29345247a38f2d1e563e4c57d8f291f123e1c7a68f431e8a3cdc56e8acb15be2a2c7a48f4f151a2a2c5668acb14ba297c061855512293d3e5328a791e9e2a2c56580e314d93d3e5438a75150a2a6c5578f4f15853e1e7c38a951f163d2c5554f899f163d2c7c48aaf158a3d3456f4f479e6a2c928a4cb27166d3cfe79a8b229f273e4c79f8f3d158a45247c48ab09e7f2b6c79e8abf156e2b64566896b15953cf68a48aad15563d248a5cf85152145267c28f87152d3e167c2914922963cf479f91471e8d452e7a88a62a29344d45395147946242d4519514597c63c745f25143983a3c6c60f5141924a339c1b28ce8a27f245c6a4886b1a9544f66ba90fb1ae53e066c98f251b2944ee6cd8f271b393e267c38a9b1f1244d47a28a769f0f3e1c89d8f511f0144ee89a8a749ea329747a8891500f2297a79ac91716323cd448e860516353d764908c11181e3d741428926a273077448d51379236175c38186a0a26b29b48018a6ea2672b2c56691318b4e1684785500f9236175c381900ea25f24640bf8e11030544b639987a4a257130430f51298b9a18f2893c7d70fa624da892c5090d21402e48a834b0686402c7ef51238f0a141427d51218a82150c783511f9a5a0f9c697511d9d1e3c2a88dc923222e275c3d15119903a274440f51178f36248a88ac9191c423ae431d5113923604ec86c51119256228c4eb88aaa21f079448d510d9be237d40e1510b9c0237ec0e151099252106c2005107889624aa882c9211f5e3c24021900ca207186448b51018692247a87fc049059d3cc67988605123943f61828924a1f722ec230892aa1f3165478550f7924a02ec1b08334a1eb06640cd8f04a1e722dc3f488aca1e31bc448b50ef880e103449a50ed8ade2452875c14103b943a60cd806aa1cf0f741ef8f08a1cb029c0558f04a1c70e2c1c48f04a1c32484169894f05ad437e3b787791e15437649187a113a21e8a709c9271c26387c1e950db8f3a248a86cc1e903c5435e0ee81e11c2643560f58f08a1a7247437085850db5434610d82250db5433e2d185a5126d43364268849108e212c785859d0b3e24da861cd2d109e34ba833c7cd0fa23c2a836c9231e1614047e887a2a09f070c4a881c69c4318dc48c50b187f624a285ac04f12413b363fa83fa9d5f14142b450818cb2195449b507b92322484842842120aa0b3c0bf8e351c223c227f7c8d911ba249c7ff891aa0572474376902aa0431ac43568936a0bb2474382866f0dbd431e37686daa15b1f143e08f0aa05724742fd85450e0e410a6e7c96f0309377648b8033123e00c448a8dd91bba00d478a8dd11b9a373c786902b215a03e4863892b10ce40dc82e90231242402480682d1124e21d43a085bf122a247c8138917125640dc8108fef124e219c811907b203e3c2c2dc90811e72175c48d819d1d5e246c48f90271dc6249c797892b1d9a1c9c3b28763216a3b543b6876b1252210c492847503be07748588e2111a2238449b8597209d3abe78385052126248a840cee3124e24ac8408eaf123e42043938ed50ec93abe41d8f071d5e150428290bb1246069422f906d20cd417648c8dcd215a37748428928a0cf113423a88e9123541b61c689289fdf245428590931245402e2858922a18f37348568ddd201a431c8568ddd1b9a249c8058f0d124e3fbc8638dcf1b9a376481590ad01f242ac7f3891b0bae236c6ee88390e82402285cc2d112413fbe8638dcf1b9a42b401889150066247c6e88035122e37747f7892120124034168892710ea1d0485c85cd20da) (ReplayFast.packedGroup 6 0x4a4e7ae929318fd3d767ae929118d13d768b78f5d18a545be8b78fa71f423e94603516fa2de30fa7d3d28d1f4e4a3c5e6528da5164a345db528ba5124a2c5d05289a50a4a245c55285a50a4a1c5ba52859f1a4a145b34f8d9f2a3e345a94f959e6a3e545a04f359f3a3cd4597516182ca24740b59161122d4b867868049005d4b7e48e86090e0e153c36c50618c0e1fb478885d30b764182853cf110fe619dc85352dd8e2a178296dc8f309a94b664788514a5af092c11452d5849604ba969c36b06b54b461b5828ea27b11ec13c4f8188f604aa89fc48305153e1624082749f233e447c251359f222aec89a913f15a53e767c88f9d1f022af2817d02f22794a7694e913ca54340bc95052cfa53a4a82966cd2b1a754b2e6948d3aa59334ac69c52c79a5234e2962cd091a314b0e6848d16a583335c79952bf995e331a95eccb119894aee6578cc4a573321464e52b7990e326a95acc5d18e54ace62f8c72a563317c63a52af9f1e31227adcbc11eb54ab65e18f5aa5572e5c5d552a9972a2eaa953cb9717593e4e5b68b7ea29345245ae4f8595763e727c8cf911f0a2a4a7c8ca8f15513eb66c68fac9f37362c7d64fa39b1a364279fcd8b1b214a969528b46a2934a948a48b489f3f3e7c59852a5a54a3cfc7d18f9b1f223e4c57c52a59f3e2cd2951cf9f16653eb66c78fac9e473604791513d9ae244f2950cd6f227946166b69184a53f35ac8c2502f9a8e40ba94ecd45205d451e6a19146a28335048a34f7d9a7e3df2799cce51e653dfe6718f7e9edb33847b6914119d93db67b68cf8a53732dc94ccca1252f323494acc7b25273194948cc4f1ebb45bc61d4f8f981a3e3a7cbcc0b1f2d3e666048f98a28730147d0516f9f4a45bc8a18c031eba304a8a1d143184145be6158c2c9eb72f4c7ad4fab97a23eaa7d4cbcf1f5145165e58fa69f4b4a3c7d29145179245bc5ec5145a28a2f9a947cbb3251b2e74945cb8725132dc4943cb63250b2d3c7c6cb3d1f2b3cd45954f9d95a244d279ad13f1e6a3e747ca8af3159e3e3279acf35163944fe55c8f81951e2a927c1ca231f0544ee5108f829f5b3eb489d8f811b3144ee89d8da09f5b3eb489f8f811b2d44fe89d8d9ea05f40bc6ad913f1aa140be8178d64a28f451c6ac913f1a9d451e8178d629efb3df46ab913f1a993df68178d609e673ccc8a08cf09e673db467e4f7f9efe45046774f7f9eda33ea7a8cf51228233aa7a8cf6d19ed3e3e7c78f511eba306a7a8d14318513e3e6158c349f2f3e5c7c78f5d18313e3e8a18c269f2f30ac6194f999f323e5c7ae8c169f2f450c6124f99985630c27d0cfa11f323d7460a4f99a286308a7d0cc2b185d3d6e7ad8fa122de2f827d0d14517dd3eae7d58fa122de2f7a7d0d14517d93ea67d48fa122de2f727d0d14517d53e9e7d38fa122de2f6a7d0d14517d13e7e7cf8fa11f222bdc7cc4f9f9e6a2c8289ad1351f3e3e5c7c78af4a26b3cd458f4f839f0644d47a88f7f1e663df48a352838992460c48a528187061fbc493527f9aa6457c6aa527d99ba3dac66d527b86d2248286bd0d7123543a6787808121d149e67888161027a04828bec34522f949de1a28923116e45f293acf0f0a0213ea939c9230f8e44b2894c9190c8644a2938cf0f00de01aa895c9170c8e44aa937cf0f013a0204035526d80922482891cf0f2245433605d81ad046e05b410a50a59e224292879d0f31255436648d813721b1433e4238849219e4332757c9150a8e3aba834cf0f20d149ae46c892711ba237c7fa891a9ec73d8c48b526992360f141e381dc9ebf3c6c7af4fcb9e223f2a7eecfdd1255499e1fc8928a4cb107c793835f0919498e48a856b13563f3a930c91d215225cc107525f889a24aa84bd09701f13fde3fc8ff6a087410c48e525d9e2e026a92dc63b123149663208918a4af11344955255888e24aa929c44f125549461e68926a49f1a8448d524d8d3a246a925c69f1235492634d891a9e3b3c7438c52478c7a2462922c63f1231490e30f8916a4830c64491523f9e261c9291ecf2110fd48ee41d8926a473210c4935237907a249a91acf1b0ead48ce41c8926a46321044934f259e4a122a917c0dd122948b619c8924a4570cdc49252298ad22452913c567122948962b58914a4471b7c48e52218db6247290fcf170a7d48763d18922a4371e7c4914f79a0063de290ccf1304c1485e3d08922a42b3c542754f1f9e3e1f9a909c769123d48463b3891ea41f3c44090520d8636248a905c31f1245482678f8370a40f0c7449152059e3217da901cf0f00d548060708914a3ff036448a51fd81b624528fdc0df122947e615c891ea3ef3c3401751f5830a24628f9c3cf124d47c61eb8926a3df0f5449351ed87a6249a8f5cf1902b947a6790842ea3cf060448c51e587f624a28f1c3ff125147861fe89289ef73ce47bd51df9e2216c28eec1df1235476e0f0891aa3b33c7412951d783c6246a8eac2c1123d474e15f891ea3a30aec48f51cf880224a28e6c61b122d472e30a8916a393187448b51c78ec6247a8e2c617122d470e3b2891ea3833c9447d51bf85ae24828dec2cf124146ee453892aa37322ac49551b7914624aa8dac6e1123946ce456892aa36322a449551af914a24aa8d6c449125546ae107891ca353084448e51a79e1e13ea8d2c6e31239468e36e891ca33f))) (q (q (ReplayFast.packedGroup 6 0x50e49048934a8e3486c4e79216a8df1e0c3c28f06a8db236c9fec8b727f951ae48b924328d326ec8815039a3ce25d481c5467925210840b49098a3ff24541a4803723fd51965cc81ff1735518e14287b2a8c3247c170803923a5517e495866f11ba46daa2ec66f1235516e28f87aca8b32b342cd8acaa8af3cb42e181c8a8ab044408790eea8a72474337891d20ba1c144e186d8a8a324643839258a89f1fa498e881ea89b4bf49d38f06a89724740b282352351512669a8d372186347469054478e663c2aa22c9170976510e37b91c4a88334b4a0e8d2ea87f247411b80a1235550f67c1913b1f2a432c7c69191167550ee8f2899923c150e616e82df126947ee03b807921b547f648a91fd12a247eaa1bc91d234646d42a79048a86b31344908c6f18e250ce8bc8c55286330dc620542f98d631b48bc8c37250d4986057821b24c150b642783f1124d50ae376807712294e9e45b91498e5a2062a13d13b164e509c8a453ab925233fc9408d00a2772bbc7968af0a4ff49fc4944f83922e3e0c941913aa72f4e5c9d5891ea4fb337466d942924fa4e9c48f5429a8062452a13cf9f25494d969b28922a84b106c2015423a1be4032a10c41b24a1507e01f8ddd23ed507642d88591e15506e566810715953b7676e9230a8333a447388f06a82f3b9476c87aaa82b23744759252a8271de4806538da71a24929b8c91b0a364dc2a08c5970b3224daa07c9ab216550367728edf2435502e2909068a81324740b2823b20e9501e48b88670b86408aa02c2812431500ea0187e106a2247aa01c7df124540d681a89189dbb3b74919540188a611429ffc9190c86172c92c53fd8fd246ea908d21124254fee1748f08a7f311cc22853f7922e190c2de8f6327eb269c92153f3880a24d29cac91d046a4e529f8c6431e154fbe8019138a7db237429387a8a7d7348469853e9969606545a6513597321acc5cd4f4ba3222cec94c4f919f223d2c89a53e78322044c8ec53e598d64f8e6208c54a7c32d2c3298b4ca7bf1bdc7b44dd99a5a216c697522fa45e37648ff53db9fa242f47f5873b27b54f767e890bca7b7147478553d9923217349188ec724893ca64938f29131e47ba9ebc9170b7a194c8e453d58f7614743d753d39a1e34829e8c73b1e154f3e4918739121a09ca9e6c07303ee45fa9e5cf3f1f353a0648c8f430bae3a029e4cb6f16ed4f1e48c891b0b9649147629088a78b246448d85cb249e3b1492253c38a0e4bf29e0cfc701f14efe5cc86b51735419e659906719694ef67568ea7242d4eee0898f089d77492c75d916a9d5342cc75490daa77306b40d78f04a76f06840d18f04a76b01fc92e53b39916324a9d8cb4b0c9a2d329d7c04123cd4eb64938d1d20a24b1c6928d3527014eae5ff873718014ea646c8479124d4e9e66d92ff19b94df61ed937ca74b087c10c8934a74716cc8ef53a191ba149c79b8ebb24953a067409244a423269c908539fa3be3c1a9cecf31122d4e6e6558cc0a7333a3c7419258a72f2ffc9a18c00a72b059480853938836473a9c8c28324314e3e7e887aea00308dc800538d868a40fa743d1c51d0e47229c5c9b922054e2668993879a4a34d29c2c16512314e0e1b091689f0f3e1c7845381a59e4504791929f1e7e41fc7cd537f8b86472a9bec3d912694dee3548f0aa6f317e42fe8f06a6ef2ddc5c65315a62a24a29bac507234d4dce494841d26a94dc6354924aa6df140c8d3536d90323b0c410536b9236172c353924ea6d33b2475e924ea6cf1cd4744d1c31d12484a84dc9231fa63f44286909aa6cb3f44785872f24394d8e22f91aca6c3248c39a88cb21b54d4e9a98928a6bf247c263886723854d7629191a6a6b710542015359922a1f642639357922a143c37b9228a6ab24a40b29098a6a705942109098a6a3105420291cea69f247410c822b23554d3648d85d70a4e23948b5533d8dda4cf29a5c0bb046e03c29a4c1d103a63d5a805c923119646027ddcfbb0692164c80553478dd242ea9a2c0a9015a3c129a1c73904d6248a9a0c81f263a3a1474591caa3b747744b791daa67f1ba499ec5fb0dc94cee8af91e0a673467c4e19222a66f18243038f06a66b2454867931d0982498a999c23504294cc68578918a65f180c3008f06a65b12fc795532b827e483a994d1d11316474a993c60121494c9648a850b0b263f7a991c7eb0fda3c1a990c165122e1ba479891a4a63f102c98a531d90962134785531b82ca245c79890c69e5f3cbc48a53199e8a08d49114dcf9232373c7f45317815a4c0a98ad1e512ea473a8c7c379231d4c4e117824312694c4637f86e720854c3e1319218a61b24ac22f81ab220d4c2e0da81b31e094c2609e920ea60f0e1c1c28f04a60b116c2285303806e05a48fb53018a9a469a97fc3530fb6248a97ec7f10fe63c1a97dcecf1daa48ca97cc91d0bf61ba48da52f7881624a41b99108a5eb1dbc979c2e3123d4bc620591e2a5df343469152ed9a1a347a7a8cd0319be3d42975ccb919954ba66478ca8a5cf323c65152e598ce31f2971d16f18a14a1e61e8c50a28730f462b5145a28a450a947cb9f17693e965cf8bba9f434a145c44fa796e62e22948cb73171d3e367c68b64a52b2cb45a24f359e6a2cfa94ccb2d167d4a6e94b929b19994a5e94b929919754a5e949929719494a4e94992951921) (ReplayFast.packedGroup 6 0x20f443a8741059d378e6f1907aa60f36f4983556b9faa2492a7bce5d29ed55a648e821b276e46aa9ecd3d9124d503610d80af02ca4ccaa6ad4d51251517611d945ca903237448d88d9275252029fed3fd125551b6a36892aa7434e8448d53318bf63cc49985347a68e2472a07c6630a0e4c02988d31112394bc69788928a63f4c7c4945029a2be100288fcd2d1a5e447c81454e7a9ce2472995c381265551c6a388922a07340e448c4edf9dbe248c772940f28194ce699c891ca6534ca448f52f7a5ee24a27bbcf2f1eed3dc69a18f70aacf4d0c486826eaacb4d0c486826ca52b4a8c94a556380fe03daa99d5331235558611b891aaabf22f48d8555d91ba46c2aadc37f2ab30e0478255578cca46baaa9c3812aa5555649590e32359554e940837f06fa3c144958f0d116e41048dd5551a1c64862aa7c8b71255553697e91baaa971cd448f554992561df446c93fcaa8f102c8f2554586fe5012aa1ccd31efd550602591f6aa7f087410b8934a60f4c1ca02553d81823c12a9dc4c7250647e2a9cc77d125554de493884b0e7648daa9acedd1e1541a62829068aa6708dc7de5531809203e2a97c5c7274554b61b0833a9e7702cc05b8f049e7b3cf479d8914a6bf1cd49af552b81ee253407c5529a4fa4b0aa93d0d523b9542e8618926aa135424a858934aa27544c8ba89229beb03dc4a780fa9be337c46fa81c49f1724540398f8aaa4b32f4a91d48b199e3db2a90c91d1b9237048d192211e8a272486b807f1235547e9919118a3b737246e0891b21aa01fc8ed4dfd90aa34ba700d1db123537ee6fd8e01038937de6fb8dfd038954766e48dc1123608dc86b551b922a3f7c4d290eca7e3191c9f85519883a249aa8bc66d0cd63c1aa8acec71e154ed66e48dc71b8243549da551399660ca465a5511959a042c56555039bee540aa87c8c3238154368d189c92441542e630950718c554266318c6105da2482a83c2f112414bae97593aaaa0b24742fd87032369540e6fe81c2a9bb24640b294dcaa030d0c49154ff923a467c4da91b4a9fb041c2d08914a9f7492c4de924ca9f3249c1ef813b1e5153de7df9374a9eb245c26386fb238938fe71f8f089bf307046fc81c6a9e7246c5c1917729e32e345d15443922e131ca215495922a2a8ca4a5389a9124e229dacfc7276943560f490d49c6f0bdc22f8450a4a3494471b91eea9df16fc40c54ed9232190c2e59244a9d724ac239819d24bd4116822891a9ff3246c29286751ff153a60b78db5006e43928a5c103020a452c7e353f388124fca8b6cba922da2e0c5c654e7a352257480854e5a63a48c2a71c8d921e5439678290e523ed3cae2fe84bb1e5544d689a93bf1e1540a61f68934a92f525c81451d1923e459c4c491d09d3b3f9c74e54e18f7a4012a6fd4891a2553762108f56a9b7035c06981c0a9b312ec8e254d78a163c2aa6ac42125e1534e493841d24a15346493841d23dd533e1f7884f124d5336078895b01e54cae0b0932aa997400c3d65343a6861cdc48f54c99c720bac78450c7923a4cbc86354c78e0a45aaa62c04d210941564939239137e48daa57c919295e378e4908919008a108485c8de320a9530e0219096a98322dc3f494b89e5f01e479754bfa83a3c5478454bd924e42e4804915f0e8248caa5dc665117a22baa5cc81b13762082a5bc66f11b622baa5ac12303d2413aa59cfc72963010c07c5151824a070291fc73d247d524648e9491236a19bc8eec91b23ae255c8ee51f5923247d44a69150a95f013483d54ad9e62478aa55c2250381517648e8f450482517499c54a98e7a1cfc8f854a780723c22a52c2411ead528e3f48e9d91b222ba6f9c0f51be603c2769ce791da63a72744c925068a0bec81f5213a4263a247728f0aa6b710149ad54a190d2478287cc59321f138660e08e190389527e0818105126952760918135241d526e48b85c310d6471299fc707267d4c3643591e0a10f24ac22d9086a93324aca4c838b261a438aa4cc92b08be495c92981a91f654c367d9930ca92f0a144905495a8363e729fcc45d27f1524e4928fb7271952467a2870323ad523e22f92409ea3028c05d89151e7646929c0c207234a152c0528914a893248ca07921aa4ff49fc69392cd28924e029d6d27f27594b0693f9380a53b49fc94e527da4fa4b029d5d3ab24fa3d427bed27f1ef93db693e8f6ca54744ec9515145a72e45128b7d13b272e3e0c8b78c569f334e5c7cc528ba2763e0c9458bba9f2f4e5c7cb52afa72e4aba7cfd13b1f3d4a9689d92a4a5273e0c9cb913b2526328a971cf8322764e5c9714fa1a2763e0c7d05289a2763e0c9444f5d9f0644ec9cb8f5d18f93cd67c1913b1e694a3689d8f83251952367c1913b25162ed27c6d13b1f063e327cad13b1f063e527ced13b1f063e727c8d13b1f063e42942d13b1f064a145c74f93a84e3e4a967d27f259d40be93f902ea54349fc9505147a4fe451a8a0d27f22814b169d592c4a5874eac9614f7fa4fa3dfa799d27d19b23ccaa45d3ab1a0952269d58d06a90f151c2a48f06a90b11dc20c8363048a4682a41c15f02c63c128b1d16312395206493947f8286475aa3ecf31122d51ee4918f0728de1ca486d547982da05bc7825477a1922e9aa34c917225613043239468a8eb19ac33689190e06249c2eb92fb1e0e4cdc73b8f42a8e7)) (q (ReplayFast.packedGroup 6 0x249c2e6884d2c294dee353937aace301fc079566f84620424ab1566d8266483ab35d19920653d7688b965d2c5231347ae5669a1922e0ab33d5f71e2e5072b32d61f268d598e5d28b6f1f4d3e967d28fa89c7f43ec1d68735104156c68d889dd2b6137fe6ff8de11c7d59862628f0aacbf597c4938d7b11ce35f2b2fcd7b2ade35f2b2ec92518ee597463b878118f1597649182fb18f145b65c9916cacb73ce4ab788371e515316a628920acb3249479e83612125595e0ff81fb1e11445e5af962316c151de48d8b85172251dab11c1a7123a19c40cf891aa10f24ac17b90869ed73dacb11891e9ed7248c8b4922d122a3dac88b5655821a03cab29cddf1e115946b04948aac9f537c692564d90962082b25d28f228959269418916ac8f4b9c9755645909652e2b21ced91dce4152b20cb6f21922ddca784edb9db63ba482a563f924a0d840519024ac7b24941b080a3245558eeaf291e0ac7324a41bb931e9ef342f47bc87acac6f43f48195635924210848de56338f5a400c07855018f1a1df4a80922aac63049493c562f924210848de562da80648b2b15d0d5221d3e76b148f9d292958a65458f3d151957ce5bc8b8d2be5589ea458c58ac4b248c3ec9116ac47248c91691690fb6245488bc50f222d5886a4f90969f6357947d852d997621b4c5d74f779eee4b64296561f8cc2198c7834f9d9f3a3e44a2c8ab6ac3b248c81290330fb61e34859561b9252102c1bb91ceac3305949995617922e4a0ca355615a0ee274c91856139d4e4372b08c16102d23f52b07c92506ba0d04812534d92361c3c9a6560d92560df4a75557f867e55fab05cfa917462ee2ac9c91d034a46a27d5c9230a1e58127d4d2a51f514a6e952929a9eb74a949558b931eb62e9c9578bbd256a3eac848948b25763164a948c6f258e320cac992c0a28b4a948a25609a54a3eaa956d2a52559581e9528f5aa5c74a949714f5da54a3d72b02c923117a436ab01c8b12821580648e8235202157fe05c804723ed37ae6f38deb227157f648a87d9098e48a29c4c92b117a1df48dd52b78842427aafdcc4118b657ec9588c83256e325c95d8cab2a523304963954327124b02afdcc5b28694f265d3916d22ee4f22afcc92b0cde23bc46b91b0abef533ca168f08a5034a0449453c5abca102c88c55e7923a512c4ae9394abd357a44ed95e6a78f246c9e389b1278957d65a5865b169957ce8648ba2abe3342c68755ef8bf6245aa5fd42d297d54567439515239157b62ac855728d557ae22c8f24abd31e5c3ca8816abcf1e5c3ca8818abcb103c434891eabc7249c91989db247557863dd8e9f0f5d4b369528d1b124e4a445d18bb91f52310462a8c6b1902324c6538cbd2a463e3c69292cd1f4e4a3c8a2928725ca4b9c9758d111a4234dc8a0902f1e464f2c83f91851efa430c69853fb98c2318c7a393faa94722dca5155df9b7e36e47ea8924abbb496492290b522be46f2aedcf451ff1576692189a72391477e7338e6b26c957267e595c923bd575e37386ef126d5756ae18f4c9fa73f4c49155d39e363c2aa5fd4cf297d57464939421083638548f855cf9fa2560428f8feaab9b071c0e1956d1e5e48a27e9d4d71fa54ed603993b4ab07248c3db9582ab97346c97b8d0aa843508449355c9924e3ce4a1055c79cb239742fc85b90ba256aaa8ec07f2a3957164908faf20c5534e493814329a5570e0f681e7126937d603f8df4ab833ce48eb55bf923607a409d91dcab7b24848df894f1f1156ee33386691e0d56e663090df18c556de2de86a72b6b190c90255b39242109c02691bc9feb249c2138ff4ab6324ac3c691b6a1db245487689a5264956be1b0804923ee032407a52a5978e55b45e252c5a58a4a94ad68b42a54b4a945ac55ad96962d3459d8977167156ae97e939ea71b0bdc9c655a98b861cd4ad3c81713b62062ad2c703017624729abd357122d568e4268923263a142c7e95571aae24262711c1c11c46070aad0c979037d567e8af841b2461567619d834d068224d27fac92708e63fd27d9c92b1f664d8a9c9c37d2725405680a892aab3715342a78f06ab33248402683612379565e28291a69be31ea44ea87aa9bf73c2486a80751bef37dc6fd8df124b956560b28214ab27325c69a8cab1a4a3304aa194dea11b24748469016a42f485ca3895919ed6247aac7c92506c2424aabdd57b12494006800891ca667065c999558d8f123fb2ac5d5232b1345d465e5587922e190c2df91c8ab0b49ec81255838e665122ac0cfd11e161cec3d9557f868e24d2abec91d043602bc854557b868648b2876c9150a16164c8765447916e4c74a2794c10b7e511aabcc37f070254f2953c91d01765022905cb9903f62e6a903c923240e255490551a9923a42a44b191a8a5574aac9538b9917362e445c2898517053a969128ea5245155de10d81a5042955d687d88b729d53e6649591af139646caa44cc6118c645e43bb891ea2af455c493527da4fa5222799cf3329114b0e79992c29f533ea47cc52c5a54a2d6aa44d48925893e3ea448d149edb3db465c8cd0a5374eac9cb8f8322764a6a7cbcf97272e3e3c62555739f2e311aa45cf9718893db67b6948a9eff33547bf553d817e54f2ab8d15f125155be4758479123555b648b82250df62452878d32f21e21b92a5ed00d297941ee49089271082) (q (ReplayFast.packedGroup 6 0x3c8c7d14f3f9e463cfab42d68525715d96b428c98ad135a1464b52c5a58a5a22b04cbbf2c115a1e5ab9686aeb75d6c48d561da1265872b9bd73712495b76b6e891cacfb3cf4b3e5759aeb224927d4cfa912494e369c68924ad235a4449156afad5e2452b6cd6d9123955863329560add35ba448b56edadda248ab69d6d3125556c6ad8892a9c7f21a471f51df9cda477a9c9d39312515d8e95b8928a9ef395ca7b53079b724c1abb0c361124950360cb940ca28b55b411354f3a5020e3aba5d74b12495b8604f96e0ad075a0c4915679acf22492b0ad615124d54be2fc952ea64f19ac3f685d5264d3dbe7968f6e9eeb42d47ba572bae5653caaf9d5f329e53e867d09144aebf0fcc1fa8fc6a0170d1480556e5a93e5b9449a575d923619b4292870320895d6e5c294772be65c1e5de8bb92c125c1aa61c101298549be037926eaeb30bdc1a2903eaeaf01bca555131922a489c8ef9130aeab4664ac754c79236149ca63575388ba46b2ba8ccc1193e32aaba7c27d24315d3604080f0a1d301c4874550f8fba543aa46d48d22895d2e1a4963eae9315e43868577229a3faab38c10b2ce15d1e0dd91d6ae8b2e8c7d2572bae5657caba1d523197a5d0664f8ca6ae5f3f4498e972f1e155cfe78d90d49f530bdc7b3528ba5163ea28a9c1b1046e454ab9ec3451f6e40fab9dcea728e15ce628e921ea0d3148c8345737836e3f548b45735a72237c2b99c7bb24394a3e86592909f433e84864928eae63134471053cba2823df49e5572f8e761ccc91a568b98da5a2ab96c70329fd5caeb918ba2ae532b340868acaae4f22f449557259e324feab91d17717095c76b8e9144a5cb44cc9725721848203c2b8fcf8f1a495c76b7f928eae3730e448f8921189a45e4b674e859d0a48a2b8ccc552e155c5ea7990c917455c56a1191c6ae273c647844f4f923608bc7a7527f9982324caa18ca71e66549493f5711977a5822afbcd2d2bee34bab87cb552d0d5c36ae181c4ae1731acb4552758a2e49d2b14cf9f258a5a245be947722da545c5bc96292e134a64865540b835206ac78256299f2258a4a058ab6ae0f522c7d4965cae0b173c42685c10d4e4812b81d0cb16f15c06285921eaca32ef4b2856ffa1963e9a83fcc6118c652243b98936a30b461483f56fd98863152b7dcca72df331acb458c92adef31841748c62a85f50bcb455691916e5a42a9ace812a6941de98e9076adeb4eac78d9134a9e72de4a7956639e3644caa79cb8329e62e34b3156f3994e5492b78d60b18815bbe5dc8fa8a583432c5bc8b8ca7cb4f94b45528da51a4512a9ad3d92a694e1e96394df270e4b02b76c735116e3aa2b75cd2d2cce34bab74c6430b7e4732981c047013e4c0ab73d1d92777043c9dd56e5846603d2b71c51d1fd55b8601b92e0abd7088c1aa95eaa33b028410d919cadbf231c4608936ad875b0c7ea56ddab365b62b6dcf07281f148ca0756d98e0e458c4e391a2a5cb4b8c7ae92e52daf45e461b56d5a6ca26b484d4f25869a3c92b69c46b2da3115492b56cfa50e4b92b66c4bf23895b2e73e9246ad93133c9ed56c78f7651c2b62c91f069247e2b61c049212e032c8fb5557925622f4aab56c19f8e425ab5fd0252126485ab5ec9bd24b5558648e96230cbe558480856bba16a47dab5cc91d0cde5412b36c1232cd95ade84086511e155ad603f8f08ad67049490756b1846e02ec80856af898216549314f5583da079c48f957f1ea95ab679691c8ad57175cacf56a9a822498a88acf6512323c2c2679114ad4f1cec85e56a5922e190c2de9242ad4743e4931545b8f76516aacbc66d2b2d5a864938917109a16fcb0a8eb91ea54dd68019374ad3f02ec800569d922e191c26091029fbf0c3418a92529d0b3a147ef4fabad32424c7d553e5989a248448f8c3922f24f92acbc5252b2d5a6e7e8850b21b93a4e7498f06ad33500c81256838a1e5a0ab4bd529258d5a5628285232601512e48e819728954f2e81791852795528e3be94a2a85f31344908c4318aa50bab49c1e7221d502e282940aad231cd486d564d8e665932b47d5831fa54a5e39690daa27719343278f0a9f074ea423991b2a72f16349ed53ab9732595c5cd529ba006443a73fce7f1d16496a9b1c92b05ee4d8aaf8cf171e154eb609d91eaabf7175485256819f724ef4785540188d650026eecddd2d01597e7408f0aa7973c8c83f93caa53f4a7c83f54959256114c2359256ac5358a4a4a565dacba597cafd527facbe3e3c93f93ad2be14b36b2f965d2599445eb2e9629222e4a6a952d65d2c52445c95293ab272e3e0c89d929719953d6eb2e965f1eb55a36b2f927ea87b445cb14943ca583597c96052e5acba4b928b7d1172c524a948b7528bac52445c94552b9acba4ae2848d65d21214a4eb2e9629222e4a9494952e3ac52445c9714fa1ac52445c7d05289ac52445c9444f35ac523cd2946d629222e4a32a46d629222e52327c6d629222e3e327cad6291f293e46b148f90a197445c8655285a22e58a49424f93a22e3e4aa13d117284e2db45c04f23acbe3c8a83fd65f20fd5a2eb2e8c80ad13445c5b55687a22e2da2b42d65d19053d568ea8f551c824352b41c7d926c15a0601e91f6a4a724ac9298981235959fe9148f3d206559f61b09032acf70b2c84b5679a07e59de4b2922caceb0d8405d9032ace7) (ReplayFast.packedGroup 6 0x249cbf890e326ba012c93d8e38aacb246c0ce97f125020df421b90e3124e012cc03927b1c71601e72a8fd10096246c7f590030a3a3804785972f03d207ac78d92f51e12507c19790849cab16fc426881c9c7338e4b178f731ee23e141445811b02224941c58e2b2cd56046c0989150a8a1bb4bf684213022249c72a9811124e5fb42109813122a151437687051f12601c8d68f9b08b25594b3c4e559236067492998071f361164b3c9565aff25abc48a934328064c9498e88170b7e3c2c8e78f1b055e559489e8359082639527c4d8151e624262c08d7ed20f21084bfc9813122a151437696af26864cc4239956f12361c142939815300e46b47cd845930223e24831927b245a0abc8e750638a4e10846f8804d292e418c15191ce9f135fe448a9343123e57f43ec84c70a16471c7858f1b282e559493d913d245a0d642098e55239d6056b1181a52349604e492981306ee605418183012fe16056492836122d1604e4929813124e0df4c0a830306025fc2beec92506023f549a2804b23ee4a0ca83c925204a465c1a691c70822541c85c5815924a0d848b458118b7e604440b5813b02624942109815262e5f747c4830306025fc27c4c8e50a4e45a493d8df1009a3e2415191ceb02b2494c0a981325aa249418183012fe160561b09168a6bb23942938df1292e566296ac91f124a38ac1c593452eb2559c13d92d52cd63fb61c58867124a4c9c220843321fa58447ea8fed2b523dbcb1f4fed9e1a239429388cb1ede409493d8feb1fda1e5c783959b2a2e4d72c09c92512360674ba598131c560df41c58927268a5d64ab3827b25aa605421996111faa605c4658f6f2c7d605e48f88672b523dbcb1f5815b02638ac492838b2cd53dbe02591f701a203547b75813924a604c18183012fe137de0398df6b02724941b09168b01b34f4b2e980d2ddd5f764928e2b07165f72c08cebd1d924922c07d1cf24ce0a8c0bd9084b01b59045938f4aae0f3d2c5bd94772c825c1a7b7ce191ede0702c05cfd1301313148e34f5b8f7241fc7ad4f89a92e3e22c03c317061e46b2c02cf850615600e48d8473028644e2c00c5bf102d51fe48d847328fd5ffe374961f244138e67198e3921c153c65bb94f12ddd57ae20695ea9e974a54b878f4b2d0d5ff62dc8818afdb5fb449256b382c206a409f96b2aff738cc71c82d89beb03fc6fa57f990d6473abfbc92702720f7c79457e583d25f929d1c5c927455fd67198e392b795fce7989098afe31084a3397e721315fbe48d814323ae3ffc02290d4ae9b05a40b08f0523325d32bf6d7ed1c56110c1c5966aafdb108484c81612c220d8481991991c4e5662b35c3612cd55fae7348e6d0b7e545440b57e9a89253bc7e857e782c23c12bf2c127209d4c5e02593169e3f58bca628e271c8e3c7cab357e392365664a6294971c661dbca2d8f0b1e323f1ca9580f520063d1475d57e186ee473abefc18d03223c2278fc411227a104a747c65921023a2c747914d1e3d5f769a28fd6afb7102420283af2b86413abecc6650dd25f52bebd1b113be46baab1c0ff2ac55f5691089b723695f4e5d19608acef1accae99656a24b1aa489257d1924a5f4415a9676afa30ad481f51eb83ea47aabe7c9150986165491257cd821a3c22be2cf9d2f895f2e9db9594a2bf457c494562593aa5892be4cc6f2d095f1eb2591772ef15f1694a970eaa97552c8e157c3924a4d8c0d491992b1d5f069fd8f172b71462e1a0918aaf7b5ef47e95719924231348bc9718af0b3edcbc257bf8cde46eabdec72f28915eee94091ba9f5b44d478a93aaa427465c9094f2588ca3c92791cf231f595e4648d87030cba5e42af4c8cb201645f434795e89c6f067471b57b991965b1ab91cfa52e464a2abdbd4751e8639bc8e1524ba32e426ab63c50d2d8d5cee48d851f0f765cec92552139d52484c85957b58f761404a3857b3997a3dfabd8c85d108e2082bd7c0a32a595cc648c87072e615eb6ab98c58a4df06741c590e31faa49bab92d7252b715e4648d85cb0d4e5e42b09d61324915eae7628f0aaf532464381860909a23d0a9cfd337273d42264d89088af4f4c749919230ae67142cb9957a58a161eec3d357a3a1be471abd0cc4d1242310cbbd8c55186e45e4b85579f83663f72bcec1b51fb948fe396923eaf3719749bd86909f3743ec45b91ac9e7f3cfc7cd5799923a197438191a4af2f1cecaf157958a0a436abc9d29921965d6abc8d08913624daabc7c50d0a3e487a82fd3631336417abc6cf9125315e2e6379688af13327c973578785ee5e161a19678a0bf0bdc82f502f9a22348469b9141205e3cfcbc28f9aa4ff31646379685257649fab68c4692da149fe62a96892e1632ac93f567b858e59eabc2d1851efa34c469990511a164bb2bc1cc372ef55e06974958aaeff3774782571796de2ddc9489716aefb32b46604f1fa24e3c7abbdd1432d16313494354eb86ea1174a75577996de4a24b25966929195dde22f94eaaeeb26b490e5773923646640a091dcaee3372486bc07f21ad5dbe8a68f2f21b95db67348e631fa5565e2a39596aed734b4a5f8d2ea2772d2c89d8b4caed317049025767899e496a95cc301280956be05695ae9f2f24740d2957cab8f398433995c6a9d336e46db94e8a55b4ab47cb5607ac0e3e5a957d2ad255d3e8eb0392ae9e47))))) (q (q (q (ReplayFast.packedGroup 6 0x59f4c169448a5af5fc487a92d7122a1bb43be93430a8a5abc9098fd11e8a1c14a24830f1e923ed4ae18de7221d3f361208fcc9ca33d1411a9212a5af013412083612e9950de8bf910f2ada3d14a1b5837924a53341a4963eaab338acaac5693845e5a4a725c40d080e43bcc0595c31c963d3440b57fb8fae5feac02c9271e523d3c9be4f1f924e050ca5c8f831e523d3cc05c3ed07ce24d2840c7b51fa213148404e339c6647caa83c91f098e1f643be88b710ce5e948e393cf284544f61b08924aabf24ac332955eaf87548cb7d8cbca9430f6c1ec83df26fa570c98981bf00e64f9e9f38f08ab435684a55541386c2013448f8421238e5664a629413292e0bcc85e87bd1fa24ed4b8954e392561df4a7153cf8b7e205c7638620b02338f47198eb2a99b247ca668915098e1f64c1a981712564d0c210892530224a0471593cf009a09041b0974d2942471ca6287790ede427c7c25811924a247ca6689150fb21bb4263981712561df49a184212c6a471c83783613022531418797c29f0b1f643be9019116e16fcbd28f0aa79f4a0448f8915098e1f64376892b0efa464c2a297cf0b2e16647738373124e236484f816524261c342bc857727b63fac83787b910da218449b4ee7923e131c3ec88b710ce52e4a7791c71dce43e2bfdc8ed116a4702a66d835302e24ac3be8421124a53344929835302e24ac3be93430842013412093832c7e0d8405197fb1c520c3c9e78f85227a0c2c1c88413060e36ec0408de51bde03f47e380cd1e325654a83928130160dcc1ca8399124e070446c86652711541e48f87db12561df49a19635239e541c1d783ab03821ba433288bd2eea5f54b0e84c511da23bc3dc87b52101541e492891f0efa541c45b8f1f22f95336026824127060d84bfd94cd1c520c3c9e780813009602e48f87db12561df4a7988b710ce45f4b76942330153c7e2628fd0afc724d4ae18221038954ae68e8927186e4d4c5d78b271e965904b778c4118b64ac469e891f301a49fc6968d2f1bb20fc4be0513f869a48ba7d5c47704864992a36ce1b037d5b3637485c32d9a5b6a747cd2d1a5e510442b87fb098a3a3c8e64eb3924e050c8f65835b02e24ac48d88dd0cde1df4c1a8eb328da24941b098171256246c46e866f0efa4e249409343123e3eac48f8421124a0d8402697fb213205848e795e528ce4d0c0519383232e524c71493cf2fe209dc6f4913f2a565f8c7e391c71e321314bba4fab922a4d6479e8faab06b246c7599834b00b601418357e3814610841b0804d2ff656647b994132fc560d6c0b892b11ba19bc3be946d084224941b0804d2ff6605c49588dd0efa60d478f8e2b06f60e541cc91992cd660dc8499025213e4f3c0b297e704f637946f792d70382388c72891449e3f605c495877d11ba60d448f892506c24d0c21096351e3e60dc48a86ed098e1f647b7906f238e5314a4b980ea8db24941b0892b084251b445b892723764a04884906321320abc714816123324092c1bc421124a0d8402697fb12561df49c180a32c7e38a418793cf1f0a0c2c183806f1bd237bca958fc71c33033470c4f1f8756473ac1ac91f124a0d840269817125619bc9a1946d116e219c49391bb0fe21fccc1a84212502473c48f8867124a0d8402693832c7e0c3c1a68f1eb06b245437684c70fb2521cbf58ea52e29484e376854520853ace48d9817125619bc46e94c70e0a4e84492877d26861084a3688b7124e57e48d891bb11da4a043f88eb32ff24dcc84c959b02c2410c98886ed122a0d848b48e29268a5fc48128f0f069e0d248be8f07123e484c7e8914d1ce660ce3ba91c6a42724949a191691c520c3c9a29212b0633c247d7804505b160bebfc88cb0b86569ac16d8191fa160ae33294a2b05309047ff5827a43a1a3485958259e62427ac07d45b21bd604e7989762ac6b57948e75775a1363f44bba53218cba1c1499056db9f7e5b6aab3c65d0e0a4692bf3c1692fcd3876af291e29c2b385470e91f4a423484448f4f718dd252aab59c1fd03f23c22bf6c6512299605ec0b837708425fb44c591ceaf875ccc86f57edb02e0ddc02697ed084224941b097fb1ede389cbe193cf04ee44fc7b996b325aa0c0cbf84f6f86c2013421091bcb02f605c714830f084201347b797fb1ee23e141858277227e559cb1a830f21fa38a4c09804d08420df4c07837d1c520c0cbf8580f861237b46f4980f01e158d67b996349edf0d8449256d186fa5b42ab3d8171c521084bfa830f2ace09dc89f804d1ede46f47b9837d124a0c0cbf84f6f86c22492724ce4907d65b92af4d611060643f41be838b088210cc87189272bd23dbac11cb271e9560860829208b03f34f48a0581d831e40e2c0dd3272b2e3c1ac0cc4c124c63a2ca35551ba66a433c285951ab02f6044715838b25ab59ac4925081a102440a831c04d08422494b3c8361055e0a8481982d9080602e405a8e272fcd6046210892506c256648198e27016a5fc2926d249249a272448d4dfd9bfa34b29c1d3831249604e21097ed30262454c088e39124a38a41bb83032fe138e622e83770a8a1bb47c4d253235a246c3828f88aad705a40b0956ab02360444925565ab065fac7e95811b0220c3c87e8e29302624542a286ed2d5e4d0c21083032c224c34ab2842130220c0c1878e291c726044b0890b69c73) (ReplayFast.packedGroup 6 0xe2c9a29759191245d464f837706fa249c8618d0b1a364a046b48cc90842247c61b88670e6a34f49c190fd2c22110421b84331faa478402591f725062c9c7cf92c5284e4d7448d8b85219250349548baf1f465c1cb2e91191032408c8e58eef1b9e195c32d98071dee41f2ad4c8cb2b51590698b8fd6a0fb1f8c83e565d9f3e4b14a1392a91f46332479685c316de2dec5c88ba72e22522cb2e96ef2c823d2c7ce8aa329b658fab83cb8512363e7c96286ed0dd22a8c5b78f9d2e0d4d76b088377123e1cd4433838907164d141be892708424d747f6927b1f02104cbee579daf3a58e4af5979d307a108469e935321322ebcb0884212ff2342c5938f9f258a509c5508f9d1e962df495589150dda1514b579175193e5fcc6b48cc9302e41e47c48fd921f6117cac18c8928aa131c25d8c391f464e44785944127c25fac2df95870e5a472459d8eb92532432c8329307124e346cc0d975aa0cb246ca8b94c6a7233eec9ea927b2459515648a85450dda41bcb5155ebabd60c0418197f0aca3527490cc27f1e1157aebce981720f23f641a4903f015245a41af835d2bd64c5c21091cf21325fc42038161243209f4b2890030a4e246c0ce96d32b8643bc989910f1fe608840ba91d90226515478454158a8a2a8abcec421123e58d4c1e97f30e6a5e7421093832c224262bcec9150dda15143ec84c72326471c84c961120de3e2487c90fb08be3b7ab33ce872ccd4c1e983979d2fcd60f6c1e90fd302e108471c845d122a494c8d69169123606ac93d94150a4e37c49c897f0ac9b4c7440f964d20c960f63bf89d522ea327c21097f91a1643f4c1e92a3258a509cbf98d69199241e47ec982f164e3d2c5be92ab2e6a246c5c2947724a611cc87d845f124e346c64490c32ffa43f4b9a891b24a6116483c8471033a5b4cc178fd9302e10841a4931722d240fc1ae80a9239e4264bf8840721de058490c95c326260884b28827d20065b9cb4957fd922a1bb42a298192ffa4c8c4ed8d3d26a6473c25d8baf20de526c8e297112d46590440492ad0e7648d4b7795732cba30e415a87d90eb248b4996927b214237c2bfed64d2ffa16fc426881eaffb24542a296a31e1612ec8768fbf0f1e5ff2b73cff302ea5b9ab9ad0fd305e41e47ec877b08425fccc0b87050a4e4d4ca33909902c2594448a86ed0a8a4694a8b84bb24c64b542be9734aca345a47eb927b2e6a4d12c17d0fd20f245d464f8d0b307a4a8c96294271ad23324210891f186e60bc210909902c2247c87e90791fb2605c293967927064b543ed9391232615f46f8582f8e6a246c5c293532192494c23992a9175e117c4938d1b1f462c9c64490c3305e3d2cc068b7d28ee5942c1ecf9d27062a82b51c9150dda5a8ac1dc8670b864062ad4c8672b5160e659d902b1545418e784806d03855c06b1191ae9dcf245448f8ee7098e498abebc92b0cca22f4beb5145a1aa37dc78457cdace25f32bd1c91f20de5e8ac07c3af0756413a888c8d9222158c60cc96309e931bb47a44de78dda379ac1ac8670b721fcc80c5817b02e24ac3be98351e6217ec0269559301e4a048a29700b01f60d421097f2a28b24ac36888b72375556646e8fef0482246ab80c92b116e1df4a7189272aba60a448d555d925619bcaae54d9a09e070c79795fca5af2144a085837924e050ca6854cd83aa073c8275835b06a0e6ca665835b02e60d4c1b891525ae5364a66565384820134210836123325d3407a8df32ca6062a6efc1650805565648a85450dda1f64afe91930f2e15e42bb87ae9c7b58d48814e2ba92e37c2c08d7e71e0a012c7ff54d98dda24ac3be83a7116e538c493814329a255bc7c191b10fe2200c40694d92091533696b9837299a60d4c0b892b0efa108445b94e3124e050cc089835302e4b5ca718927028624ac45b9837122a1bb4a66877d268610842a289252d5e39447d58e292502517c8d991af1f06588c7a790d923ae44e40f581ed1f5e38ac6f58de91c7a43540228e3320560594aca818b261a08740c98ddf2fd224d4abf83112e0138ae71584212ab25f9c025818b1fde192c81596172af247dac08c24130224a04715945f236646bc7c196231c7a4364a40913923b643540408faf2ab25f9c6ee80eb298960464928421302e538cc088241009a249c0a1892b116e2454376877d26860d8481c88dd24d64ea47138f292e9a3fbc0c5864b1bce588c4489481227252e40f581ef21aa400c42d94bf1e2a3f44bd2850b28d6158490f4de7925622dc8d793530fe61fc47a4d487244140e61b08241009a24ac45b89150dda46cc8d893530fe61fc4a439049234612eca3592630c5659c481c8195305b063c784570186ba4822719c14323ae07b47a78fab21aa011481c903f032655fa71ece3d1c6538a649589151ca2151437696af29c6249c0a188b71c52588c3378fcd27522244a408f29227252e40f79003283a1eec2c997009f9b24ac3be89150dda38a433c8545116e46cc9a992fd242612ec2bd92629c534d4cbea52d7b06e5334c1a92d707364c7a96bd817125627343be88b72a92249c0a192d7250246ec46e93a91c52066c7e64e299c56249421095592fce478415895fea5af605c4958925139a55244938fab0286245445b84210dda1df49a1926728ce4d4c8e797f9081a101cbf592d7122a1bb49a18e2904c6)) (q (ReplayFast.packedGroup 6 0x247c7db9353101a49dc8c087f30fe21ee484086c330654206840979d12563cdcb1f88ed11de2734a02842127225e4c4418349123e519c84c81611f6e1e348c08f2f239e5fcc1b080a330160ecc1d686e9295637bcbf88e2d2b314206821908123923b2cbf65833a8324712c05c349123e49dc39a87b90f6a602c37395d73066214cc00580b8f721cd4c055793ac7e0d24051960f156e3e44a338421213205847db8c89193e4d4c5d791cf12561e34bc9834d01460d84026892712561e3421084052d9a3eac12096e52e9a0f6c7168eb2ad9b24ac48d88dd116e46ea79bcf37069258fac05d7eb21013cdebce892b084250149c889cd11de23b46b3891f1e6e602c44688832d9a379448f9467084242640b08fb7164e4d4c69e891b26422dbc39a93a0ad9b028cbce892b28ce5014210909902c2602c3f8891f27225fccc1a96cd1ace23b447789cd1a7a4d4c5938fb71e6e2234441873516de4e848648c37175e3e7c962942716f64aac7d18d0b262234748ba8c89193e1e34664952b1f3e4b145bd892b1a161084bf993111a3a509c64f8baf1ace1c14293921315463e747a58b771ede247c39a8c3722ea332493d98332c3a31346ec8f5a9edf1ea4a4b8f6eaa572e145c88ba72e22522ca9586bd2fd64ae4c199471289249ecaf08aa31d1e3e74c06552b986e2ebc8648421164e3e7c9628b6f16f62e145c88ba72e22522ca1392ab1f46342cbf9921315463e74626952aa9430f741cf83a12941379649381431f5610848e78409080a519c84c81612fe60eb41d187f30fe23acca6896cd1c5a11b4bf8934521ea3794b0797e2ae77191c8e653a1986e2ebc7cf92c5284e2dec9558fa308425fcc988891f22ea322464f878d1992246c5c194c70e0a2e4479c921327425cec1b08aa32b723e747a58b7727922e34b88948b256660cc9a28e2d23da3134b1791bf1c8249fc02293ab2de160ce48f91972c3a45347e884c53065602ebce892b26a61084bf98f37123e249ca0291cf0f1a2734c0593351256273435e915ca66b410c382891b028644fe493892b116e0e8c8dd956f29a1602e4939467084242640b097f312561e3445b8735237652e4935956f11ba38b413f891b2fe24d147d5814321ea37a46f2960f23de44e4b498e011ca2602c86a8223227d3cdebce892b280a10849c889cd0a9a1b2c2a2854f15464bf47ce9467084242640b08fb71912327c9a98baf12561e34bc9842112561e348e7915d924e24ac45b83a32376596cab7915d1e6d5e4e61b8b271f3e4b14a138f4b16fa4aac7d1891f22ea33246b3892b1a16406445b85c32376237448d8b8528ee3134b88948b2a555016bce892b139a5524a0289270702605caa2966a9fbf513439685bf0c1a52e4b5192d724c555e648d8143070255e46f5902b30213b9e48f87351dcd5016bce892b139a5524210909902c2605c49394052cd5559645e909ab00711b48f7551ba5c2438a9b3d367123d41a648d82412e994ae63dc9080af3b5e7495c83890716110cb3552b9af3a221444c889711de23b41b0804d302e1084bf991cf21320584b0892d5270659e481992b9122a3cf43769403124e2454210939120d2546cc01957b278a16fcb475803922a247c26387351d4a3fd2bced79d06c20134210980325020df41bb83890716249c8cc92d5212658dc81296111faa4c34aff92832aca2454b4c8fdf056647827efc91f0e6a471cb998e551fbd600ec01830106065fc2ab2d283084259041b0804d2e960d3c065891f212e1cd448d91c71caa606c7efd0df21093bd63ea9052a6bf247c3ec935f123d606e472945ab0071084bce8ab71f220d8466493832cf240cc79e80b501762ebcc0189271a36590469e91cf2fe23c4cc0d8421239e2454376940327225fcc1b0804d1dea0a94a62581ba5464b14a138b271e962df495589150dda500c21093912fe645d464f8d69218641a4c0d891b28ee494c7ef971121f60eb46449565255a5a3c685873527c2561c61c8b3b2f25606e37688e53036516c25d906f2e5e3c2c97a94c4a72357948e75641a92e566277ac915123e57f426387910a163fd6bd19084a0d3606448a580386c240cc05a981725725fc2bced79d110a22644478897139a23bc476842130062454376854520d25abc7fa837d06ee110c4938ef52c824e4442f89bb261a4cd49ae881b02ca3cc4396921326225d2493184bb1e0e1724ad54ff5b00624542a286ed2f3a221444c888f112e2734c0b84212fe64d4c8e79099234a5794b088f450e0a246c7fa89150dda1514b579641263e5c1c48f4ff5924e3fd495c8473028649ecbf88deb20655c1eafe84c70a1641bc9ae5641922a1bb42a296af2c9a4e4477a5803af3a600c2219382b007108484c961127053fd648d89271fea4ae4a4b97f10f5206d48019802af3b5e74940837706fa249cb208ef5122a1bb42a296af07161084b8390fd2c22110421b8fd5261a3c349ee965d0b2659344e88eef300e3bdc867565da4c64a0caff5707af3a0e2c1c4966aa19f012c2108593219e593488c89d10b7e601cb97927b05c642e29eec8e530361cb439e8e5527b94d767e896a71e153bd648a86ed0a8a5abc48f88670e6a1f6426395fd1caa43b48c991c72d46407cb2685970b323b5c3b688bf1dde1e4c49b8ef521795906bce838b07124d14b20979d0712) (q (ReplayFast.packedGroup 6 0x538c4938e012aba246ca0692790cf21994a308fab028655e498b842123663e0ca408f4f29a23944a56932f2bca10343968e4b06ba5c02887c92b116e557448d854529c6249c0a186ed2a1e60249358603097639449099311221e1c34a3590030b1e4f52ae2c92b116e557448d94e3124e050c2a286ed2a1e6024935860309763944909931128d6443c386900327ab4f543d78ffb0f721ed4b5b914ca8c34d5479b8545282624ac45b947f2aba246ca06902b29c6249c7d58e01028655e41a486ed302e108478a8dc11b860114170803928c25bdc161873510ce19e420695c5210a49ec1ae8f1f0fe2224499794632fd63f42a3fd4130efa24aa981c421125622dc3be930329c6249ca3f8241009a028c1b08fab1bea530c07880811c920d84120804d04fe0a04784974d2ffd3926724840d239d5ffea4e8f049c03557448d8421032e51fc6dc804b1c014d56abc8925122a0d24b1f4ff388da475aa3fc92b2c4643d48d8828124d557a684892baadef4c6cb7b9338aa3719bca51550f90ca543a853d4032d1d504eabc941307120e2c853541399922494abc9413122a546caf4891b033a2e148ba8c9f15423e743768d0b1e6e1084bf997f9303201341b082412b324214a4b82e105c60b6cb7590d528fe249c68d8ff3124a0d840269085084243f491682a5239d3fce7f98e6920d241bca2387eb098e12ec9aa8c392ffe2ebcc064ff39236067486a947f124e3f44b978f171e1243647f98fd9299557a6abc95e907120e2c853c925009a59ac1b09199210a58447ea9025054e4b82af4d57928262454a8d86ed1e6e1084bf995e913924d4c91055e988421bb479b97f326a6468aa8dc4211e7a249402683612cfa4214812961106060a94153951b0805504eba59578ab6316e43f68818a27b36ec6df913ca79f0d247ea97aeaa0f3c5c7d791d2acff09fc16d82d8a27b0e2cbf85579923e55e448a86ed0e6a3cdc026913d123e219c39a89150fb2131c8e386ed2cfe24941b09507298a4f3c940837d21be39544935507923e24543ec88670e6a131c8e3967f0dda10841b094c52fe64f3cbd1513d9256538c45b877d227a249caae950712363cc42fd9828a79f245475296592e6559fe48a87d90dda131c75788670e6a1e043bd8925265e0d84a62967f0ede1de42858793279d602e8c091fc9c93013484b8105124e3acc16c8e4922953806aae891b1256588c87a91b1267205a47a287071fdd49e649591b126723d14a405701924a249c48d81431256108440c91b3235e3e0cb808f2d24d6588c928834124f20a0486a93451e0a38046f4922ab013557448d89271256534c9358f83236219e497e53cfa79e3c2ab80c91b12565c0478f4fb3a1aa0bacae14ec99d9242249b4580da1924a8c9628b6f16f62e445d39711291635a4a1392ab1f461084a339099301a05847d98c88aaf3249448f88670e6a3cdc21095791256538c45b877d124e557448d97fb009a0d849c180a32c7e09048cb909330125fcc84c980b11aa46ccad887f12092566425f8e2d04fe504cba657fb8dde5feaabcc925123e219c210957906fa0e241c5934506c24e0cb1f95e9025a4b44acc94c51c6a3dcaabcc92508424e0cb0890989dcf4d1481f4f379e6e24926f7d3e12bea3c2abf6c6e90b864722834c5bf109a44627a5ce7323895d5e376975712293d1ea4b90e0adef3d147ab57a1ae165e84b7b8f472756592aa02c24123295e766ec969b288148fe3f5923e9e6f3cdcbce892b139a552279bcf37122a1bb4bce892b280a1e344e688ef11da10844938f4b30265d8c1b992f702ca4e4448f84c720de471495c8ed7009a0d84834880d125622dc8dd4f4b924e3cdcbce892b280a1e344e688ef11da22dc7a59281237655bc1c08e31116e2454376878d0842233c46e891b2fda246c0a183811c624a0448a86ed0f1a1084b4a8def261a47847738fb705f23c340258fdf1ca255e4c08818b2c2e47da773c421261a245437685452d5e4a04773891b116e605cac190a710ce1cd4bf450a7afd21cb49978e5128aa55e494184bb1e0e429c2dc93c51ea6545431390ed1f763ffc7659698afdb01341b0919904825a64849974d1ffe560c98685fb2fd93d2ebce892b116e342c68e89271e6e2a847ce92a3258a509c48a86ed280a1e3466489cd1ace1084bf9939126a6519c84c8baf02c22c9c7db8f4b1912327c5be91752b064aac840946708425fcc48a892b116e1e34909969528aa3d1438284bb12364bf40a191bb24d655bc71697f121ea5e4a840c04d06c241a48dd87f30fe2521c82198191e8a420426384bb18724bf47d195972246246c5c294770a32050cb8894411e16522cc06958730653b5e48a891f0fb2131c909919328aa15e42bb8ed720395fb6bb6969d2b0e3c2ab0bc64b2c2d3f7e48a8545116e1bb43008fdf265d3b2e16491d29bdf246c0b48f312fce43d47289792b0674f5c8f35081a0de47147e88809289141a693588dd1c5a41a2bc9cde922713cdebce892b280a1e344e68f37009a0d84051963f21266024aa48926b0130d2448f834f25020dcc45b88670e6a49dcb7694b929de3ba47859423301160e67cf8f4b2e1e3e74c1c8b42ab4355b4ad04f37af3a24ac4e695492f3a24ac47688ef280a1e3421097f327224264a3381611e6e0d84051963f139a5e4c441980b0692) (ReplayFast.packedGroup 6 0x4c4c9d4926b24a20a049a29811033644e4bf78de91e624c6c8689812a62755ac4958f370efa22dc8d856f7aaf23c948888f372ad624ac917940d28a6249c1b981431f56108493d835d2dee588cc02956f08da4c4c7599497058a09fc6f890032d2624d49f991e9032643547de817723c55bde1ae95791e4a48bca06956b1256249c1b9877d1f56444479b842126725bdc7a28045059a3acc93583d926fa439c8db95c30442043ca5091d902f23b32b7bd817124e55e41b9922f2c625bdc197954526895bdea06814322223cdc21093391e8a1c1cb7b8fff245e50348888f372ad624aca298f3121a255e449383730efa050cc0b84213026473c97b95e5123e379489f531387b20f741ef937d2b864c4c11093cd27cd3c9620482231e4948beabc892706e64444ab5892b1e6e246c9a99452a22355acabc8f3722220dcca718926a2233cdcab591111e7a48bca71915d86c2013412080f1010237cc84b95792c6210844938fab02864574140974d3022062c2fd864b3006461a8aec9271d660b646f090e6b007579420584050812247cc0189150dda131c8815803924e530ca4f90e7300548be938956b1256246c79b88b72ab93ac648f87d9098e3ac4394922e9d63151c376932f290e3ac48e2522f9daa470a938d56b0efa24aa8f7c9272aea0e8c7c191eea2234444bb19578a22315142a78f3d2ad63cdc888927129c655ac49590491e265f9c6f489150cde246c03796232af2249c7d581432d2648bc111891b124e050c210960f239e4574c0252718a8a55ac49591110cde605c48a854f20923c4cbf396231e7a55e479b92712006538c48a891b0842249cc098fab0442088ca09891b124e050c93d835d300a4df4ab78e2b23d9457623693f2a45f246c49381431f562454210917f245e07b41a093f3239d48be493917f245e07ac86a90e704fe47b2888d5791e6e55ac2a7854d222224ac3be89b70842473c97e915cb027249c0a18fab02d2245421095452fce43d4037927122fe072c0e69157245e0d041a69804a22324ac7f39110a82745a448a556b924a55aca0998130cba246c120804d1fd22454abc837708420d84b0f967d2c225d8ab0fd359123e102c20196112e9a3c4cb0f84bb26ae58e6a019678b0272494abc97632af20ddcab58361302611740268fe9122a1bb4a0996231e6e605c210816902ca0584b0891592cfa46b4a8691a328ba246cba68f132e9e412425d92632c7258d488191c50c56607479697cd29b207340795639ac72247aab5c9252af25d8c7f4957906ee604c22e89150dda1514a0996231e6e10840b4816502c255aca8691591c72246c7ec84731142249c7a796af122a58d4b834f4fac72247a700c0f51c023f1ab29c125209d3fa6abc9763124a58449c14e019c0253129ebcf6327ae3fa28c6c35f08e2463286cd0b91c0338d48de5413aaf2108484f8f372825476ea4b91bca8272494b089413270624529aac09f23ed504eb08967d263559ae4928fd52cd5607609b981caccf599c88c5579aaf2504c9aa91db1c0224928edc92526070d84026892b116e3cdc21094e30efa5574493891b02860904981928107020dfc8d78f832c46476c86c96531f5e09fc16c5303925622dc3be8f372aba246c12094e3124e050c1b0804d0dda605c9818f4f0fe21fcc9a99487301209fc140974d1ffe17ec8cd88912071602649588b70efa3cdcaae891b29c6249c0a18361009a1084935980905b2180c16d90389e9f557448d8241124e3eac0a1804d0dda24ac21091af23663e0cb11948124d649448ed8f4f227243640f682810102594c7d78e332fce4c248ca818b1e5a17ec3259242a8ff1cccb224e01a82624ac45b8f371c024a04a3f8f99123646bc33c91b326aa1514376950f119e235498b8f211ca2180c7ef885f0c1e5aa2790d317282624ac45b8f371c024a04a3f8f99235e588c8d9891b2752538c49381431e9e3eac46a88cf26aa1514376950f2af2605c210948121b207ac0f68faf1c66498c79086ed0a8a5abc93185932822507442f94b922321ccc2df96a29e4350448f98f2110be09fcabf8ddb2d5e22dc48a84c70e6a498ca5c92d71f09376e86a91d523a601141fb8ddb031538ce94184c722ce474c19f90eea62f504c49588b71e6e3804940947f1f32246c120941312564d5445b8f371c024a04a3f8f991236503481594e3124e0dfc1c09579262e3c149a28349235e588c8d993a902863d3c7d598170842520486c913903d607b46f48faf1c6609fc8f983ef29721cd48ad90ef06ba0ceaa3fd4130efa24aa700ce01124941769a9905c9c031084bf9941312563cdc9aa8e0128fe3f34a4b927911aa233c45b85452aba246c376950f1bce38a433b86790e5a1ccc78384bb24c65a8ca08885f20dd49e649588b72aba246c8d991b1217a1fc433c90490f6e4cbc25d9455100238a27e6d4131e6e538ca3f8e01125622dc210980924d6180c7e650e1900220248e2547fa8261df44955461ac46065c8634e019c025184a09892b116e51fc79b955d1236538c4939579084207ac0f490d51f5e09fc8704e01a82624ac45b947f1e6e557448d940d26aa1514a7189271c021bb4a87842124f219e48879497295a1fc444892fd265e42f425d946b24264c443dd87b70f721ed438696b7126d52b6a09892b1e6e22dca3f93550a8a)))) (q (q (ReplayFast.packedGroup 6 0x9fcade509d85ca570aa68c3cb23b954269fd81f12a1149ae37e870922994ea62e9939eaf9b2464210804d2809550678294832a814f265bb947717264f22981c64b031e2462928cf3d2065489e79b8916ab231f6cac84df39e0a46640248df2afef439c9d6cf0921aa4eb2b95cf9d25462d0cb878b79250a5cac865572da66e5cb2bb0c9170bf64fda8abc4c710ce1882a69c3452f5d469e33191a6a633182c84c505d9d3e3a8ca38533f882e4782b91d2892e4552365c2948cae430204b90545da5020ddc8dd52f1abfe3c128b0cab728363cd2757c9150fb23abac16c519234d50a61a79428a7d32d2c5a68917232224649f4982c9f4b400c2c580f0acd319bc8db4ee79dce2492945c91d2a7a4ee4b00543f923a086c0cb943eae2f2a8c48a8ab728365de2865cf9d25462d0cb87929921965c5c5b79289251659a47d252719b82370c6e2914eaaaf51e48ce55798e6a3aa485987b71fa24fc4888c4c528d54e3e75d938eaad7247c433954a9e6f3cdcab5892b222255e4940877d2aad55e6ab5892b22223cdcabc877d2fad55e6ab5892b22221994abc8f37084249c48b092f124e2249cab5892b222255e479b842126b2517488892712ad624ac79b933f0dd2417299fd579124e55ac8888f37125649c43be955f2ade199499f91610dd2108448d93190286534c7ff8281008a012c87a9156a8bb0134a2e97610efa557cab797f7244e028c49252f1a5e2247a913c9271be603d40808fc721ce09fc8f85271aad644443749271122a15142878925244e49c448a8545124a0d8479e956b222255e479b842124a1489e9139303123d489e48a87d9098e489a928c04d124e24ac45e877d2aba557c48d956f0286090484b97f724a25f32938cf3d124e4444374956b125655e479b842124e2246c0a1877d2abe4ea493597f724a25344a4b8281213a1084ab5892b22223cdcabc9353304a5f6284ec04d04823f1c6fa9097213a439c93d900301023c5480e97e71fa23874aac85fb27ad49c6ab5892b222222f479b92712ab944464929111302e48bc0268f372ad624aca2e8f310bf60d84abc94d51e6e55ac495945d009a17ec7988fef0c02180ca3789c306c255e42108ed5009a3cc4ab585fb1e6e24aca2e8421225e0d840518e009dab2454afe84c70a0a498c9978ed52c8246ca76ac7290fb2131c026956b2af23cdc21092f11c3a470c76a8de328be59c448d54d5923e53541bc837b233237cc6f1522fb02e55ac91789152c6648bc48a86ed2ad624acc0b83611e6e4444a2e804d2af21084afe84c70fb2142c931950d11b259047fa91b3239d58ce981891ea36724ac3be928106f20dec8d991990f2e58ca7fad5e5081641bc8818e8b1e161cbc7fa550d8fb2131c37683611e6e0134abc8421124e0dcca8695e5081641bc88194231d1640c2a86cddf2a1a246c8ae963123320a04ad9522f9e6e55acc0b94e32af23cdcab5892b01461df4493837322ba246c45b955ca00b118c8025817aad63cdca7198169ca35f948a25817aaf210844938373302e3944c0b9579124e0dcc21091e32af2249c1b9922f2ad624ac88894532d2a3cdc21098171c3a58c48f74e51a5e2247ac0bd56b1256444491794532d2a19bcb1189150dda5abcabc892706e6050c7d59817084205947988e511dae41cc75993a924d6475ca684eb39e6e55e4ab59111124e0dcc91794532d2a3cc449589150dda5abc33c877d1d66525c85e8fd12aea46cc97e8803097641ba759ceb32af2249c1b9922f28a655ac49591112d2a05942108f371e6241cc48a86ed2d5e3b5c82196231f56605c93d95c5292e0b146f891d522ce15dca01928324493aceabc892706e648bca29956b12564444b4a866f02ca108479b8f3120e6247c48a86ed2d5e3b5c8218e512c463eacc0b8eb307b20f741ef8f5530623ef403e97e71e26412425d92630af257128ebc3d91eaa0ee48eb55c592561df449383731d660f647aa95c4a0e724ac337891520561bb47289623124e050c26390732752455c02291e7032a51aa839c9150dda24ac82187d9098e41cc2bb85790efa3fec43394549daf245437695e50816247c76b84c720de3f42b4ac9150dda55ac4959579124e0dcc3be96311e6e108498d969526324c4c0cb819b28c240ac7899810a6274cf47ff804526264c4448a86ed2bfa3cbc495877d2d2a52048bf91b723621e5caca90bd1da243c2988d2f1123d4c4e49381eb21aa439c13f8eb2a67b1c1c99e5453924e48bc0a18fab2af2444479b956b12565034a2983731e4a4c4cb119311275260141a09631084249ac14093452dee4092988d579124e0dcc210931123c655ac49593132af248bc79b892706e658c421095e50816247c8f7c6792c461df44938143075a0ecc1d191ef1d664bf440682811e1a180c25f91c52eae3c12988c4212af2249c1b991112ad624ac917940d1e624c440b493130cf2588cb7b8f251e6e514c3be8fab2c6255d48d9880310164bf43f8880d2fde525c140827f1e0a01bc901806f2c463c94a0681431f5637a4a1b90d5008a44e48065203a68a1df485e920320061ea43f2922b06920d3c48f97fb097e45348e38eed23995fbeb1189271d660f641ee83a50752413c7d991bea2730bbc7d95313a2223cdcab5892b245e5034a299579124e0dcc0a19631302e108499c8f450e0e) (ReplayFast.packedGroup 6 0x23949bd57ebaa225ca4b899132a8c72d0cb874f1f86c224829cfce591cba398433b939ea7ab2494b3a83012cd55c063c69674ac7b58f44924e4b845608e449a51498fd64522802c5fb122d394e72995c320095ade48e870721755a7eb4f891ca95b191c90a510f97222e9a714d7292de956de2e595b69bcf30e41568c36a07b249c81e8920abe357d4af8527996de43249464fcdaab6374c7ff515b884224a2b71cfd12dc63c2a7afc0bb12493b6e493873b1db6590c7af551daa3a246aad9c921050256ca7c2cf3903b2531a719ce33122d597e493915f084248ec48c873b266e597a96bc929083642629bdcf0b26f6147c3524ddb8ac2157c86e56a392361c142938ebaa76745d49d9541dace624627bfcf7f122d5aa63988f0a9fbf16fc8ab57398a165ce2790c37f1e754c5e2e186209f3310849865243a63a48da8cac397073a0702a21c8670b86510ab2ac0412ca950962059424acc754449f0966327d154ee40888132a754c2605d89249d67245c3008eb29c67131c8e257398b261eecb9c5039aade237492b58099cd6399c73688e526b95c1e3be87812ea5551eaa38928a2a311748a84f4fabde246421097f3122d501e48b86e9280d452e8a583e507d6527a75fcebf1d8a1a429ced39d21313f6644c88a10f1a2494b3a938306c2247448a92512c6e02d405c90e31fb2108498d90989fb324941b0878d270624549289675123a2264450891923361bb448b4e398b864df2a6cc21f0429472e4e191cab05324640b4804730514d5e75490b30f963c2a750cdc91b9624847d7827f083656f2927d24f1d4245aa88ec92902ca5d8a763cec7238e3b8c88e561f899e491a982c2f726093fa625f956aafc324a420597e09c57245c2639406a827246432384cd248d44067338e63122e4fc4b4e9103122a131488051879232133c3238fc8a31b08e420f918cb0071df47448922abcf3cdcaf3578fa6f63f44bc78f0aa95f52bc49053e7925655bc47292570362246a9e6c19d209d57c69f095f127d149860d29260aebf5d7ca4f513fa15a3c547c350179e8a1c0c80b4de587163f52766cf37122d513ea278f0aaf13548cbc48cbea94320343f8880326fb245c99791c4a3d31c0c85d5693aade239480a891aa3831f6446188630de64702c09c92921a33cdc48b50c592520e0484c505d924642cc82e90c49ddb5844857522b85ee534a89cc241009a062a7e7d6491f9d50de7ce9708a0e7119c839543da87a245aba9d753125555beab788e7124d3a8e7568ea3249147e690b934323f137a64918e631cd23f443be921aa77f43249df891aa407151428587d90b26131c3768572afdf110c9c18920adef4b145938f9eb00b245c7988170a1e3248cac88356ae573cf42a852b9a572245ab14ce572c515f2e05797caae475c8c86553a99cb24ea2bdec9230fb25ef2c08d81112316066c0c8916aeeb5dd449153f9833a4fe28ebc37d23ad3e367c6972a9da3249c48d813b23ba387c79452f1afce4bc2c0bcf8d302d5cb6b96891ca44f489c49457a1af422482758ceb1122d5e76bce89229e933d2448e5559aab22462bf8d7f112513b2649582f724a9512e376944aa9ab535448b5829b052246275ecebd1d9144f689e8928a80b501448c581db03a246299ec54526795b46b68892aa427484c48e505fa0be24aabcfd79f12555cceb998922af6b5ed449156c7ad8e248abdcd7b912455db6735976caeef5ddc4955595a2be21da845c92b211649528dcc92b237227648d754fba9f6246a84ad09512553f2e3038fcaa113246c844924e9f4b3d147d257fb90da5feab18c37b2c61476e93d91daaa1f1be4a8756778d6a59dabead7d5123953aea75892aab2f1dfcacb540f8efe503a7c3cf8719655e1ebc38924a62337146e093e8a8c3372c6e393e8a627246c87a962aa8ab4c74785873b20a960b627e982ca1af56fc938891b21ae453a8f3d62321f6222c8d64fbd8816473a7bfc6ed206140f6494909926a640f4acf50ef864243bab34d66912555626ac48f7eb0633c6485656039166580a7aac5bf1ea54a0e45f88c3126d3d0639a8f409d2751e484c570daada5c3275aceb51d25502e495940b26c54756ab686ed23554e7e2e385b5273d37ce1b08df2ab8b249c8f8897123d9512eab6944aa3af11cc71b4f87996a544c7c3544f8b7e513aa9dc9170dda54ec8e2559992421084acc4eb3922e16dca21507380ea070a76bcf09032a3d4abe5c21b2f9547be7e381f3293d5a564338916ac7b0d14b1e545381de3ce47ab545fa8be24aac11d823122d457648b86ed0bf651a2818c9170bf6561ab15d62b1235517eaae89dd28bd3fd697e892aaa1b1994b19c8b92375378e8aa92f0aaa355447825785af0a2492bdfc92b11b65efa80dcf052906012c0c554efa9de406c41052f39cc6399486f92f2a36724a4af291e4a483498c7e792251e5e50a49205675acea2492700d47d23c95c2659c8919122e2c9c8c897089dab3b1c7618f529e8f3d1c3d64fef8f7e1f0c49b54d58dee5a92b0dd15f2c354a96490841b050246f2949d29325d64a94917d1751915383e48d90d51e12413c70791dc9f9719dc7e552f9923a199497c5817ae565bba9ebd46527d1520648d8241290143be19390ee9c3b3a949f850c7a18e2452882d5bf2209407679b8920afb32484adf8f091f5e)) (q (ReplayFast.packedGroup 6 0x383c7c08f1b20aa4fc49fa9514a6cb4d9485a909701fe033cb92972b18de154cb4492db19563dd46608ffd2a861b143748f33175e2dbc7c090c925994d962fd89231f923eec3238fd126ca5dd47bc855b1eed3c0e79e892506c258fca14974b1e0e39e4738948d238539fe73f8f02aa1307b40f59508a75324844929383087a4994b1f834d088a577c21a83612c1e39747308f110cee4ea42e9966b122e01247fb9097297a57541738e18aaa343549e65259922e44dc80489291b7a3cf492c892108360ddcba5891f2c6a5d6449190d1124a58fc7ec85fb29663e0292cc92906ee248479e925921a244f4a33949312454966494925922be24841bb8fb110e621c489b90091b7a5f8448f8377239e101420485fb12423cf4492975927063f64b1f960f124610f421a95df088a50a49328e932aa23cbc2ad8fef110a22f4b8696b89fdf42cc3db8fef27e2373c8815551a1b6446c4428fef2d713e0649289212c7e0d349c184452bbe10d4a4283612c1e5d2c9c99071080a3e04ae19551279a09fc0928e192cd6012484b54b3a85217ec37493f722025dd292cc5fb0e06175c33790091242236479e92591252248479e90d1271a248a92cd5351e86225c443889d1cea3a7474889252eb258fca1490daa5eb1edc97a9234a26f236448d866f226e403c801851f0e06175c804892912423cf4492975927063f64ba58361124610d4aef8445123e43448cb92592e96247c49283612eb2465cb1f8e6d1cce3c6cbba8e1901f252cc024904f024a59aa92cc9170bf64fc492c92452a365a4443386d70d86156c6e790a2a013248479e97592e96248c39a891eaaa324849c184352aa204949e65265848a4992aa8c9212706111421a97e5124a58fc1a6960f2bbe10f41b0966b2aa2012420f8415212e4024baf949f1bfe394aa15c19d2fc9554649091bd00923c14aef95509fdf1bbc373914d1fde248c1a282f728564162ab5c923123e55aca0c9690a31724941a49024a91b249481283492d2a247a6f4c77d1e163f446f48e9f0f595f1ebe3948cabaf17548b54e199f8e031c70c4dbd924a0c0c6dd8dbd25aa2482b59d3a3230e3f42b90c04d2e415fd6905913ea99351bca5d5171aa225ca48b89132acef387c82754b383f6399c78d94b32ced52ae7968f2f0d1652aa7f6cf371245392e72582149beb028411b8df4a75f24640ca891904824eba85fc77b217d46b6495877d11ba42528e2d1832389452646591489f030eac20280a306c20ddc7c089190756102420295e5123e48ac49183610146465c48b8377235a3fb448c83ab075e247c49183610146465c9a1841b2ada1ba4a5581c71bf23cbc90e87bb0f721ed43de94c9080a579448f836126863c5426291c72fea4bcc3ba8f092d66575c0fa918b1e4e0314068920927e5462e37695d7231624547938f25126953269b28f191d1e532448d90390e064ffc2e592492fea42d42c4900327813fb67f695e5122e6084af28923122e4d0c83e980f236a1eec3db87bd1fa24fc478c8e8f23923adca64891b0cde1c0c84451b587560ebc0518361268648748598f2f111622140e08201236a434cb5c8f45123637d4a4294c32fca5f6c78482e529b53fb692f956f08e611a4237949f3042246448d870307560ebc48f8923232e245c9a1907d301e3fb47e8921d1e5e388cb0793f29f0324740b6816f22b23f54234846f2b3a08b410c91aa9fdb246c48c8e8f27fe172c85a92492006149c07c58218c8e131488154c9b01e0eac1b0948503d65f6ca6483413041536e1a08e3b304141f6bb097749b9f245c25f84c512465fec48c96b90cde1c0c4778885234a436c8598e9125725cac9ff855325b63dd2867c91f122e1bb4b9984c72f4642e277bc91d01425022c03d14d0d6e3f42777d28124cd597648a84c71d49462eab686ed231624527ffcf310bf63ffaa67cd2d1a5e2164a6795f1122d464e48a962d23255396a7289269bc3375c6f09096a7bb1e344954f679b7636d47db8f669d273a4c49455ab88be0df42285287ad16313494357af86925eba8d0c367084a4682ba4d64b26234c44afa96f49e3b24a40b790b6a94b2464026842729493bfe495878b28bd3c0e7818f011dfe3bec32295d71e39473646c950ca397472c8e6568d9a16343cb465335916e5ec2b78c86720d149feab686e923554ace79e8f5f233d4dfeaf289170dee4dfa747c6b303de246aa6ec919009a5372a1acc4d286946b6182877d23594e5e7df93969edf0eec7b74f5b989a248495892b52dae522aa1ad57328693dbe1e191bca86b3164a1a552b8b1a163c71050eb923611cc8755321964e4c82930d26112394e862679214a64324947cf89292642245abe5c23b2f954c8637692a730015b961a4963eab6724841b095b2ad9b19e49804e35924256641b0804d1c6a4212c00c91916724644a315833a7925c4270ece1d22054ef67dc93bd27e1448e4359108af272494a14903ea47b48f4aeb5081964e49e2a1bd4371f4d3b2ea4b9008a6db4a04ab78439212958eeb1d8928a64b24543ec8735264a5f3c9b68f0a9f77190c80e8fc8b06360c47c357e9922e12eca354ee7868a3b9a92bc45d06ea495a958d2b1189a3162a65c5d120c9603649388e52f2e4deabffc9290842426294ccf9d25315cde49283612e6d3e16ab78f84a94b24640a194a49c93) (q (ReplayFast.packedGroup 6 0x489c5a1968730022ca4bc65625ac4a248abe2c917164e4644be256258e6a232cb129682b0673e4cc1950cfa5223b0c9559477219d597e20d965ead1331c4b44576598e25d92b42cc712d094b8e971968aaae755cc958500faae6316aa45d48b256158265d29608addf2e94b7756f7adee2dea898d6f716f9509eb7b9426a58b4b145bd4ec3a58a2df2948d2c5284d50f6a1e92909f4f50f47d35295a87a2de27cecf9d25294a8e7ce92a29f233e4494a5723abca457c8e75535aa6a249aa6bc86729ad58a672f9628a18f02ec8634ee79dce24929abd35712455996b32891c9f1b3e34b915819b03224527b3cf671249495e92b892aa56f4adc49453e791b24f9aa86d50d12554fe61ba93f8aeaf1ba4bab50e9816a43a26eec0b702de3772980c5210cda4c0276ec0b91bb93af675e891aa47f1dec91f54d78b864c7439a88cb104549967e1909aa82b505455b57bf8fd25efa722d2810fd24dcc4934e39922e1ba471c5833a55660ca867d7112c0d60cec199606a44f3e449514fcb92425b96b728924a73f246c5c290c9221d3a7648d8b8322ee443a73cc92506c240928e5d1cb122d5f1e79b8916a18f028c79e90c6a5134a24be350e985f243a2aecd5d9122d5c861b097209b7b24846de89170bf6246449496591fd936f6b2c8dbd116e248a6decdbd122a15242a389252cfa577c73c80492cd63c44783804d123242d479e8361204a50a4b2c892321065db448b872d28921edc9f88fc90d921b2c74e4e799b7a245449283611e7a4094a1496591246420c73c88b72ed939e646c8dbd122a151c2a49659124624a44da89250a8a0d8473c939f1e7a420c812967d0886577c1818fcb212e489c48c90cf087a1114722915f08361054932942929ad49964919227123224a49328fe7123e0d1caa394792b863b743818ec29dbb477479c8edd22ba3c2aa6bc917124622dcabc54ff91162214a7f50cf925250a44918915239e5f8448b95e5123e440486784c70e5e535c8984ec39246489c48c8929285219bca7f888511da23bcbb68ec32fc24e4448f910125725ef27e5cdbd122a2494b3e83032bbe110c79e8361204a50a4b2c892321064e7c73c85470a923f9c4da88d9123619bc7e58f451252489c48c900f0a3e3b0c8e797e11d26579448f94ff2202433c442872f1fa53f2e6de8915124a3cf42a283612cb2248c0789003201e489c48c4ec39232175c8af841b2a694e7e4948e791b7a24542a385491fce26d446c965906ee248c8688919273e3b0c7e58f070e7a24642e68ed52bca3ec49c99232a73f0ddc86889190b9a3f9cacf8917273e24642e6959f27214e7e83784c72fc2247a73ccdbd122a151c2a48fe7124a39e44269659124659f422195df06065fc448c939f1e0e1cb4a6089169cf324a46de8915124a0d8479e8fd92cb2248cb3e88b72d32110caef95831fa60c0cbf8915d123136f649089251b7a5b9448f4dbd9b7a248479e9759124639e4a5186c30daa23bc476975912461cd445b89250fd20d8448b948d2c3a5bc495c4e79914219dc33c89211e7a245c73c866f1236222c36786c90d7e588c6de89211252236479e97592bcd39e67838e79124a5d64ba58361232e55aaaf3c73d122e1fa449195e728fe1cb448c94b9109a37a432393a3a8d639f47e44dbd924224a479e8dbd0a9e26dcbac892321a224649c693a32092245c8c38fbaa74724a44908dbd1e7a5d6449190d11232600c2a6854f1fce26dc46c93a322be106c9ec90c10f6e1eec8af9115122d4f669ec959b1fe21604b6453a3922e24a41bb89211b7a249479e97591246434448c98030a9a153c7f389b711b2461c7dd959b1e224e8cb5993db217a49ec8ed91691faa375484c538d8bf6245a7ddc9b711b243047e88fbb0afe1604ac64dbd9252248479e8dbd123243449c689229b7b24a479e8dbd20115786af0921c9b7b248449297591fb25d2cb1f891f28525bb2804d0091252248479e89252eb23f64ba5963f1246247ca1490d11b7a2484ba589291e7a5d64492963f2852247c7ec8e912d2136f66de88870fee3f9c85993371cf239c473a89170f6e48448e197fb27e23bac9358fc89b7b3cf446c8dbd125244dc9d489212e9630dc55b8f9125464b14a13975912464344c118b7d25564964a3b92af22ea2494b1f9429123e32241b08fd919922e148048c4d193e3c0ca5d8f2d1e7a23646de8929226e4ea4490974b186e2adc7c892a3258a509c1bb975912464344c118b7d25564abc4929383087a49948ba963f2852247c22295df086a3224b078fd91992402464f8e5b122e5c242fd97fb2be658247ad909125764d6ca3c8baf2dde50d4b448cab1982550c7998f810dd25324c1394b320fa581447786cb1f6221843418e7f22993e0655b8f9130462484b848b791a7a24949c1843d24ca58fc1a6974b186e10d4bac8c89199231345b793cd1f024324a8492cca6b7245c1a6837726b6219ca5995d4a9773cf446c8929226e4ea44908925270610f493283772eb2248c868963f069a50a4ba58445086a583c7ec9009266e3c1c73c8e711cea470c48b96350c2610547e495d50d9652ea781cf031cb61cf469e89172e1217ec5bc95f32c123d6ca45909118b24aec9b28921122e17ec79e975912464344492836129865d2c48f9383088a10d421e8fd91e8a1aec36595632976) (ReplayFast.packedGroup 6 0x5e7ead489229bfb37f4bcf8936a3a359248e852cda5b6154cb954e8f97363a3c5cc55099b9637249fd56059cc63994adc507d9cd639b4adc54b39b82370c9fd51cd92561fa48e657bfaf7e24aac13d2fd2359574eae993e8a28730dcbc191432ec939f626896daa34f146427f91a69d073a0c73e91c6a70f550c6b49386abe757cc5c654c98a0e1dfca384f81925623649c4503b92561fa481d91cca86b4a1c649535b8cca24aab59cb852d66246aaf9cb27252952e6465872d29715c26b81968aa9775924a4d5721a3325c847824f039b7e5e1292cd70b2ec95596491877d2ac9608e9a29758a7533cf47af9220ac732494b3e9638a26f5eb4b445229a7c244caac0cc412b0158e6b1c92289efb5c0cb319294ad675c0cb595309ae064a3a91bc697246d4946928903326124882ac0d00f2b0146168c28d3d1ef93bae7af8baeaee3246c6e09770a3875f1c48c52118efa22ba83bc37d20ed414e17b83432a5945ce48c864722e55c7648d8b8521925c72a91d5231a1d394622e8e50a6af4d5c8294e71af1a3a463838ab6ad135e2ca199688a9e34324a78500990e24912b59cb8d2d934324b0550c196de391a9ecd7192f05444648b88672b0e4fc48888f0a9f77461c9ae548f80ee523a6f4c2fb12495596ab28922ab431ba4ad051459b92371c6e0956d0dd21bb48a289149d3b3a745b793c8aad758dcb5f4e21a16a3882845c1d703b603c2878c91727e23c2c26291caa1d7400c8755761922e1ba4bb04e438c86245a727c1b928f14b4ea149024aaf350a41a190daa47b310c8a157d5911e224cbea4df382ca24726f0cf452355413646d904ca3e7249c8f9899b23d951b679b8916aa334a043f492672a3224a270fce1f28d959fe213804d06c259fab5ac91b2d6a58aa923cf31122d3b263ec96909dab3b5448e579f9a5a215c69758058836473aadcd5b9123e45e449053fba7f6248297acfa52d09524e0549492a93310d48b45329923e3c247d793289cdf3e74c008b28a6530d249945337a3225e34b7f568396725a0a971d5f12dfd5606b448fa5989a3152a61c3612985459e48f840b22cd5e5649187852f29459e48f82db04ce459a6efc4211bbd49a648c87070bf64452ad6cf450e0e4042b43c16f283d3ef61b9841b1f794fce9f991ceae1f02e4a9851ffa3fe247a7a4c91710ce38caa93c27f07820ef4a934e5d9cba397c33c8f489d3f3a7c753924caf4f5e9c4934f9d9f3a5c3cb4395ad25315b2e48e80bb04764042b46d42d2a453a5eab7847324714276235847128714ca601c9328ac8b1cc4b224e47a51e582cb778e4da1924ac2a91d523227e32f2985cb271f213a561bf82812841462e93d918aab8b249c20d95c4b0733e44c1c8ab6a11f248c465921a9c4301347104fe99fd2247a74cce991249537648c823b29b93b5637690baa4ab06cc875573192321824b984e39922e219c71c4fe5879246f274cce991fca24743f58917265e4c8c78687e91256495448d847312523b548018831106620bc4159281211e5214a098e95060a0bdc1808fd512464c2c0a090eb24be47747a28f651c423f4485a87b3124249ec20d939321723934723909c9d2b495448d87e9125611cc94090789d331fa44959255123611cc94090791fca2ebc92a8ed50fd224ac48d8523156e489c4948eed16725a0caf39711219e0bdc49191751232327c64483010a323a6474a8e97170a247466490031a7a35a4419882f10564a0448b8b2726624644bc6819d29d64324b818d0b171a582cab99091257654a4b4696cb21763d1487592691faa466484c97f91baa561c7d2927b2b015a366858ab70dd21bb45b7891515465c5ca0d8c4322de403cb448cab1982550ca6f968d2a4632f46538c93189a4b8a92aced524aa3f9448e89290fd224ac76a883110561fac4ed8e571e1a423c48c93370e0624847408f4308364e4c1b090b51cde579485c91bd2dd20f2428f94991e16248c39992f4a4ab1494991508f92521fa4495908f215d3f963f4892b250224847f292d69dab4a044ed87e9105620bc41988311daa495448d89291256249449091cf2bca245c9ce92d706c2423c48c8fe5123a601448c891b290a24841b0892b08e6245c70581412f3e3b2492f91dd060a248c72687ad0f6e1eec9f89247216a42e4723909cb00b60146da8db9009202e487f90b921264094b1b827f124650a415287ad2aea1ed43db891f0f761ee49f892450e0e378449189171e8a1c246f98f091e32508c91e9578b00b24ac8478921124a59acc028fd5050255140b996792706494cade82a325a6393c1898e4321e13f964948f1d02da4f5292ac9290fd224ac492892125024b5c92a8f45211e246438195a5123a3f9478e93d4a4ab24a43f4892b124a248494092d706c24954492892106c21fa449589171daa4a049ce8831106620bc41590351eca3a0485a91bd0792422cb11819d22d5423e492892106c24956ad9948ca11724ac845925512460c1484757edafda245a7d9d7111eb5427684e8fb2ad97246448b86472d9651aa8c4d18927e1579e7619476a1ff248487f8f04ab5711cc0ce95aaa91b2494bf39611016a40caa51c6f71c553ec694c96fe9c7312fc71c4ed59252106c4904fd39d1e4812958cb832dfd56d62df95b4ad17246c5c290c9171a5f4a7c8cf912e1e5a1cad6978cad07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248ab55c929216e249c84f88db2d55564eab686ed2b255b2e1808303123a520cb655207a806481a7bcc9150a8a1bb4b574ee386f2551a9eccb6f2e164f64a84907d1dc557d648e8235260d502648e8f3b281148a67db83430675544655094f52a222dbc5508b271f3a2ddc48b8e47245239acafa4fff809a245c20e8143048252947ff8f7922713fceae18ff32a7d48a65b78aa1164e3e745bb8917122a53d49148e46a75b05949239212b07f0ddc9295439842e50e2bd0cc4d186e57ac6208c55156e2dbc55097a1307e54447d3583f96de2a847ce8b77171a30dc48f8921122a5ca4b858fa720fa60fa981cdcb26064eb292ec07503fa0c9492e523792422494ad982f725a93b8eaf8971ca9eb2dbc5938f9d16ee245ca1e8f9528c95f76bb1911d248e24743829212a8cb582ca328b6f1c8e582c9df95f49f9b52cc7e6546daada0702711ce2328da5f728c9c3610af6464a6fdd70b27b2542483e95f12ef15fd661b891f189a24845b792eb196632d4a8983230f8a4fa4b9297f5252541ce6e48dc71b82119c8398dfb1e5a53d2b94cc4d2dde4f8cbd04e2996de2adc7c88b7717062e3448d8aa125464b149e489152fa658247148fa6abd72dbc55b8f9116ee2e3455095eb2c165bbc78d93ab2e523e9a881cb6f251e3932af5cf9116ee2a8448a8b8d2c165bbc74795eaa91b24941b09092a8cf225c44d8899122e245448f84c7124e236c490891d1b7a1bb4494892508420ddcacc8361227a5d8c9ce9467292e5234b1a8fd520de440c8d28e272c5a4904b1c965d1d16407c78587ad1dc648dac28c91b170a43247d89744a743165432393a0b09f4b14955584dab9e2492826d04d1e0d612e2fd924720e9573e05d836121255c66621900f25ea388cb8c9782a22b175c5c24e239f4a388a9d9c3612332424a711d2bf2ebe388c9d9939aa9db24642eb870f206a133cc0494ed222a573c2c090ecb0930d748125847ac460674a63584586060c0474954ff898e248c3be891d0bf61bb4381906f2d3a53fcbde53d582da05bc9ea57f7ae5244cc78d97f6a5cb2dbc55089152d9e4cb483e8f1924164b92c21cbb1226e4284723504d8e7a4132c20d643238d60fec1f9724a8730874a1c583f9cd244ca7f2c3c51fc9416e82d892aa0a702ec829532d96de5b3ca8494b327f64eac9965689af165a24a8494b32756582a7d8cb391f622462850caa1164e4a62996d5111eb95b9e48d8237032e371c6e4951d12e25ad2b7dd5252f825beabfed1331eb950c6be492f522f250c2b4dd69b1e153936be98e4d2c11470647691c0b04f22dcc134fb1922e2c9c8c88fb0ae6b1f64b769110b05f51f4a1d575b82da4312983c91d02de030483a4e29a6ca38a2bdecfd12f793ae611691aaa0e707ac839551b9e8a4752b96c66f28be1e2477f972ca05f342cbaf570d9a225c3481790c31f1e546a7c4d5252a465c7c685950b1ca5373e38186ed2b8e521c85d55239a1e5c34c1e95231b9d4b266859386a0a35c74b6754dbaa863ccca92971f29b64b2c82892cf1a163cfc96495239a6a430ca91502fa05e249ac1ed4df2596430c68e502f9a3a40baaf5d1331f4d542e828950aafbb4afc6458e232ebe324c9cd970b296660c2bface8f2fe9388e64f92bf194e3864baf4e6fa54639baa6dd5431e663e3cb8f92cf1a6a4b2479f57db925623749c450d3a26251dac07d2bd1926603a75bd29f1e7d5cf6b9e8924a94f2484ad99720a05f4b2c817533f9252101c99f4f8ba3fa3e2ca534f27964e3e72930d5d324c22492acec35d2b39450668e8927193e44dc9cd95431e66324c6539140a1df32cc8778cb4a2834504a928d0b2e3e414479350599eee549482c5141993e34746538e192a86593c965952322813db69738f6c9e4f4b1c7935059ae3e4162a91cd1d124e34d469b8d2d1a5e376469083f12a45530e05194c2a36b4af4c07d77d2ebd608671c8f22a2833ddc8a053c1994e5814b7c5209964e3e429c3d2bb273654a49c34f279eee416669a9141a2823cfa729d2cb2a35373e9678dcea283450471c4dffa53e3cfa7f7cd0f1fdd5d7ea949543258e593ca8dd2cf1a6a373e79f92c9a2824a7a7b6ccbd1ed94bb69768d329f1f3e3c964570d9f1e349aa6fd4df25913fbea6f8d269c3332b466152bf99564afa954ccab19854a4694892a8a5574a449555427a84e4aaa7c9cf9325554b3e6b392cea543359c950529f9ace4a7a7bbcd69259d3bee6b492a09c7335a494f53f3a7e624a283bd28120ed549ea93891ab047608c49254939b76524aa7bc66329ed488e911891ca3d347a448e4f7d9f223df2a64d4c91245523ea4789229d933b244914e579cae38e2b58d6b112396016c0289289cbb397448e504da09a249a780cf011df61dcc357902121bd50961b994249ddb3bb44945285a52a4a1274ace95124d50eea1d8928a4ab495448d4fbd9f7a24a2a1ed29528793bbe9238eeea677491c99d5137a26e248294acf9d25293de63259102aa2b0adc8fe55d3aba624a29fad0912579558e944942ea8db5814b854fe9a8520d247f4522391de1c3491157ababb23a1cbd555d3aba651b449055d3924a248c1a2963f1241478e43591e2a75f4ebcbf64fcdac0a60c2a7bc54729ed4da69b48816a5c74b8cb254deb9bd63f32afad3e12bea574a7d2cfa52ec94d9656685a71595) (ReplayFast.packedGroup 6 0x548ca92922f2f1138fe490891f122a5894c26891c9c47315471154838476520c808526592460dd42398fdb24c93b1eb0290ac9c5738ac4904eb99236147c35494faa6f723942eb870326f538ae7158eb9123e3b1c9ac89169d8f249448a8f3d2c4a0d848494e2b9c562492769c415080a473a96acf3d0a8a4e52a51d4a3122d38ae494892305ee3ae448f8915122e510c37b8e2b1232108489e939d07124b52a21d443122d542ea858d0aaf134ba4bc4506fae8238629afcc9f257d5e86bd08c92b0833cdc5944edf8c8616fc2fd91569fbf190c7ef541da2be1084a0e4eb99d72247c48b8867122a131c76f86ed124a610482f892326be1cd43ec93311c6616e48378ea51da65cca837ceb9125261044928c9f20be248c8ba8c89122e2dbc5508b271f3a2ddc95192c5279230dcc2792af122a3b7c4908f3716724a64a7f9091257624648c8928f2206247c3ec8867098e1cd48e386ed266251ac8379393216e34f4adc90df1d8e248420d8cc9189a417c491837d22ea322461b891f27aa56f45d7946518823154b8591411d320f2471f925eb083245448b8edf0dda34f44948eb9186e2a849518b6f309e4b145938f9d27924abc5bb891f10ce131c4938d1b218661049af87350fb224846268cc91e6e246459c91911efe457481192992206419c2dc94ff2c4e57f4b2c8ed31912327c84897332d1e56e4409978b259157f661b8915122e61046268b6f15422c9c7ce8b7725464b149e489291dbe248479b8b39253224648c891032c4e613c95794ff123e219c7bf915d20ce1bb426390230bf633243ec89272186346c4928d3d1d7257f4b2e95b92f925ffc3cc908720b24d8abffcc892f16327c9c38d0b101a5a4c70e5059a5025932c20c92112523ae4492892326c60e241c593b29c3b247c48b8867122a131c70e8731308153fe62692b51eb6542483e95f122053b7e494891d1242249476f837d08366114b3a4edf924a24844948edf29fe248c4908bb11912313461b8aa125462dbc9628b271f3a4f24b88962716ee2e0c5c6968922ea2494c2792af291642444948eb9254e3ec4b948c931992416276fc91d27aa5a7a82cd77d20b2327c65350599a7a249c68d90c322ea550c95e8f33258e4162a7fc921309a247275cc91f122e219c48a84c71d721bb4a7f89230efa1cd43ec88b72dda24848e38edf12523cdc48c85fb222153fe490891529fe24a449297ff23ae249c17b8eb92fba40b44928f5f06c2424a816d02d280659e2816cdbd0fd2245448b86ed123e219c263902d2cba4894be7931d2d4e39542df904b20d64814328872b26fa4d04b01867924455a9e46c891f098e43e4b5388892c895a9e87c901f2d4d59c683590f8a9ff248475c8929124a5ffc8eb89271b7a1fa417b8915122e1bb448f84c706c258b4b2e922511b253fc48c8241009a59c4b54c919123e245c43394c5295e3cc4745d46b20de5e8c74596a8a9ff245448b86ed10ce131c2fd94feafff246c75c89252fba5ffc490866f05ee245448b86ed2cb259d48f48919227a48dabffc91b1242249c6de87e90cde24a417b8915122e1bb448f8867098e0d84b16965d244a59d48f48919084244f496a83892ffe5fcc98d946b20de221474596451e153ae649297dd186e2a849518b6f309e4b145938f9d27924abc5bb891f122e219c48a84c7123a2ec4b88948b1d72248c644877d0e6a1f6445b909128925bb44908c4d238e3b94b1389291bde42849478e472d12310462a93eb27aa42da9f5cd3d1992342c43389271a36430c3f490692b72327cb859175257e324c9cd9529194e550c96395252c9e343c69a93eb2795428685096aba54e2ce29f5c9271a36430c9f5574996de4a9c7d84fa796de2c9c5c18fa71236245cba497789d732474c268920aa7f54fc75c55dba6f2576cc2555938b7e408a79dc91d1e764002beec92912425f7448a891f08ba564cb558925122e512c1bb8867098e108488e85451e6e5fcc491906f1c660bdc98291d7102a203cab78927123e219c48a84c726a64c5490983b1248243e42bb85790e76505c91a87c1240e471a88ed11d12395f76490891b2d56564c48b97dd12295aaeb559593123e24949288921048258c448a8917254e1bb41bb845d10ce131c210804d06c24344bf989231c6651ac83982f7260a5964baa8f2d303a58b4132974f2b9a3c2491281cd2ca94946ac9845d124a4a9c48d89210cde245448b86ed06ee247c43384c7084201341b090d12fe6248c8378e3305ee6134b2c88152c5a4944b2e91c72846519ab55c9292b26247c48b8867122a131c49292a70dda17ec811946b101a203c313862f2d56585477693f8ad57246cb55866f02ca58440b08dcf1e264b5449056ab922a245c376891b2d562482ac9c9292b26246c4928919123e245c4338915098e614c79896e912420d847ec93d5123a1bb48ae93812046248c40997bcb0a724a449289192b26246c490891f122e219c48a84c71fb20d848d4969f20463dfc8ae881322724e0648b8867122a131c811880d0bf60ddc17b91d7260a5964b16956f29ff3b6c70e50a7a1ee613485351a9aada1bb48d45593924224941b089172b263cc448c891f10ce245449493d5123a53fc376866f0e064e0484955939242246448b89152b265aae48b891f10ce24542639023101e2034b555139af7a)) (q (ReplayFast.packedGroup 6 0x5f3c3f488d92766596417a962d1c3a4a4c20d82812b795f3e55092a316de613c61b958f175e3e8c962939f2e22522c48f892b238224a471a89172f9e2e1459395eb1882403c97a8867122a131c3768ab722ba3b7c85685fb232224941b08e3f123634f48648cc9124e347420d977b122e1bb426395b31ffd5dee59c8fb12c965dec8a18c4d25ca32547c48c8b0fb21df445b8735238e5e94bd194232b7a012414090f49c6b24848e089291c6a5f1c48c4e359246322c48c8e3f23822494664958f123630dc5d790c9170a2dbc55092a316763c9c5bb8b8d2c163104962939f2e22403cc278fa329164bd40cc89291a7a24ac48b8b272532313471a93d91232247cc1494a5294d4f664938d1b2186327c9ec558fa38238fc49081971236080c10281a52c46563c49195491c56249c94092d6b08724acc2191b6a383248449291c11c7e24740d2892b032e246c46e9623123e245449480bb06c25c04c26902712463b248bd9549116e1cd4282892723764bf420d92811e1a12f49ce9391276e5ba48e3901f05024bccade51c19232249495389289c7f38fc4944eaf924e106c8e74e23a57e388cbaf917527353ffe48b836104820134ba688671ffd40be69e8cc92ec640baa03c9250176424a7c4d2e91f11609e4959597304d38ae49588b7235940ee830903aa4bf24ac46c87e9116e1df484a4e3f922e248471f925f0bf6245448f86ed1dbe219c26389251c5624ac1b094070e0619bc7a89093204e248cb5a8eaf0e6a609c746854924c5501e71f925f0bf6245448f86ed1dbe219c2638e2b1256501c49196b50fb2470479b8eaf116e1cd43be86471d1a3a0c8e3917b22ae498c3ba85b90a9249ac97e93991f92496c84a8f7b11aa4b7443c9594a863525c87f5407923e38ac4958e3f24be5f3c4928cc92b9e596471f8e2b125617ec48a86ed20862ebc5c2891b156e327c8c8891f1dbe219c2638c3715424a8c593915d280e5f14811946b2bd642b45b795e7219e3cb4325862b0c52188c62090c92e222ce47d8900f291634f4b2594312f06450c95d939b2a863ccc62692e5245e203440790732c2a5fdc6fd52338c6a1084319964124655f3e4928361122a1bb476f8545205602ec84990272f9e5ad6491877d116e5ef2a29c8dd0cde246479b8923009a1084a63945329193e26837935f2a863ccc7c4525f9c56497c49390c31a36327c55092a312322cec7938ec3255630dcb5a8baf1f46247c4338cc9124a38fc48a8b27253224846268f371246322c7598b6f27922ddcb8894ff212234f4bc48b83171a51947298f131c464ecc68581612ec5394e48a891f1c5638fc433925f124e3accb5a8baf12322a849518b3b1e4e2dbc5bb8b2725325e245c18b8d28ca394c69e932712423cdc6458ec327924aac61b8fa329fe4244b888925009a10841b090b9124631348618d1b193e1bb42638cc9290e523471180b91a165d8cc1281611e923edc40a962d2cba5e8abc4ce3f1232248479b8923124a5f34bc48f132ea95e26b5a8baf122a247c7158e3f10ce497c4938eb316762a8459392991256248449289192b32108479b89231ca65f34bc48ab72a22090469e932719164a8c7938ec316de4f249558c371f462ddca7f90912e220d8462690c31a36327c37684c71992521cbaa8e2305ea38bc685962d273a41cc912965d2d515e2637689250a8a1c1482197551c5e4e72729c9191c7e248479b8c8b122a247c715886724be249c7598aa125462cec7938ec316de4f249558c372d6a2ebc7d18b2725322ddca7f90912e22249471a8c4d2186346c64f8cc91a7a4f62759c92b1d661e248e653d9986e589c5c2891b123e2dbc8648b77171a57c4b05935f188231549ec8c9320de329caa18f331ca65e24a928cb3196a544c3e2972527d2414292fc919124a38fc49095b31f4b3cdc4919193924a10749d981612189604648c824121d25f34c0854a592322454be694a530524eb47db9192ad6b38fc48c96b512413ace7598e5720755ad6c268fec9fe708747f94f21923a5d6c8088f2121315276a4e96b49bf7248461b8aa125462dbcc278fa3258a2c9c7ce93c92e22522c626962729ea50c46208c55122e37ec7d2935f23225de469e891f10ce24542638f5d192a41bc65395431e66497c8388f312dd25fd2c21c9dd23615c3617a9544a527247c48b8867122a131cb2e97a30e624442bfad7f5125630dc48f8aa1122a1f648ba877d116e1cd4bd295252b724a4cb8657f599165e2497397f52e19497e6538d0b245e497cb678fcd2a4938fe492891d017633245d88c3715424a8c71f8b6f309e3e8c9628b271f3a4f24b88948b16ee247c48b8867122a131c715892b124231341b08929254e5c04c26891916723b2481389231912464494c8f2f0a1645ec8ba90911a7a4304c2187b718824af49f88c552a462c9c59c92991f3a2ddc48b891923224a3c5d897292e163ec4adc8b832bfa5ba2a91cc932efa550c7998c9f194e3e24a928d1b2a46106c6858373239e38f41d683b328d95d0669e8921309a248c8ba8cc9124e3474ba094daabe35604bc590c12a1241f4af8517b924622dc8bd54ad8b2a4bcca56525fa0de329c92f4e53ae3e394aafecf312d6141367f3904c9c7b24a496b841b28fa38f2711d62719163104ac08e22a4bf550ca91522f9a1632548378ca72a86) (ReplayFast.packedGroup 6 0x3c2a9c4c9170b86249c48c841d12561994bed938912365204ab798290286066caad98372ff24ebcb33550daa1a3acc49395412a3224ac33289150dd6391448b85fb0fe21fcc6e794871daa3d14490891b1d6624a449283432cf20bd417c89170b8622e4940878d122a5a0489193b3288a050470592fd0a064dbc7e2929aaa1b3acc493950d25ee2482a86ceb3124e550449283432cf20bd44958665122a1bac48b878d117254342e1956f11ba4e9c2878fc52ee6523449053a79c8a2ebc55092a31d66249caa09519124a0d0cb3c82f505f25f14761892b0cca245437593a7156e2c9c48b85fb28762ce494c8f7d22da5c448c896b3294630e4620900f25564ab4a4592f522ba342c645958126be49c4b75535fa6be3acc49395412a32245c2fd8c9f199234f468e89212ebe60c49cd543b92525f9ca1d94bb1bc554664928929068659e417c82f512561e3448c841d2fce43146f197852a323734aac950c9c8b3acc4938e4525ee2482722ce45123224ac8568923117a2454287877d2a8224a44928927122e1bac33285c32b0645747e2979b123608dc0cb9533200653dc9de938925021fcca26841b12414ef6759956f1d42435a77ac9231dea4ef2722c92b215a248c45e877d124e55047af86651c8a5f6cb0c50adb09a2482ba3c92906e64c7a9d3c9150a8a1c1c76a8916a65f491c9978eef2c764e9ab0cc91b032e24a49b98143046a58649b69746aa83550449053178dee4c5ac07d3e5301d5506aa08924adcf3704b735831922a245c37b85c32256528c7599831215a0b84ac396a510d64742aa0cbb12a822a849518eb3125624744938929164e3e74af39711219e245c48d94dd232208dc20d81971e42059459c92992d6655cc0b792472e025d6c7de8d0b1a7a347448a80bb06c247549149469124632248ba88b72d324244ac1979d2e6a30e4ac092bd193e4e6c664975eab7756eca975849924a0cfcc244f67924a02fc7b35541925655043be91751762247468e89271d662a849518915116e249466489291a7a3ef420d8d0b122e2c9c7ce8ec3255647046fe919121ee573ca0496ab28063224ac18b39193e45b489292992e222dbc86092ad2ae6424495d8c4d2e8244dc55b939b0b06161cbaf93ed2f3a525c26094ad2b7937f649394091231470648a9541124e3acc48e8925122e2c9c7de8d0b125224ac45b877d22ea2ec455091c1232243dcae794092d56500c64495831672327c892929916de43046fe8ab72e832ec455092a3123a24945938f9d1d8624a4b55916d2e224aac956957321224aec69e8cc91a3a2454626913727365d7cba08dd9192644ccab14dfda2ea327c6448bb115424a8c48e8925164e3e747618917232224a4b55916d2e224aac956957321224aec495877d122a22dcac1976d27e234f46648d1d0a4e1c3c626913727365d7cba08dd92f3a324c87c84c12d5e133c90a93e50dea1be42c887710fca37f28e0c9192812249ac17d1d528d15506aa08924a81324a448e935306fe5022b19c92b0cbe58caaa0c923123a249c759834301760d84a9682f505f224a4a3c943b25ae556c02492e105564032b0bd6172a8147e68fc921aa9bb24640a194dcafb35474bec570d84c65c327dac78d1f694626322864923115dce48d80b921ea5dca72ec91d0bf61bb449591af233639742a492fcad03106c96b943b218a556ca4d91992c924b829efc37f26e5449645b8917122a143c32f86f70b863ee489293df27e21a9cb4084c122564dfcc17544d922e170c9ce97f9288a513298bc64709824c5aa04c91d125205948aa94089d673acc49056ab9f3a5c0cb5592989d67245448f8eb32382245c9ac96592c493ace49489251d66248c48a891f2382528c48c84212886245c89e97f307124eca759c9251d66246448a891f29464702759d1c1123e2454953891710ce3accad98926a78f246c472924f22be108474093c7263a597a8e0d1c11c7e588c48a958f1c6a067448d965d0e0658b44918eb1124a38fc71a891f2c5a248c39a89150fb259740ce891b23821c0c0d4958f2c46245c26386ed10ce3b7c76a91c712423cf4b3e90b706c258dc7ea8dd52e66508a758c9270bae2394927891f0e6a1f6448b84c70dda219c2fd8ed5238e44447589642a14b1744852562d922a38fc71a965d033a246c8e087032b1e588c49096591daa245a713d6591daa245ab2ec929124224648e0965d123238fc71a91c10352249417b965906c256649d994c51c4e0e24b168916acbb248c79b8916ac5b249471f891f122a0d84b16842112fa131c37688672cba5fcc74592409c6b24844958e35122a247c8e0958f1c7e588c7d28703122e45743768edf1daa5964b5a4fa5ab1e2ebc59d8aa1164e4a6448a8e3f238224ac71a89171f4a249c48c891f10ce456c49495111232013438293ad2692514aa88cab72a2224941b094c5186e2dbc9518f2716ee4b149e49711189a589c92f8c8b2be21bb4263804d309e3e8ca459091124634f48618d1b1992424cb2c80b9205e382c9238fb71c6658b464f8ea52f46388c40a8d0aa05f2a849518b6f309e30dc7d192c512323c9c9e49711291642449af8e3f269240bc5c197a120dd3e9648c91c12b67245c49489252b663e9271ac921124a0d8471f891b033224a471a892b2382247c48a891722ba1bb476f85fb2d6a))) (q (q (ReplayFast.packedGroup 6 0x613ec27980f2f0e3aca92ad00324a9613e49289231242603c4938929309e106c1be92671be6246476891092bca4e741b093a9124622dc48b877d122a1bb4bc787030cde3d44b4c53a9a7522472c27c925309e24847598929124e106cc07837d1da2248c48a90b706c244249ce8df3122e579448c86f71ec64c5ca4d96d11bb619743818f512c6d613e49289211d6624a4493841b1d42603c69e8c9f124649c4b6897e127563b3468593a9124645d46448aa125462dbc9628e6f2792613c48b891923222ddc5938b392532440c9568f5b21224a3c48a915d2dd6313468e8baf2c1644dc66493869be724a4c098df2a52f248c4659296ada324a448e81a52da202ec1be841b2212611420390792a5a11bc19f953f2afd4ea649493d5216d5e3e48b86ed28d240c4b47569bad36248a852d0a51e0d376e4918fd11196560c6ed978e9da33b4448e8929301e249c49093d5216d3b464908925122e248c7688f3712513b4648c8361122a603c493891b1da23d7c0d8969922ba248c494939306fa5794aba8fdb1efe5a3a768c919122a457448b85fb0dda3b449d48927301e246c239819d2b7e32245508b271f3a245c48c919125463b0ca3b8b3925325c2495592ad170a5c0c5c68baf2d9255cc848891522ba0d847598923125234f49c9837d08365794aba8fdb1efe5a3cac18fd128065a6482d8f0b245a02e479e89cd111e3c5c21a91591daa3ebc0a08f4527de3d1a768d80f1236067449389292726526caf296491ec6248c7e88927301e0df446589152c4a143c48d84731d663b447ed921b2b06485c9a195071e154ea6493980f123611cc0ce95bf19122a845938f9d122e24648c892a31d8651dc59c92992e124aac9568b852e062e345d796c92ae6424448a915d0bf60d8475986ed124624a469e939306fa106caf295751fb63dfcac1968f1fa23c2ca01969920b63c5c91680b91e7a4ea482188931f5e3f547a290eb1e8d416e5c2892322ea24946648b6f12364324493980f08e60674adf905b1a16327c95d8c89124634744938eb3154224546269271228244dca1793872c963764a6796eb2dfe45c494c8f3516523de455b580fb01e249c759892512522464aa083432cf20bd48c98920aa83603c48c95411246604c490580faa8224ac48a980f124e3accaa0892b1dfe248497b8d0b124a0d848bc9271189a24a469e8cc9139a2a84951950d16de4b1468e8915280e5c34a468baf1c4e464c64f8917164e4574be298332b4a2ce48c892992dd62ddc9e492b52d164a3ca32971d2e31603e49188b70efa5ef4aa0892b1252249c490841b122a248c45b980f235a609c77790e0b01f32246268eb3124245e461c8aa1254654345b7984f258a550449198131cde4f2495792b521222ddc8ba892725ee342c492927112523a849d58d3d1992347448a8b852d162e34b13978b22ba3ec4b759745301d5ef6491891722ba1bb42fd8fdf2f79438648b915d0dda438277fc9251dfe248caa0955d1232245c4948f371241438648b89232fd212ec3218fd121c25122aaeceff1912543455092a316de4b144958923116e55043be955d273e613cbe28b772d164ab448a89170bf6560c37697351872522c8488b85171a457475989291a7a246c86491751a3a249c4908c4d24e23a848bc841b06c23cdcb1396eb1f625e2cba293e5192646bc3f887f3290e46c448a892b0fe2245c3768679209212eca508d0b199246d28d8d1b1244255bc11b819721ad46be48b85fb122a1bb448d892b124622dc75991af1f06588c33b91052fb23c5ca9093f1290e51acaf6872d0aba436a77fc9291242332477f950d122a55048ae977f2dd65cb455092a316de4b149cf8edd1cde2ddcb458b85171a246c8648fb12e8a2ce45939299122e46448748baf2e3a613c9569573124e3acc68e8c9f1a7a4bdc6859718aeff249c9388eb2a1d3246c8748927290a0d8420d8eb32e1a3d7c0cb82372dce51e410a977f2a4e11b4a1c900caa4f246c0cb841b2fb23aca806d1bf201a549c02496511e095dfea3c841b2eb65dfa76eceff2e5a550449589171236249c0a1841b1d665c3448a86ed0bf6090476e967f124e245448d85fb04821bb47598707267a40ac9d696231ebe4ccc48d81431f56106cb868f6730923fccb0b84070702377ab0bd617203559fe1b0804d2cfe43a4ba6818b0c9651acb2495ff25e243d4aad949c9dbb245448d85fb04821bb40a1841b1d665c340228edd008a37146e18dc1122a246c2fd824102863eac20d8eb30e0e4cf481593ad2c463d7c99996871f32062c0c98ed71fe63cb41ae932b24513b761b090e92e9a3b740c590f52e42556c325932b23c65ab2b96d54112563acc48a945f2e5a3d7c7da4eff9d66249cb86954112563bfc337981112353bfe75989272e1a5504495891706c2604448d945f1dfe1e248639500aa1b245ca8689151256248c3be88bd2b065d1c2878e452a821bac33285fb0b8639747b488ed11de4574c0393f10d723bd2c03d6251246143c37597ed28d621ac42f9649300e47e2ba3c9271d662464ba3892b2a82199448a86eb2a1a248c45e850f124e24a448c89170b863f143be9583083a4e244938919122e24a420e954112562454923939d0c064cbc8aa837f304e3c3c782982912354e269c492810fe21fccbfc944d290e5fb4743982d1d7e) (ReplayFast.packedGroup 6 0xc049ed8feb28f214747858fc128fe20b4b984f1d924a50040579758a97339b48188ddb29724a04b914fddaac22464b9e89170bf650044928929015e24847ee974b12413f7648f97611fba5fbc1b091972aca4e2c9ea91b29f7724642fd87071f753f7649280af2eb14d3e48d9401124e24a41be81b12e7a249405795611232245c2fd86e9269e248420d8fdd1e3a4e4cc22975b2bca3d8c7eb891f27165e4cab24fd7924a02bc7eb57d79252551c0b7816d1fad4d3ea008925015e5d62a00d401124a2484b9e892b0cca246c05795611232245c2fd8361269e1df4beb96e5309a43dc36686d7123e4bfcbb08f812d7e55943238fc9216a13349a593751fcd4d3e490892506c202bc8498922ad7f24ac45e89190bf61c1c8c38665281e23647c08fe709a23f243218fd127b64d7493d850d2d7d50064948921124e106c492892b2e7a02bcab08919122e17ecc26836128024bdc1b9891f2c6a5d848cb934ea803248449283612e7a613448b892b28021df405793c32dca24829e1c91f232e60ec72d93c32d215006490984d12454d3e9c59564ae7b246c492973d12565a7c492891b2e7a24a4057892b03624d3c490816f02da3f54a008fdd124e245c846979f2e7a24ac49280af2eb150064958929231a06c4057983f06ee500422b8ed32b3a24d2769ced312514236b9e892b124a24a40b7816d1faa2484bd7891eaa8f551c4944ec7a7363b1c98b573d924a02bc48d973d04364232b9ec925125202bc0b6816f12425cf449188bd300651f448d92192d8e58fc11b88bd122e249405795611232219c805917d2716141c3db8fd122225f6c93f8f132771486649096e5123d5f6e97e97daa9a73edca694f29924e3ca4ae2813b24315a1664f9259262e5a149304e199912248c9748e192a8649f4ac594cea5fb1fc497e580d923217ec493865d0e064dfcc0654e9809253a299bc917164e4cdaa5cc9190bf61c1c8c39061263a4fc4a5c8e7d1f91603648c89270bae60329d1c9191e164fc49d156bda7365af2bb3c9190c8e5d9a954cc892b024f8c644892327364aa49e09066a717245c262864727165cea6f0d78d25615ceeb9d8916a6d7558448c936b04363782b5ec9271a36430c8b7580d9d026032a09c9190c8e504c26696bcafb7219cbed95baa5fb219c97e97dba6f212fcb7455bbab763c1ab9dc4c52e753bce7798f58a7ef558448c9761014208dc0d8900124fe491c9fb505792321c0482b540dad062ce448c8917164e4644bc692c0aac324a44929561281a246a930d5431d6f54a475b5561aac2248c930892b0cbe5f6c9409353124145c6a949170a25745d4bbe556192522494ab0940d123555864908925015e49847449353250258ce49588dd2c6555e64919579125622f43be984f124a246448a95490cf61a0433e80bb2ac2245c923912b1242429cbb4c5cd109a190cbb45579924a02ec4948eb3122a248c2878919309e232c490967521ee4f541b091030f0255e490b89172eda3ee42e193f12e0a24a49ea89250176245411b969f30963d4c8ae930d100250748535705923623942eb97051fa238049408de500924b8415394bc9bd7246c494984f02860efc6f54f31922e4574a348f311e754dfe42695b69c03245437b892909823804323937eabeb430c75b554786ee551a87cc923122a43e47e795f49fbb0df47ee841b308957d67e891f8ac6324a4b18891d02ca57d275bd64f29be3ada94bc9230a1e3cf4a439699252d41f6a84907d2afe4b8aafad5f5251624a47718eb29bff3fbc6ff4eb7a5763c0475b4dffa18637fa8b8d5432f86533a6ffcf8f1bfd533eb8f92cb259e3cfc94f942fa576607ca8593d29bff4b3c95d8dfea28334c4a8592eca1d7329c70c95431e6654947c7971f30414c46b0593112561541e89b978b2562589c5b795a918715cc6ab891b32e624c8cb2656bbad763f22700c9151c0251a29f7d54322b3593c95d54279e4e509a82dd6f7284d500e89894269e4f3c9c8985477a61644c2958d3092d935b2495896eeaaff5424a5993aaa62f4e6c8379175262d54fe5c2891b21924a429c3d5912cf1598e5508f27122a603cb319308a51f48f4a1a516da2ea45b2881d59121ed5b462c096d09bb744a44d48f64ada315fc7f5568dac9e4b2c7bb8f231c724aecc0f8d2f1bb25a349e95821a576395cc10582f9e8a60baba1ccc92e865c7a98bcc8b2df157ce90495f29eab245c9f88f551e1545beaa18f33258e3ddc8b78f3ea7534f4cc0f51099a62451ab42cc9f2d09499e9848e4ca14b545c85250eda1da0d849334ed19cd239ac1b096992d3537ce4918e691cd60d84b4d9267ab2248b28b7d64f257638e27c6cf8d2512310c8b753039b86371c9815493924a36d4a4952a19a6e4a8277dcd371df5607e69b981ea28f34dc8a34f019a6a4a8272bcd351df54aee69a981ea57f344469052ef9a1e4bba807cc43201d3dde69e8f76a59f34f4967529d9a7a4a72b42d685257d424684892beaf935f2495d5765ad0a4aea95ed7c9257945b6b4292bca52b4a548b65703ae0645b2943d2872ec958e6b1c8914a6f719749bd504da09a249aa41d483123947e6a3891f8a7674ecc49255cfab9e2492c1fd83f1255507620d941c9dbf1bb476f569391b25a4abadd75b12513c0e6dc8f029cb7396c72b4efd9dfa3c02c07cb272879)) (q (ReplayFast.packedGroup 6 0x3b2ab4ece691cd65a6aa96c9152b8224844948eb3123a59f448c834308be54b405c80b521c65554929962312361c0c76a8916aea724a41bb97529d2f24a47668920ae7f246c0ce984f263a3c2cb9f8e96b02724a4c1fc45d307d570648e95c130262482ae0c9232f0e3aca7d4ceb31e7a3ea28e6d1cd12415a5e66493f52d2e33247bb8f3f1c724aecb279543193e4e6a74bd6151d2e57028e6d1cd122a5a74b128c391542248ca16892530262ce4a139579175e3e8c9518e6f0dd65bec6f4984f20c24a5c8cd865d2bce5c44a45950f1cd639a48998b85123660ac8ba8c891992245c59385fb23224a64b6c96b3156e56041b08fa127ea526c91e93931a36327ca1a5297acfa0c141b09296aa1f245437596fb2d3a248ca168925302655e46f488cb309e4184287891722ba17eca87963906c2468cac18f6b0e124fc4c039768ad3b50b4bc38eb29e47593c79156fb923250b475998132f0e248ab1cc925122a0c147df84bb2c7137a6a1689171bd2248cb7d89192af22474b4e892506c2526c9c98d1b15424a8c5938f9d1d862ce494c91912e064aac5d79711255a398cc278e691cd64decb599573170a246c48a91330f76143c8ba8c8919921bdc86185c32946232c61c956b2b023cf49fa90f9156e3e84947912b2a863da479997429ed3248c3dd89150a1e50b444c889b1ed247e47558fcea1f339ac7318e691246249487c830521d9526e2fd8923122a1bdc494984f1d665794205949b0976170c8308fbf22924a5c8d38f06ad3b37a449196fb2af2246448e891522ba24941b08de912465bec48c9579123a5a7448b85fb122a143c37b984f20c2232c7b58f630c865da4a6a8ef110be5fa4b248fbf23f2601c93588731ec93dae49188cb124a50b448a8f0b1fa2560c39983051ed55a7648b85fb1246245437b8929309e5794a4d8f632d3a12ec785906111963efcac15743ae864b1cb7556fbb02647326f4d42d2f0e3acaa2ad455309d50b6a1691cd924a247449495cf254e55e2a16d84f1d6650b48e689251bd20d0cb3c531f9d6624a498f8f0306f64ecaa16d84f24be248a6ecd64f25963ddc79f8e392576607c6968d2f1bb24f4ca1696faa4cb106c1bb92652c6a4e2ab6bd6fd2dad4a1e6269136a30b4b0c8c256d7a4b25b5c94357c9af9250ccbb2533796724cdc48c4f239cae4f4c7914e498e0e19742eb98091c91468612291a0a1d7395c791d1091e455a3648f96e5124160f6ac093e327365be4aa18ca730795df6bd98c9f194d60f6a92983ca30b4b1cbd99184a86b50d4bbe95431e665a34a8590eab07b3cccb8f8f8f2dd54616b2796eb9eee5baa94ed29d230a3cfab75d2bb1e4738e479f52b5989a4ad2b46d39b2a86593cb4692cb194e3ddcb7c8f232966581471c96eb25755a36b46964f1a5a60f4c104f1dadfa500694796d72df13fde9549542aac3558448c8ff728023c749bf89169fef248449283611fee24ac057922b124658dc78e940111ca558448c89172f5e4f548099547123e465c76991530cba1c0c2fd8eb91d025b528a9c9251fee24ac9ea8f969da73fdc49597af12522494490837727aa427c20f8ed3015e06c48a994952c1e4e929eac9211fee24ac9ea8928af5f245c4928929124248ac4918f1d28025584ad4891f2f5e53a49e78de502da4b5cab8980d1f2d3fde490892506c224a40578f1d2ac22464a0085d7122e3fdcb19934f28fa404ca0983772456551c48f90570bf617f4800904d21563fe47a2901729ce56bcb9b54139e3a197ca0094130fd23e02a09c9212b9e248aa3ed633269e24844928361125202bcc018f1d0cbe5004472947d02de05b4a698923117a517482b891f2dca248282bc923117a558448c9401122e3fdc78e85d7124a24a405791972aca4e2c43688612e46415ca098e81209a1c448a694c8ac67245c49280af1242600c78e94010fd258cc91589232b525b9448f54019252248449394012ac22464beb892512522484493841b2eb63c74057865f30062374bdd92f7213e0dcc48b891f02de56dcbb094d307c2248c45e936127ee4dac727843f22c94d863fe91baaf773c7446e8925015e2484c01865f124e22e4bdd8921124a558448c97d706c224a40579803124e106cbad816f122e534c49196e5123e465cc1d93610a0e4bf2bddd0b72f764b5aa00c92b27aa42dabebc9291242249cbeb89291242249ca0093d5216d50064928929015e2484c018361124e106cbad8f1d2ac2246445c963325024e4496b939d02de534ca00938b2495500649096e5123d5f5e49593d5216d4d3e490892506c224a420d975b015e558448c92f7213e0dcc48f947d02de58d49c594d3232e559278ec9291242246c78e8923122e4d3cbeb891f2b5250041bb89251da63f740d89495231a02bcb9e8303060251e485884092c1e392ab9ecf1d124624a448d8917269e5f5c48f95a928020ddc0d88fdd2ea5392e9d28e4aafaf2494a0080af2fae24941a48f1d1246246ca00892912424634b9e89170dd2558448c85fb269e06c405795a90b86232ca5c8df5046e5ebca74830306024f3c8719479219a46ccc2294d904324714ad384152686474c16d967b1f5e42748f7813323b952e64928349122e02bcab094b9231640faa5cc9170dd224642fd8e69297140fea0789190bf61c1c8c388cb0b863f4481f90fd0606) (q (ReplayFast.packedGroup 6 0x457cb0d88732ae221c4b1d8b272502110c94c9069261239349568f5b2bd25af4b578ed128aa593498e88d111864464a0892632c92183430896baac2b5a84a348e97122e42bc06083052c2a5a7c48c984f0bf6376c7bc569fa7a25a7c81a4f799242248cc2789151ef23b447dd573392461d743ad87590ec21d7cb9993a1204616fc9ae5615a06a4f44b4f96a1124645d4a348c9f189a47345b78aa125464b1474b8e6f279240d4864984f11ca2e149bb97d319123acc49490af0182246448b96931f625d1489b939b25564ab47ad95e91a16236448a892122f23bb468d830521863de42fd8ed11bb65cbc3ac8c3927c65be46539184a06b245c85781a527a23a5c48c80c12b5a246c293984f11ca175c9249469060a5a844919809269a3c344908eed122a40dc81a8e971232464448a892927a240dc8e68b6f154239bc5c19377309e246c2eb88e5189a42bc0d295ad25464b149e48eb3124245e459c8eed28d2327c18296a1124645d464492ab25020ddc221961522be58ec5938fb120d24a64b0492ad1eb657a4b5e96af1da24d7281ad1b32ae240d497d9615216a1fb475a91f722425924b388fcead7b342c2a28bb11992541cb5e5615923240d4b0a84cf1da24c7274bd46906060c04b508923215e069405d8e9729053bb69e890b7124151a68579675124146a648b91a928d155368d9930d250250729e8c929215e05b40b78fd52cea2482b50ceb3215e414c4905239b09e4c7448a92392d424f42b34c92b11ba59a2862c41b218951be49588b728de55328f6d5cf23da3bb448c87030cde2454b2c8ed5122d47b649283452c7d3e167c291ecaba7574c8e64eed999224947768ab7244e013433794611e3224a4210948d309a028c05c8eeb1e7a42bc48a8aa11d66613c8e6931f2f0a497c8bc8b6f1a16048c0b090c50262322c48b8b27193e482c96291e11a361bb48f48f9d16763854897940530664a64bef824701ca2e0c71492b121de2b2c9468f8d2ae657a480792591d8e45c2776c7051dda24544948925122e4eb4ae78929122a371c8158361295e03bca464eed924a0d14b1f4de19f22246459c91911bc147ae4338916a7af4b149e4910f27ae518abefcdcb1b8e5f7c8f5526796de489c962968327922ce448c8917164e4644bc69266a5234a44955917716de4b12ad5cf371671541648e88ed0dde5412909ce6f24265a0ac0bd41b156e53d4c0b95d31671570694c978d24272a8c9098ab6acef3d1438191aa9c37386cb3b51418e6a5bb4a5f8820b03f4afcc0f91412539574eab095d3123942be48e984f215e36f446c89292b820df474c8eb3122a245c376933120863d14ad582f7060a3bb4180843d088a248c48c8921116e6064381841b25ee448cbc7964d22265dc4ac887bb06c23ebc8128f4724aa4662ad5c929123a570448b9331309e42bc6de89150dda410c1be95ab12523b34bc38eb29d9b248c7668920ab57246449087032246246cad5819d12463f6c7cd93872f1d42be759891d125257041be90af239a327cc278e99175e430c55092a316de4b1448a8917164e4574be2919130664f24b888fa9124632248ba905f1672248494c917925ee448c9588d0b2ae657a4b3e8305227255d448d8b831f623324a948c4d2a0e4e6caa194df1eee3cfc71c92bb1fde54946538f1d2c9649c4b7a51399246613c8348d0b1d6624848bc91751912430c48a913918723324ac095292736550ca6f8f771e7e38e495d8fef2a4a329cb7c8c4d27c559f64948eb3123a570448b8fa912460df44909123309e3a6497b89150dda42bc8ae90792cfa11cc48d932723d2479cb26850b2c7237ca82fc929123a245c7d489231d9a24827d4c915123a1bb485789292b820df47d4905f2eee588c8f4891aa15f5704494891906fa2474c2790af1dda05a483c83c92a5a3acc987940aaa5b248c7668920ab83570448c891d122a4574c2791cd2a5a1fa448e8dbd175e2a849518b6f258a570473793c92e223acc490917930662ce448c8d1b1252430c48a981305ee0c1422189231912327c7a79175116e245c59397bd2b061bb48159191253230e48218ab725624ad4ac087032bd24e6c48d8b852e3a4324947977d194e3ccc9638cc92a4a5c7c95d929d1a624f4c95f8d0b25d65f84973941d2ff9604ec09952d124622dc3be984f0fd2570449089191252247448a89170bf60d84b3c9033285202e405a968f2f1e438ca0e97f8b0275e1c75956978fb25a6aa96cbaf15424a8c8e68b6f258a570473793c92e2254b417b8c89189a2464490891723222ce45939299256244dc48e85fb122a1bb4491917530663d6c64f95e9060a3acc8bc8d1b309e430c6649697307a342c61c8f4910265ef2a96d52d124645d464495c1124224a448e967d06c2246468d981312362e0c3818cc9206602e405a90e3239a24844948eb3123a3d3c5b78aa11cde4ddc5d792a3258a4f24b8898331eb631348bc984f2186245448b8fb10dda5bbcc0a97ad226e5d4c95e8d0b2a524b1c7bb8f3f1c724aecb279543193e4e6ac09d8131a164734864952d124645d464495c112420d845d78aa125462dbc9628e6f27925c44c198f5b189a3acc8bc89191a3624a448e984f21865a5cb3c9033226e5e2c05c80b52c16589c871937718723d3c83c8b8505525f44ab785d70e06473c8af95e31c42) (ReplayFast.packedGroup 6 0x467485755e19fa257847855209956e4822afacd0b124e346cafa54738842248292ed25d28e5560e49188b72b05523e4948921122e464448c8fed924a4a9cae78fecac1324acb1181972c12610a71dce3b291d3ba67748ee1102d582646e891aa20743647e350dba32224629d1c9172b0e4e8a9bcd2470bf642a29d8cb6f276152f648b94bd0a0a4de286ed69d1246245c86e87b71fa23d54bfc941d10021ffc86d5357989a5eb2939d18912461ccc9399356a997465c8e34e6192363984a654feb8f6a1f8c7f550538692561281bd0372b094ec6b7c907d1e395b2e834941d261940de941917c9c87390c7e454bd8ac61594a35582fa63a3f4e9f88f0b0b9a3f4ac25c9171232612c48c982f230d4676490919d125252f4180830328f202ec48a8917206e5b2c18282f72762613c82981a52206582480896131232612cb4e8f2b2fd202ec8ce81a520a652f44948301060651e4b6596092022584c48b89193096515448c8915122e40dc18282f72762613c91f892911ca175c99395971e0e3b44aa35455a2060d8448a9037060a0bdcc2794552ade274ca8e93e71bca41dc786926d1bba457c86c97132c855fa61be92d69e57245c91f85d30b9a521c7e890dd0a0a3c1c79586252fd14f9e9f391b321f65e3aaa3cf0d28aa379496b5609a33a3acc8bc905322060d848e68b6f15424a8c9628b271f3a4f2449494bd06020c0ca3c80bb122a245c81b96cb193e0bdc644830522ea4ec4c27923f2556430c7a2823b046e246459c891b1706464494c88e50bae3ec49bb8ea32c124ab4aa390b71a16346c6268f5b2bd251542fd93792bb62ec428296c92a0e43749cd87b7230a44d4653964b1e395156c27891528aa4a048d995712f2e3d52a2ad84f263a245c49494552b3e4c34ac356cb922e467449494bd06020c0ca3c93b1309e414c91f81a5122a02ec81b96cb1232248488191a9233a5b2c48c915d122946a683a96b123523d1448d93790a0a14947428e9b20895b2e82994bd12520694b658f37124152f6b3a8920ac27414c8688928a0a74674759892320a62482751cea3123658dc28f9612a6d316fc9b44f1f9232191c7418fc8a33b467478f9168a33b0c04181919d28f224a2726cb6f2dee2c9c7cf89172322518c9e497111c9a2ec4a5e93089c9b2dbcb7b8b271f3e245c8c8946327925c447268bb1297b4a64bde8aa29f2f55bc47288dd24ae249aabbcfd51baa46f28ced19d216e24828cec9212dca0d848ce891b017655dc11d89191f2e52f47a282f7060a247c8cb8e9f124e2464494838b2ae23a042fd89169d3f3a7c734891f1236249c47289192eba175c17b892306060c0439a931d12520e2c8f595711d2640f4bd387eb0c125edc9e34e9f9236249c47285d7124655840d2821b1fa21cd486e90b31e5e3a7c87d81c11e165cbc98e8e051db255c491d54bd81760bdc491830306023f54a5e892106c20124b70891721ca247c8c18867232e552aa5ecfd51e1a02ecabb823b1232467448d8f451f2e069449494bd08ba427c48b83772072457c2fd947520e22482a3ac9191236249ca3a85d72eba3a0492797a6a97b24a47ea8f0d017655dc11d8919233a246c7cb82f712460c0c1828301297a42dc49054bd924e3c7c2eb975d2646239449080492dc2245c87294bd123e17ec433906923061cd48cb90a5238e1cf4c0d90dea7634ec4626892927a2613c8e68e9712422464a3483032d0e438cab891b316de2a8495192c51cde4f2459c8eed1a36327c18296a1124645d464492ab215e3acc48a8917164e464494c93091c9a4ab47ad95e92c9e1bb48ae85fb1fa2551c6859239122e24548e68b6f123246445508e6f16722c9c94c930925464b149e48e4d309e239446c93e712362e1487d90c91f625ef4ba28c39255245ba91cd1032d1e5a6c86e8e6b0a0a48e499188051e95593e85780bb1dda346cc2790c32d42248c8ba9469193e31348e68b6f1d2e246448b9191154239bc59c8b2725324c2495192c5279239346448bb12d9244dc9cd92ab255a3d6caf48eb327a2551c68592c3258e4ec44909179060a245481b916f11b222dcac191331992550cb2792bb253a34c49e99525194e5be478e93e3251230e4b998ab6a2df613c8618cc922dd4ec6626892927a2613c8e68e9712422464a3483032d0e438cab891b316de2a8495192c51cde4f24759917916723bb468d8c9f2d42248c8ba8c89218624549d896730fd2551c6858917164e3dfc94c8bb126123934c1995071eb64fd49cd8cc922dd5a1e74b892112323bb4a34830527a25a8449490af122a3c34060968706c2012497089172c9240dcaa696431d2e24a448c891522ba56b47a29306ab5b5a846449469193e248c8ba91cd1d2e248475990af2b5a2adc9338b6f15424a8c9628e6f27924aac9568915309e06941808eed1b6e03049e88917206e3d6caf48c4d123246445938f0d1672346c861936522ba46a479890cb1762551c2fc891b1f4e44dc68585d71e3a4e6c653918508863fe4ab8904caa9b245caa69592ac87248c881984f1d6624547e8969b21ba39ac39d85052e5e4c8c1719643217223948af891b046e5cfaad6ce9712325a849e89469122e464448a90af018240dc8e681a52b5a2dbc55092a3258a39bc9e48eb3124245e459c8eed193e0c14491917519124aacc278c4d2c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3eda857d0af0146613a857d0af1246497c05d891ca15f467405190ae9e7f2c9c6f05567923a1ba4ab3529fa53e3cfa706ce0d233a0c0485781a926893836b118ded266a36f40518eb3309e24a49fe892305ea383405195a52c46245479e8f5f1daa245a706c9191f6e3834bf889209f6f37b499a8dbd27fa248c17a97e7065e3edc6e994bf12424214b178f6f2ec60b6ca798f7325a20e4aa5fcdbd1bda4cd49fe892305ea5fc449050d183523f5299ac30527b9409693d9024a62b0d24b1f557d869258faa3cc91d28f255f2ab0d56123995a36b4691cca54747345b78aa125464b1271cd0c3309d4a7e94f96411c7139c6738892aafdf52dc49552739256191ca1488b724e645f2c1cd839125546263be892aa3db47b44955583ab0624aab10d6412c413c8eb208f229b7b2374495583fac8260faa1ad6412869484e909892aa1d759048754dd9ac8237628c2d641230960f6b20983c9df7590477d4f77ac823dda72bd6411cad3ed67da892aa2f745ec49550198efa24aaab2d56512555e56bca892aa20f59048835701ae0224aa9b6d36d1255495eb2092569ee31df44955803b00624aabfdd7fb125540c63be892aa9d75904a755691ad2224aab76d6ed12555876b0e892aac1b5904b065253ac82494a80ad6412029571eae3892aab1b56344955447a88e24aaaaad6412aa94fb69f6892aa4ef49dc4955079ac8241e2815d02b1255411e823892aa08341044955043a08624aaa4cc7f1125548463be892aa397225449554ab8fd224aaa0cc7f312555d6645c892aad7323b449552b391de24aa8cfc9cd12555416b678f6cab835be4b794e71923a39c4ae054c18a3a3faaa5bd25f2c83590449456f3993e45d4b794f8b86923e2ab20d6411dc22492906d48f175d590649096411dee48344918f37122d4836490922b124938ee71d920cac83245c4929641296e248c17b9383124159067708924a96f52dc48e919d124952dea5b89272c820df4c2789190bf6530448d87030cde22dc3be95c71242448ca8288970fe2467c95996b92eb25d2c9c18925123e111421a8361232e5bb4b48912d27e25064a5591caaa0b52dc493837d1242448c48c94c1123619bcb209505309e17ec45b877d11ba4844477892529321b0c818974b2c7e247c95c9276a933530448d8919296e249cb20866f1242613c1be980523d222dc492877d24560d84ba5963f2706526448f94292302111439a91fb29563dc41d99018a96f24642fd94c112361c0c33788b70efa175c3f494b71b7a23bc47689251dc246748f486e71242462493b963ea9835304bf79315122e2494770933510ce247cb728920a66b4cd448c892121a2249c46c8917297e24742fd9331306a22dc3be89251dc21fa41b0974b2c7e4e0ca4c891f285246042228edb2dda3cbc9f891112fda55b4a55901122fd4cd64908917306a434449388b70fd251fca5f891d123217ec998877d124a3b841b0974b2c7e4e0ca4c891f285249dc8c084450e6a5fec99a90192dda49aca5593a2a0235cecc1754c1922e4cc4c1a88b70efa249477090d1124e1fa4a5f891d2bca248479b891911b217ec1b0974b2c7e4e0ca4c891f2852460422287351db65bb479791111ee252ac1d98818afdf2494bf78ee0a6634cc4490583592462484998c92524563b82773cdb71b723b9ac1cd839167224645d7891d1bc24ac455b87072b8152fe8ce8924a1a34344492519f923a19bc381919ea1a30674239837d21a252fc48b50d19c6e248aa5fd4bf233a24744908f37123243441be9123266222dc3be8ee108e648ac1b096e52c7e526448f942924ee1cd4c1a912d2dda5304808961f2dda1cd445b914129de3c54794561fac3e1fc4acd54bfa33a24744908f37123243441be9123266222dc3be8ee124560d84b72963f2932247ca1492772ff61cd489696ed202252fc74c944f2f6249ac78f54bf9dc22484b72891f0efa48ac868963f28525bb439a9277116e46041b094992986467448e8f3712320df4891933108e63ca4a5f88170b7e52ac8808fd0a023247c8ce891d228a4442868c921233a2474770922b1246434448c900527065b94b1f8445123e50a4808976124c9404680884051242106c770963f069a4e0c18184452bbe0d84a4c80a32c1e467448e922b1246434448c9005300611cc8d095c32ca6413cb3583a100925f544908ee12706577c1b094990146583c23991a12c7e0d3480884052b86594cb3580491e1a111482783a1233a24741be922b1246434448c90052dca247c20d89172c6a5754b9d942930063cbc06391df212e485c3dd94e11fa24fc49f9823101fa400cb66947b123a222c4438881110a458ca9785872b3652a43d4547ba8f619dca9785c72c3e160ca2852179246247490b911b1116221c44088850e52458c85e959b292e5722beac1c52fc655b406694e1212e5f54a1890bca207440c84b5011a7262482b0fc897113e458a80cc8672031530648c88b71d3251fca60944727e22094414961eac83467449250699d3241a2719c9170dda38caac4d46315463d5459d5621ada65882896c9230f6e44b2b29c1992ca54ba69749588a0134f8c9d8518992321edc8c49009229952c608094b0b03f5c7c965981e9edb248c64491751ed9384e493841b06fa57440918e130862413aa39d4732c813a5674a90f49dc3) (ReplayFast.packedGroup 6 0x3a0c90a85fb122d485678d8e3b1242484c97c933506060c0417b89231dc258fc051836125a639047328f0b233a2474746c91f0e6a3a3448c891722224fc42628f1f0dde1b9c90a87090ee23d643ba92830f7245f2720c92106c2249c20d827f237e43fc72091f31c0e42da732ce3b1232467448e8e650bf6245a732d19d123a38ec49092f905ee246478d8ee12836484c48f8c89186e327c6268dc91b8a57dc6648dcb1f0e54245d78e6522be106c68d9695122e49a49f88f651dbe2adc3818aa3244e5a0cbf6926729ea433c7ad98389ccb467448e8e3b12424be417b892306c2399498e9213123e3b8405192d3266a246478d90d9216a01247ea8de52132390c48b97612222380c37e87090b7e44a4ab686ef1fa621c4bb79256a29b346ca758d0aad2f398c734969712454dee9bd891aaacb245c2fd89170dd2444279fcf3f122d4be677093831241484e770974b12415b8e8c396e29c773b8471d919d123a248479b89169d23329c8c2530b923217ec9858e91242543f64948f3723e224949c180a306c243f4969968d2ff65d8437492f92e4e17ec4948fe12aca51749c58ffd10c25c8c342868f28e245349358e7ea90f521c76a504f96de4ac480451e9aada47a448b5839abd260f29f0c91f0e6a2c9c7cf89171f3a60049f08aa3009a1f6426383612e29515e73389172e764444ab69456a1b7436cc1c5257837e25f40e45751a2ea5d429fad58127e9575e48d8f072a2e575a7f2cfe524ad4dee38185d71cd2147c9bd92490d6a413a847c92506c239e47fad0af22d1432e8ba93f4aa2b0ad4a8a55c199125702906d20d21954c867ce932115453dc668595432586456668d89271a16430c8ac5665aba62464ab0891d0e0e566cb3252f9aac22474ae9891925661c2497c583b92465c9cab0891d26b6245c37495d3123217ecb46983b1cb61cd47b888670b863fd4283908f0d223ba475697aaa4fb0df41bb95a9124d54969f196f9194e549493e971f307a4b2ca8593a91eed451e20591ce9df74b1c77d56ff9916327c8484e71922e2c9c2fd8e70a9e3246c5c294f0a82b4a64a0a978caf874ddcba24f01964e245c7ce92991e0144febe0913f2f8554d648c85d72a6938ee491807708be0bdc1a28e3aab2f4a64acb8aa2ae8b582cba28baf291e5bfa976d15d2d354a7e97392eb257d39460ce8e50b0a3245c5938f9f300224648c88b3925324c24c2856b7aada086cb5b50eb9a163c8a95fd2bf21d64a7ca8592ed228d4fbea9493eea2b34b1c8ac54939dc2524c77082f708be3b9caaa53efa58e4fba8acd1591eed3c069bb9310a7df4fbc7bb52a19b760bdc22f81a92aa93bee95d8f76a53f4a7c77d92a09caf4a7c72b8f009eef4a7c7bb92ceabc357844914f8b9f162452721ce431231513ea27892aa14b17ec8524deb9bd62462a6bd4d72d195dd6bba968ca4df49bc770509ba1365a329a8d35112515a76731969c9cb3396473050c5a18a24a2be4d7c9124157ee3f695faa10758dc841892a9bb7376c48c5565aaca5a32b32d5612cc95b76ab096dc9f873f0cb935567aac2559a9f0ce6d122e4f847348e65164e3e7cac48f9cb0775a34c1d892aa45748ac770538ba7165a3297cd56125f224aabccd5612f315b1eb63968caf735ee4b465641833a5904b695347aac24d1aa00d40112415b5eb6b89209e3b3c744905761aec25a3272dce5b2d1956a6ad4968ca5234a44a9f50fda1fa4f72ae8d5d11f0a10c421d8e1a9f674f24c198fb29c5b0bd449183011c5a3c4c85793352a9e5db47168fe92b3224a2bb6c915309e24a4ac1925f2a924a9cb1190411232248448b85d706c217f425d96992eda4fc4a35951b2bb93fa649082f51fd20c046de89232a9e4cd4789904123763fd4739891f2f6a1cd49fe8b39123232247168e31215e0d848cb912d2d225e542838e4d193e45d461b891922762ce45518f271cde249c494841b164e4a64b819427255a522caf4939d123e245c1b08c4d254a589c85a93b10e06532c9ff9660a76331345b793091a3a45d464f8bb1287e4ac4b448b8327c64e6c9d88ca72f663ccca678cc92a4939ceb7289209fd33fa4b7289209fd33fa4739953d1c1a0bd4491891925e60c04aa78e2d215e4cd448f873512420d848cb961d225a5bb43dc94cb123a086c8f58917222246ac8e396e924b658247e887011df23bcaa65c9190e06496c48b4fe985ea248c48b8fe9299554f6a9e8921262a247a706c2f512463834ad2891f1e8a0bd449183012a9e38b485793351cf639cc73b89212c7e0d84ac8912d2dda496c48b4e0d922e3fa4a6552f38bfa245aa9ec92912320c046de82f51c5a42bc99a90b5099a24841b0953d232e46f449396ed22be52ac2eb94e4a99758fc490525b9242247c39a891927fe4fc44338f0b24b6532c8af92f3237d5696b728920aa7b42d495251f1a4be613a7c2cf8523e142be85783010176247417a892324be028cc2750af9e7a42bc17b80a3122a54f448c95a50176246448e90071daa245aa9ec0a31252613c75990af05ee54f40518915215e0bdc79e8e0d2b4a02ec48e90071daa245a706c0bb01464734494984f1d6642bc17b8e0d065a37b41979335123a5efc87d97e7267e2484a6291ed2fe210840268faf1c1238148f091f51eae37e4886950322161034712824724b954f6a9e891d200e)) (q (ReplayFast.packedGroup 6 0x45628a8d175193e46745d78b39156e51dcb418e9d2e2256049cd8b83244e4a44956948b2bd2550c7998b6f06c23b84a0d8d1b1236400c3498b9b2c964a3cb79971f25964afc97592e71eba2a8c06980cf01ae5c3c7ea915122b1411637486ed208a2dbc9098aa32e2e400cac0928f29624e6cbbe96f327563cccb8f8f5d25964a7a868cb2712362484b4a8f1b2d92249c8ce891d1bae2e0c55b922725222ebc59c94772d063a74b8892ad06c23b84051941b2322175c68d9697191245d464f87031c76588c4be90d1208a422476a91e9268e400c551971716de484ca58970f2ae64eacb2b8fc7250e57a47c6939b28025df47998f11018e332492b8e1f2de6049c6968f8f21d53c46b1f8ee09baf4e0c77056c9ad920df4490841b122e58d448d8dd70bae467448e93191e365a5438193351e2260248ce891d308e45cc1b0952b1c8641a485a8fe4aa575b8c9ae952b106a606a788c92112360df420d8917233a24746eb975d26323c447868f0712423c440248ee12e963c6c7e5891b215e0d849699695266a0df420d89172c6a375c8ce891d26325a5c3818e3b0e7a1ca4c0d8f1f2172588c82290032e1e3f1c78c94232e5d3c1e78395172bf53c464908ee12e963c6c7e5891b215e0d849699695266a0df420d89172c6a375c8ce891d26325a5c3818fd521a23c44b8a873d0e523c7c85c5715922e2474bae891b0bae1c0c78384bf2e2a42d47108fc91c8621cc43888350c8e1914c0d8fd11e161eb4397905d238e1dac94157159fca41a439a8ea32e2942e648d981b122e247498c90b91236606c48b85d7123a1c0c85a8e211f92390c4398871104a19149f88fd1246a42cc3b59282a1733f9485c906921be5cbab64c92127063b827e5cee11f96247a6ebc9211bae2e0cb648ab7233a5a5459c89211e363b8405183612106106c48e837d26325a5c6448c9f12361c0c71d8917281a473c7a38f192ec2172c9ff86431f8e2dbcaee90b5292e03e485c9003055a3aec3d68cc920f93d1e71d8ee112423c6c20d96c901460d84841919d2d2a2ce4b4b8ab728365a0c969837d239e247498c89172c6a3ae45d78b2716de37847a38ffb275656e48ba8c89193e51dc74e97111706489c94892ad2ae657a468e8f6d01fe51048ae8aa32a2a3712a20d5b9191245d4a208ee1193e313466496e523b53db68ce8e3b12425a5459c8f1b2d2e106cb648ab71dc2506c05183612d064b4c1be91cf123a4c6484189172c6a3ae45d78b2716de37847a391751912327ca3b8e9d2e222e0c9139291255a55ccaf493372756592c943939b2e9656e468e8c8922ea327c61b928f189a329cb6797b31eda3cccb8f95f71df5375e48f974b1dc1476e61b983c9ff73c5402194b11fa23c2c8018ffb23b61eb27a3d1751912327c5d794771d3a5c445c1922725224ab4ab995e916de2c9cbc689172322420c68e891d12361c0c78b8e6b277e1eec28f945b0f5e3d1ca4b91db189a375c6f3904f25523c2465397b31e664bb48f98f391d4537168ba8c89175e2c9c48b8de1167251dcb418e9d2e222e0c99b964b250e4e6c9139291255a55ccaf491911f1a5be465397b31e6630dc6e28c4d1eda445cc0f4eb9923619749c58eb92da94bb66e38dc3122e46445938baf123a439c1f88d0b1a5e4bb49638aa31e463d747b64dc5986e3134b6756c99242467448e96971e36246c38185272d924cd46e2968d0cba5e449b894c729f61a1c342868928e21edc8784dc5924242dc78d91752d2e322464f919d175e5a5459c8b6f20b63b8448e891b2d923714b11957d186e3e8c71d8b83164e3e7c9eb9711291657a448b980126ee4d9c664832b123e4cd42938d1d08360df498c870320fa1ebc85e8f47189a525c8ed8dd72c4e55dc85a93ab2d12384c9ff960b27365f04a1ad5432a4941f68ba8baf20b630dc7d18b83164e3e7c9eb9711291657a448b891f1a3a246c48e87bb0f6e3eb4b0595812736550c88886c10dda313455193e32a4a4a6483e9434a6cf2484b1f8ee0a98f106c1be96349b8b5a545b796f7233a246c68e892108360df4b4b8f1b170638ec5d78ee11b8a0d24a148c371992531c7338fad221e5c449b3891d1cb2246c29396a30b0e566c7678df0ad4745d46448c9f175e2ce45b7905b1f46522caf4960512362474b51841b06fa4c6438191a5122e2c9c9909213189a3fda9b3d63526cd531e8ce891d298e3ce448d852729f65a8cb6493351242106c1be8f1b0e0638ec7708fd1271e42f47a38587292e476c6eb91e92ba25084b2b8f09086210ec6fb4dc5ac7e3b827fbcff72a495b2649093831dc15a5e91589209e3724849158922ad2b2484b4a8921233a247479b8916ad2b48ac491521396de2e0c9bb8b27123a246c3818baf26223c04a0a8ed515454be64af908e9c7738ec48c92f905ee484c8ce8baf266a5a54bdc8b6f16723c6c48f9697154639bc48b8b2723224a6498496c91dc2248464f8dc51b963e1c97c82f7191246745d78e3b266a5a54bdc8b6f2dee3c6c909891f2d2e2a8c7378fb32bd24f24b88892306c2028c96987351d5243ec731891906060c047208c37189a3724afb8cc92a122474c1e8d1b083609fc85b960d21fe380c705891b11ca4deab4acee11242484c48f92f906060c04b4a8e3b12320bdc491873506c2028c9698e411e36467448e8e651e16) (q (ReplayFast.packedGroup 6 0x5b0e84c842124a6467448e96210a8a2a8c7378f3d167224648d990b723ca608c4918baf21065b0c9c68917164e4e2cbb09191282a3924b5956c3a406245a929d2532d86494c1b08ee101465a54a619099083e105471d9641270658fcb07834d2cd958867709695298638ec86a96412d860d84051841f082a4e0cb1f960f069a24d4b10949f2cde0884118804923b23c247ea8e171c22483ab61c3611dc2028cb4a81b327065b0cb1f566d926a5884b3780491e1259b47ea5253a13242dc8f2982324a65e2c84c84211232467448e870724a646ccc118923271a245c9c597610dd24d1c7e886612136198448b86e92d1a3f0c33f956f204642fcb6d509b8d02248c9c58fd1122e5a3481191c9097e191432496651f7e42fc84d88d111c2449abc5c9172407248c6448d1b22be10849018b6f20b6467448e8c9f175e5e2c48c85fb0e0e3d948c396f7273e4c9cbd488e5272e3d0abc5d7112c0e2c9c7cf9801123224742fd87071eca461c5d794f1264e5ea447293971e85581e8ba96072ae657a46859175199254a48ac95432736313489b520396722dbcb7b8919233a24743839175193e5a545d78ee1271a102cb49970708ba247c61b8917164e50ac8c891871eca3e7cbe0946326ba4f249018c4d1f665c446648aa32c4e57a494c978b25624e6ca1a56db897e5b6a950d823124656a448b5253833a5a52c11d69505ee608c1c4845f24a5608ec118db72541608ec118ee0ad2b5a54491922b12415a56b4a8919233a24744908f37122d407680e8916ad2b46745d79695167238ec5c1979116de248448d96c911ca249c5938f9f27ae5c44b7b8917300260cc9bb93930d2a2e6cb059573193e5a5c644956f06fa51dc84896231f2e342c78d917527364b0c81c90fb20f24cd468e8c4d2bca45e48b98c39258646745d78917164e3e7cc0093772c164cd46449175123a5ef45518fb12c965bf478e977d199237628b9cc4d19124f8cb7c977d19925492af2cd0b122e46445938c8922ea2ebc48e891f186e5ef49f18aa32532413cbbe8cc91bb14e4e8ce8baf2d2a2ce471d8b832f222dbc490891b2d9223944938b271f3e4f5cb8896f7122e6004c1993932bca0df448e841b2632347446988e32d2e322478d9175193e1c0c90995732bd245cc74785cb0c863af4a3b8c4d211234bc9cd8ec10d5a3d4c8e48aa30dde3ec4b258f1d194e5df48c28f331a164b1c97b8f77123e30dc95d907f2a0a5c7a8b9ccc91e3645d464f8b8312425a54b4b96c912362394bc88b6f233a2ebc59c8e3b164e3e7c9eb9711122e6004909947727363224b7b98332ae657a468e954322e63c6c8ba96971912327c8ce8baf2d2a2ce471d8b832f222dbc490891b2d9223944938b271f3e4f5cb8896f7122e6004c1992132ae657a4ab7837d28ee4e6caa18f33272641e499a8d1d11c624743818735298e2484b728ee0a98f531c6ec8d0b2a160e8c963965b1eee422495d971f2de65be46308c632c0a5224adc87731dfa3f447539283243545ce48f8c3922f23134a9254c7986e31349f1547799124a1abc8c92112365b24472892706fa467448e841b26325a5c78d8ee12f2251dc8b49335215e531c969938b1196426aa3bc36112413ae648d865d0e06245c9a38f3d2f225a3484192d31d715b2648b96c92d2e3c6cb4a892128ee246c49385d7233a24742fd917320ca42fc39e87eb0f76490a832c91b0bae467448e85fb22e61c0c770906509a24ffc1b092f91cf258dca148ea326b951de8ce96c9124e246c2eb8d1b2d2e322478d91752d2a327c5c18e3b175e2adcb4194771d3a5c446eb928106ee49f46858b6f164e430ca9b93371bc231347d98fad226e4d5cbe4964b1d21375e4908ee11bae246c49096951e365b24493919d123a2e0c55b922725222ebc59c94772d063a74b8892ad06c23b84051941b2322346cb4b8c8922ea327c3818e3b164e4344664974b186e522caf4940d0d7e4112a06cf1b22ea5a5c6448c9f17062adc9139291233a2ebcb4a94772d063a74b8892ad12423b84868974b186e522caf4963f19922c9ca06836101464b4c841891d0bf65b24493975d1236175c68d8703189a589cb44939b2a863f2432186471fa2491485a8e751eea4b6c2a9972b019e156c07c921d20061ca4aeb52459e865c8c75c8b6f1bc2549475195b89f933f249228e752e4644048518f75098e4b326ebd6e5123d3a469cd8f1d1d2143468688b271e362484770891b2d2a5b24493919d123a375c5c18ab7244e4a445d78b3928ee5a0c74e9711255a46442eb8d1b2d2e32248ba8c9f0e0638ec664974b2c7e30dca4595e92f321ba4376933922ea327c5c18ab7244e4a448ce8baf28ee3a74b8892ad1dc25d2c61b948b2bd2332459383610146506c8c8891d12361c0c3609044a6732dbc551971726724cdc6f0928f2b02454465396f327364934bd9971f1e664b2c95f93ab25d6370c9738c4d26595e6678d91752d2e322464f8b83156e489c948919d175e5a5459c94772d063a74b8892ad12423b84ba58c37291657a4b1f8cc921a22c9c48d96c9124e24746eb85fb2322175c68d87031c765e6485d8b6f266e3784ac0939b2a863ccc8a8924d275652cc6269524a7572dbc770941b156e346c8ba8c9f233a2ebc9d596572c964a3cb79971f25964afc97592e71eba2a8c06980d722fe) (ReplayFast.packedGroup 6 0x518c898891d266a608c9238707230e503c5b793c92e2260cc78595972ae657a466493cd08ba342ca9492872736550c7c796f3189a3c727c7cf8f2d29399ea61963f2e96247c4338e671d5243ec46595509d53248c39a9429122e608c923919d123a3b848be912d1d5246047e8956522223cbc736956d24ad4f369c182f712464674be38919122e247499a9823248e1c1c8c3940f1e16148cb4a94931dc24f3472d81ef1cd239ac3dd85012dc615f490f4f0ba33a2ebc5938f9f2f8e2ce448c89172322518c898891d27064cd417b9823248e1c1c8c3940f16de4f24b889833124645d464494931992327cb4a8e3b1dc23c2c7348f17189a3d6caf4973927060bdc49193351e161eec77090fb22fa58fab9cd3cd03d207bcb9c8aa325324ac489b939b2a863cccb03901526525334b8e96fd227e3e3ab03d38305ee248c64f919d175e2c9c7cf97c71672246448b919128c644c45b793c92e22322495896952c1a500cb034f0ba33a24749c1933505ee245cc1192472f8e24643839187281e2dbc6448923164e3e7c59c919128c6524cb4a8baf1dc24c74785845d2d264f34736935c9e17396c87d84331e16376c72185bf2e46547a785d13127925c4464f935d1e16426474c947eaa3f1344a8f4e5ba33a2ebc5938f9f2f8e2ce448c89172322518c898891d27064cd417b9823248e1c1c8c3940f16de4f24b8896951912248ca498c9f1dc258349e68e6d21324d72a07c923281e5ee472d5383a7063b8272dc9171cb64c8ca6b5493ad2a0674a498923305e56a4c17968d2d2a0674a4989233046380c79697c71232491c71d919d123a3b841bb9693307e5c1c09383011faa245cbb093451baa1ba4aec8ffd0c921914b60935d27b65b1ca6087e52dbd56a6ad48916ad830d84b60582f9dc24e0cb4a982f2502590474c97c716722dbc82d819d2926322449198231c063cb448c8c9f248e38ec8ce8baf123a3b8499a83011faa4d1448b8b271e1a3744b0791911f3e4c8ca3196292e22565cb03845d202a3c94a1583b3076a201c401935108e25b1471989352fc64eec797980aab2f3e7ca318baf123a53c4acb92b0a133416cb4988e529e2581ac17d7c716722dbcb7b9695033a524c4918f2d123246745d7982f2132245c593969311ca46447cf939f28c65c44a7890c306fa448c4139118a187416cb4a819d292632244918c9f233a2ebcb035099a13255b486197c716722dbcb7b9695033a524c49191751912608c7018919193e38ec8ce8baf123a3b8499a83011faa4d1448b8b2723221bb47cf9463154660cc9e492992e224ac4ab995e9216e3cb4b4a960d29d606f47a091fea16f346c85b91451db60ddca1583b31ca24fec78a94c320a650748e74edbad2a0674a4989231912327c8ce8baf16de5f1c59c96f7164e3e7c48c89172322518c9e4971115464a64958905b2c0d4266b4a819d2926248c7968ee121325834a7589171e825b9448f5099a1320c04c175099b046380c7709345305e5a540ce94931246608c7018f2d2f8e24649238e3b233a247477093351faa245c6e8909908ba50ac1d983b52d8a3b6caec91110c9219143218f170f763c24a6187072dc653043f29036a13346745d78b6f2f8e2ce4b7b9823164e3e7c48c89172322518c9e4971120b65a540ce9493124632247968c9f248e42647a48aa325324ac4b035053924645d46448cc9193e3b849ed8c4d20a630dcc1e50b788ba42da84ccee12dca247a85bc9172d2a0674a4989231e5a3b847a096e5123d60be9c18ee0af8f5a548ce891d2f8e248c0ce94929cdb39b42df982eb047608c49390b71241608ec1189232132467448e89211e6e245a84cc919122e248484c969524de4264940982312460ddcb65919d123a17ec6f29695033a0e2c7708389268a38ec786941f21aa49f487d96e112461cd443397932b623efc85956e1adc2247a93ed6951c7642641c58ee107124d14a0f90d51e1a4a04c11892306ee5b2c8ce8baf24fa2dbc59c96f7164e3e7cc0093c92e2260cc48e85fb232237940ce90c306fa346c68591751912327c8838f4d2ade5b8448f8c370e6a219cbc98edb29165cec71995e915464a64958958127364b0c96395e10ef61dfc66490a52a863c8aaf0d5e124f645a2859d0b323f63aa4a2b8fd09e472e146268f23209e5bca6f2d0991dc2608c4918de51d06467480e891c9d07246474196951c7642641c58ee107124d146f28921283e4354c11892306ee1cd47868433086e4cd40ce9281233a247495d96f13046248c84c83772b52245ab78cf4d122e5bc44338f612e7643c478b83611c1e4b4c472945b20da4532741c91f2dc224828a6c73d21494aee8ce891d0bf6245a84cd09912413e3e8618f8f1eee4aec7f7914d2e3d399e48f87352852398c7338e831d19426684c9621213242dc8f298232d2a480c84c92532d8642dc68d91e53046245c2108b39233a24742a28aa31e4e509c737854f12321c1c6648f3d22be248c8ba8c89193e2ebc8c885fb2b52102c61b8b271f465054b8197112ae64fd4ac0939b2a865d9c1638c4d18c25492bb3c9231bb65d9c7e8968d21064b4cbba96d10e523fc4b325203833a480c48b56c3ad2a067484c90b723ca608cb1096c324f6392484c9621084224648d998231246467448e92a1271a5a4cb83938b2ec24f6a724d203122d)))) (q (q (ReplayFast.packedGroup 6 0x3d6c59d89291232588c59392992e3a403c7c992ad2ae605949ca92b71bd6342c6648d1b1d6645e471c9684a6e7552496c91cd16de48b48cf891d291e2a847ad8b3b12362c9c94c971d219250f4b058c4d2df937ae916891b1eb6246411a892902ca37ac9b955499242613caa4902b124537fec278eb31bfe572cb8f502b9eb648b448d89291d665f34781cf0327653d6e48a8f5b2056245a7adcf5b12415a56b4a930aa1fb5a5487e4fe1ad2a3f82939d69524e547c6b4a91f0afdf5a54bf754b7ad2a52dc49550dbad2a436a738d6951ce160eeb4a983aa3135a548c45583ad2a560aa37d69528dd36f6b4a8dbc9c335a5470c5685ad2a5a1275bd6951d6d37feb4a8dfea99f5a54a67544fad2a513ac21d695308545eeb4a917a9c575a54715503bad2a40ea92fd69524bd4066b4a9018ae035a54b80536dad2a4db2c01d695300559a6b4a9668a8bf5a54a2f51b9ad2a46e284ad69521295feeb4a97faaabf5a54aaf54e3ad2a538aaacd6952ab224aa818d69520615bb6b4a96ecab8f5a54ae355f9ad2a57e2aa4d6952a915246b4a949112554f76b4a93dca7fb5a549fe5277ad2a49da879d69521e540aeb4a902aa08f5a548235043ad2a410aa4cd69529315c9eb4a9726a4235a5490851cbad2a472a803d695200d54e6b4a9538a9575a54a555419ad2a5062aa7d6952a9d5d66b4a9758a3775a548dd56b9ad2a5ae2959d6952565467eb4a919ea6b75a549ad4f5bab9e2494b4a8923189a4734951922d273e50f448d90c92fa647c45d8960b2f5a2dbc7c992ad1eb63acc490917922ea322489b92bd1252613c48a95392b06553c0cb94ab1c725d24b258f1d20de245cb5881651f3258c4a2592d51a164c94961971b25d23324a6f97811fde395c8848c9f2c8e4bbab58d695245a248c8f88bb1239a246c86497492c96245c951939f287a5f4c6268c892c1644dc78e906f2f5a2dbc7c992ad1eb63acc490917922ea4af4494984f122a54e4ac1954f032e52ac05d83612d6208dcb4c924702de4754c25969d2d1e568c7aa8fdf27e23c64a0e8e6d0b9a5fe4b8d946b25d25924799916720f65b9c8a7507bad2a24a48e6984f29563f8483d95f50086463c1ce839720c55d269168b85239a24a45509748a45b2484916891d2cea245c99a9695122a4e142a189251d66149cc278fe10686248caa490410b0e563299ad22d123a43dc4905385ad2a24948579385266a24a491689211d66149cc2794ab1fc224548c383432852248cb4e95832a9e5524b118feb215255b4b5795a32d36173ca0e85bf2d964c349e2942522d64cec9185187a45a247487b89209fd75a544948925215e48b4c278eb30686248c29393351fd6553c48a958328525a749c2891d1fc2491c0b2918729da2464ad1969b137e21ccada88711eaa219481054eda9da613a9c2c929245a24747a2870f270a41d28b5d695309e3f8448e916b122a3d547a989191d8a5804924522dad2a2484759892523e2248c1a1922d215e39e2916d69512423acc8f88923124a0d0c1b0922ca2d7588c0cb916aa87b249448b9695287a47345b7892915422c9c7ce9377170a59e4a47930925322ce4953958523e2248ab3cd695287a2adc8e68b6f15422c9c7ce9377170a149c4948eb3309e245448e902b23e224644919473068659e485790251fc55616b4a8ab712523acc1a180bb28e656147da93eca87b47345b78aa1287a5a54b318929124a51648e68b6f309e52ac7f08915159a2b2c9b294fd263a53948099377170624841b08917164e4644984978d167251cc120817d20aa4a94ba654e5acc647345b78aa129ca2e14be29376a87b2c9ca1e501395425f12a72d695309e24549b28acd159653f498e89291d662494a558fe10bae24841b0959f29ca404cb1d8917288e248cc07d57b215e424aa72d695309e24549b28acd159653f498e94ab1fc224a475994e5108a3a8439d97eaacc747345b78b3b2cc551668e68b6f15422454a2c980ead2b5a5449256639542245c59392992cc55706ae08922a62f327c98b5167923e24848b38ea122b145b68b696feaf872dbc48d8b8521925f0a7cad41b156e3e548b095ab16514c5e98b8fcd27355c7eb8f92cb285e3ddac20d801164e3e7ab41d68330823e42a98c09f2a614c465b7937726224022b4ad69512513c065938f9d122e4a647809177aba645dc48c960b23224b02780cb6f1e015a5649096952706249c1be84731c764cd483c4e3bad2a38ec8ce917d1e2a4354c119383124e11cc1be90792c22246448b841b2ff2583487d8e37124606749238ee101460d84731974b123d398e731873525a647eca2b519da706249c1be969508e6106cc119079122e5fe4b0889192c1a43ec71b8923248e38ec8ce891d1dc23c64ac38f7f2dd255b48c180a31f8e47f47c592012852247c39a91faa2fb5a549c1892708e60df471b89231fa23b84b4a9383124e583487d917d2c7d4e0e9c182f712464cd448b94932f8e2464c1192472d2a38ec8ce891d1dc2399c9c182f712464cd448b94932f8e2464c1192472d2a46745d7891d1dc21c1c8c3940f16de4324785854d279a10cca31964b1f622e1447293010cda49d49ae8f2f2d6e39b492b4fb1924624647d88aa301460d84b4c850521b9518e9c182f71912248c8ba8c9f233a2ebc5938f9f2f8e2ce448c89172322) (ReplayFast.packedGroup 6 0x2dbcb7b8919186e3a2448d8dbd17064ff44938d1d25ae491c0b68b2729a63e7c644917b30024ddc74e96751d12246c6de984310ce1cd4aa7908f2ff61c0cafc86c726d24ae2b3acbb11f665c44b1396892196583ec27908f0142246c664960f2cea43dc716834d2ea255a4aa1822d047a447c75b5545b09e423c0508925123e0d84c2692d31e1a246caa290072fde249c1b9984f1d12553c39a91fb276d5516c27908f0142249448f8361309a4b4c786891712323a2410d891b1b7a36eca699545309e423c78695610436463c0d1806f23295516aa787352dda47ec9db96232cee4de4aa291cb21e63aba8e5cdbd239640a4c029535124d5516c27821b2ac20ecc1d681c0a76f613c744908f0436558448d8dbd27fa249cc0283b307620eb40e093b71c5a5512a67cf33299d3c36c278f0d211e05bc490804926aa032cb1f4f0db09e423c0b78db91e1a36d4c2680a10436246c7f6891912422494a3c8361202e4d34a37908f02de249c48d8db51d1236f472f955325ad51be744891b1b7a553ca37941923753fb684789211fda245a9a6d84f269a411c8019530a8f3613cb11900728f16136491908f309a24826ddd84f1b7636fc0d094789d132494744918912453a26847984f015e3a22847c917123a423c491892912423cdc59c89191daa2adcb4192911236401c5d78b83242639c48bb5291b09e4a4484789232a9e246c48e90071b7a249476a92112376526494098432d724ff468e89272bf22ebc55b9227164e3e44761983b16de60cc74e97112ae624a46448cc9170624846268f3722465b94b1f913712322ce448f8c372b22460486591910e0639c439a96ed26d2413cadc92731c325b3ca5e9716a523613c494908f1912248c5c18ed5156e489c948891d19922ebc4908c4d2d063cdc7618e9d12322ce4b8892ad232255cc89b90cb21fa5c9c68e96e5186e39c4827906f2a863cccb79971eae4f423c491891d1236401c6de921127f943f64918f371232246c4928361200e484487e891b200e248cb938dbd28ba3cdc48c85fb124a249c20d96351d71423ec27892512420d14b1f4ed5b09e3b544908925068a58fa76ad84f124a246c4908ed5186e0d248474ed592463b545518ff516723c9c48e9695175e246c48c85fb1b7a401cae395bf2ace2dbc7d98c89189a3a74b888b83124240c49fe8f01226e432c7388d1d19924c4483795431e665bcca6755bf8a9e1534a374ff5923a24a44918f3712413b5648e891b12521c1480385451daa24647fa89231e6e24827fad84f1236249449083611fea424a74ac927123604ec74a95beaaaf555cc27520d964e4834a7a584f9242613c494980f12365f344928919254e47c44918f031d65603e49283611252613c48c92a723e2248cc078eb2b09f24a47598925309e24749b991cd254e2484ae7892316de4a8c5d88aa11cde60cc9e49711156e3cfcab98c89189a44dc86590551d422454b8095832fd6538c78e906f1992550c79996fd22f257046ff584fb09e47c449189251d6624841b0957ab09f47c4491905512523acc492984f29563f8448a93dd05f20bd449092711d42106c1b089170dda17ecb34892512420d84494841b1d663a8493891f112460bd4c27919f291a4ecc8628f51215e382c7038f4521ae58ac1e480e9237959a6c2196692c46246c86a94d121fe24a475989251242573c82a8ea124e2246c86a83610836613c6db814129220f248de931321255346c2783c929a14c4e07680e9262541567598925239a2dbc9518aa1124231348bc836120aa525c48e8baf23e2248c64592331cde4f247d997112bde3324849957b215e53c4b7e97ad226e4c5c92c8f70abdf525c48e89211d6624948f8892304d224a4205834306c2613ca558fe1122a55ec9ee90952bde54ea919d497124a2484494984f29563f84919891d23e2248c48a9659122e247437685fb2085525ea4b8921124a0d84b6b91f1280e248ab6bcc4d239a2dbc9518aa11cde4f245d8971126e62adc4908f3f2f5a3acc8bc8fb320aa5bf492c96d7124a02ec1b0909319123c748378cc92a863ccc490892506c202ec8498eb322f257046ff5055924a4dcc4908361156e4734c278aa1122a4154425884d22663cd4a47949716725de48f8940712455de65d88b272ef13cd6c279055109624544269133124a248449494ab1fc23cd48c889169e6b3cd459c9233122e24748f88923122a1bb42fd965920853cd648e91f112462ebc4929373156e47345b78aa1122a3cd4bbc971d1652401c38186ed0bf63d44a465497924224a47f68916a0ab24844948eb3124a47345b7984f29563f845509055292e1cec39e9473167245b4492892926e6613ca398b390e76248455b94ab1fc247345508915291e46fca0e959f2266175c48d8b85210146fe49289291d66613ca39873b292e24841b08915237e0b6cbf594e3176247c4a038922a2db2ebc8b6948728c244ec78b93bf1f5e592cade9437222a567a8b6d84f0e76525c49089291d6652ac8b68914a90f2ebc48e9373156e47345b78aa1122a3cd4bbc971d1652571c8038703290d538ea478b3926e62adc8e68aa1164e5de28b6d7eb22660b6ca0e95bca4b349648b653739242613c9b994e32056248a9b9c92126e64734951922d273e50f448d90c92fa6552496c960b16de467c48e948f1542)) (q (ReplayFast.packedGroup 5 0x4a1cba8917525564ab4ab98c9f2bd2550c7998d1d2e3e5bcc48b8f3723222ce493c928f2dca30da906d60b241a55845d74dc7924a613c78694b71b7a248c49493df15463e546448d1d156e489c9048ec32556530c6e394612bee5c0cb848db51b72555c5938baf2e22605c956957329f2613c786956f1e1a2494c278cc91b7a248c6448ab7244e4f7c55192091d8624a47ca94612e065c246dc8db52aae2ebcb8892ab255a52dc49391c3164e605cab990c9122e3cdc59c9097170a4a1c865941b1f4217ec78c901908363474b5c92b3272258fcb729273186e5fb49478b6f1eb955be4948dbd12464f7c55194612e122c9c6dc8db52aae2ebcc0b8ab7244e48247618f952e065c4480c956f2abe610aa7cd4f91a164fba7aecf5d1c31425e786984f124a0d8405197090092425c6e394b7124e24a4a4294c321163ca48a5834d2c7d5c26786984f124a07a478c8dbd1246553ca5b8927203224a48e1841b06c2028cb849033272258fcb7293191c5a49dc48f90f51cc63f42b84cf0d309e249455b922727be2a8c9048ec3125236f44918f9528c25c0ca618dc72bee52dc49390192386322468e92ab06c2028cb8492ad2d1a5f0c74a9573033252d49f7984d30093a56c278f0d124a52dc4938dbd12464064aa789291d2a55bc84a8ab7244e4f7c55192091d864aac7ca94612e065c2495694c31b8e57dc8e18c891a3a5f0cab993ef1a16439c4018127101a245cae29303050240148e48f0521ea60141d69756ad1b2494491954f2d1a5ee4969912d2ac9610e4928f0d309e4f7c5518ab728c224a4a5b89271b7a248c80c94c31b8e57dc6448d1d244e482476192ab1f2a5c0c956957327de106cc2196232fca61348e757e5b09e3c3455b922727be2a8c9048ec3255624a46de89231f2a5184b8192ad2ae63224a5b8d1d2fca342c9f74dbd924a613c1b080a3212552dec2789250146497c491836121253bdeab997caa7bf4f7c4918925309e0d14b1f53df924a613c051892923864064aa7948d2dca5ef448f53efa50e4fbabe5d58127df3324865975127dd3a26492984f068a58fa847c329276961361d68d0a9e1b24a4c278f0d2dca2482786d84f1e1a613484789251d125f2c9ef8ef69d133a2449053dfa11e4f7ca5b89269d132494786984d1d12246c6de95452a9e46ecc278917123e219c39a954f1a16313484780a106c24b4cab08b6f2dee246461b8e8904362e0c48d9623200e59dcc209379176236ec9bb8e9d1f665c44a69962719125bb4b448cc921965d448968f712c1e347478f944ea37746ec940984f309a3c344928917123e55146858c4d211e02841b092d32ac2) (q (ReplayFast.packedGroup 4 0x44445b7913128061b1c9e490db255e3bdaae9d4b72ba62464494975926b6558496f91b920764a04a4c9419124e5b7420d939c9d13613c78689291d12248ca9c954f24be249c20d837323864014c0291472c7e0ecc1d6891f2b22245c39a96ed225a47ecad09110a96f2494786984f125252dc6e3837f27be2a8c9048ab7244e3b0ca0d8b6f279243246de8d0b25024aac05195f31f2a553c92f95391c565f0c9b68d1d170a4ddcbe992ad2ae64fbcc2789251e1a0d84a618d2d2bee0edc0f580ff00fe4774b8790f4a7df4fbca468c88abe72494c2783610146424c4914dc7924a613c1b080a3124e497c8498922a8372494c278dbd01465234c1d4dbd924a613c1b080a31252424c49194b706e6497c49354b7924a3c34c2794b7124e36f449189292386322420d90c9156e489c9ef8aa324123b0c95583610146506c6e395f3170a1c0c48b8b271e6e17ec8c892952dca2ce461b9285255e5f4ca45920d2b02432cbe093ff216a440abe0d84f1992248cb72891f186e322468e97c1189a4f8cb7c906f2de6550ca6755f39e1a613c9ef8aa3125236f44918f952192506c55b95f3221e582cba28baf2ac22dba887cb2719923c34492984f1b7a248ca5b90c9156e489c9ef8aa324123b0c887941b125257ccbe98c8906c2028c8e190192d1a) (ReplayFast.packedGroup 3 0x9211e1a613ca1f89251e1a613ca5b836112523cdc84989169e6f24640268241122e3cdc491963d05f20bd49ee97e72ab251cc85e908f295d424e492984f06c2028c8498f0d164e3e7ca4695d316de4b1495590c91252248ca9c8f3728be60045c290d326ee5f4c95689251e1a613c491925f1a3a5234a9c945f2a9e3224ae98b6f1d12342cb1f96e52b2249dc48f8c372dda1ef4bde948b276a2a8cbb598512f955236786984f124a3a24685892901465234b1f96e53006248c644959124ee247c61b954f24be5bb489687bd124e34749da976b122e17ec79b886716722c9cc1d8e4d27c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x42004804000000000000000000004000000004004000020100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x42004804000000000000000000004000000004004000020100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x42004804000000000000000000004000000004004000020100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 74, 86, 122, 206, 215, 218, 229, 234] 0x42004804000000000000000000004000000004004000020100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

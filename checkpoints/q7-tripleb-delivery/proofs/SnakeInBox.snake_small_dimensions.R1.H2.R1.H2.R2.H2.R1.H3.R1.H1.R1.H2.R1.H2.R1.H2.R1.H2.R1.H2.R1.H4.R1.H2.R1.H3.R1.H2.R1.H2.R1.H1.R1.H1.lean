import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718a3)) (.fork (leaf 0xe619c31823) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x11f80e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2102202402803004)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12781e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2744a81d) (leaf 0x63e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1358ba)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1328b4)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043f871) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xeddd4254)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb4d62234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x139842)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf21a433849) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x121892)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1341680d)) (.fork (leaf 0x16625c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1025fd3f8)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe6dc638a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8c5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10a16f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdc5b124a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xba15426845)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10d613424)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19623445883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf55e3258)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbdd742e6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13b8c6)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da394628a5)) (.fork (leaf 0xde19c23827) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x120810)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14620c11803)) (.fork (leaf 0x14224447889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xff5f73ec)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe45c124e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11562326a)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd85a9248)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ae0e264)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb8d6a236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13a8c4)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 2 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa25449815) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1318b2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e434839) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe9dcc252)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11c63126e)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61d439833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdf5b724c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb215c2a853)) (.fork (leaf 0x17627c4d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110619268)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x5702e)) (.fork (leaf 0x13a2344580d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf95eb25a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11e80c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12be50278)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xde1a433847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xc758723e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4780f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfe5f525e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d439855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe2dbe37a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de33c5788f)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11462126a)) (leaf 0x3a43686b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21bc3384f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd65a5348)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0x109e0c264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x18622c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b826)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb6d66234)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12263d272)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 28 5 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xced96242)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1035ff3fc)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11a62d26e)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021c437831) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdd5b324a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xa213c2684b)) (.fork (leaf 0x13e2744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10e615428)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7)) (.fork (leaf 0x19626c45883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf75e725a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbfd782ee)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x129e4c276)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 23 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xcad8e240)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x130830)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe5dc4250)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3ac578ab)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x116e2626c)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23b4758e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1722d41c835)) (.fork (leaf 0x1422644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10c611266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19226444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12c8a8)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbbd702de)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x125e44274)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd2d9e33a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2744a815) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x106605262)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1478de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12a824)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e635270)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe05b924c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2844e88d) (leaf 0x2b9))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11161b268)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x6a054)) (.fork (leaf 0x19e2444788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc357f2fc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12de54278)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde1a433863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xc658523e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2402803004003004)) (.fork (leaf 0x19e2bc4788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12f82e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x17e2bc4f88f)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x113e2026a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac6586b)) (.fork (leaf 0xe21bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd5da4246)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10960b264)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x12622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee5d53a8)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5d64234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12163b272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a472869)) (.fork (leaf 0x1d21a433849) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcdd94242)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x102dfe3fa)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe75c738c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac678cb)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021c43786d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xdcdb224a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xde19c27847)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10de14426)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d88a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x128e4a276)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc9d8c240)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xffdf83ee)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x128820)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da394568a5)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13683c)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd95ab248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x133836)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19224444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb9d6c236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x125643274)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1d61ac2582b) (leaf 0x140850))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd1d9c244)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2744c895) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04262)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeadce252)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1388c0)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1e61cc31853) (leaf 0x144681286))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdfdb824c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2844e895) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110e1a268)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6604c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba14426845) (leaf 0xfadee25c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xc2d7e23c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12ce52278)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 35 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3a4728a5)) (.fork (leaf 0xde19c31827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xc7d8830e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4780f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfedf63ea)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e634c59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe35bf37c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17e2dc4f897)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x114e2226a)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x1418d2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x124898)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10a60d264)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x18624c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf05d9256)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb7d68236)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12363f272)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239464869)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122814)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x103e003fe)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b62f26e)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021c434831) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12689c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1348b8)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x4e01c)) (.fork (leaf 0x13a2444688b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf85e925a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xc0d7a2f2)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13c848)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 4 6 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xcbd9031e)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x340580a012223846010) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x101dfc260)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe65c5388)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11762744c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de1bc3382f) (leaf 0x142854))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdbdb024a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10ce12422)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x110a1f)) (.fork (leaf 0x11e23445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf45e1258)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbcd722e2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x126e46274)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x123896)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x107607262)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xecdd2254)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11f637270)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e440879)) (.fork (leaf 0x17a2844e81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x111e1c268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x73066)) (.fork (leaf 0x19e27c4888f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfbdf03de)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xc4581300)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13d8ca)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1c61cc33863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x11f88e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x610a212422843084)) (.fork (leaf 0x19e27c4788b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x146685286))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12789e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x17a2b44e88d)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11361f26a)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c17827)) (.fork (leaf 0x16e27c4b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x108e0a264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2022043c861) (leaf 0x148860))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee5d5254)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5563234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1398c2)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d21e434867) (leaf 0x13666527e))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xcd593242)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe260)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe75c7250)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c678c7)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x118e2a26c)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10c16f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdc5b1360)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22e44c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x10de14266)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13623c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11d80a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x128649276)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 26 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x120890)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18620c21803)) (.fork (leaf 0x1a224447889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xffdf825e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe45c1380)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17e2ec4f89b)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x115623444)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd8daa248)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ae0e41a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15224444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf1ddc256)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb956b236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x124e42274)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd159b244)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x151872))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105603262)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e42c839) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea5cd252)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb155b2b4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x138840)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x114a27)) (.fork (leaf 0x1e61dc39853) (leaf 0x1438d6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdf5b736c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110619430)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5b036)) (.fork (leaf 0x15a2744888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda13425845) (leaf 0x12e8ac)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11e88c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12c651278)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde19c31847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xc758730c)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4780f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xfedf625e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe35bf24e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x114621440)) (leaf 0x1141d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x141852))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x124818)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4b817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x109e0c416)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14624c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12b8a6)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x122e3e272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 28 5 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0x1d61b435863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcf597242)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba1540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e00260)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021c436869) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12681c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xba16c2684b)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x134838)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf7de825a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc05792f0)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a64d276)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xcb58f240)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19222424809)) (.fork (leaf 0x1a22c448889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1308b0)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee1cc33857) (leaf 0x1458da))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe65c5250)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f63ac5d8ab)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdb5af24a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644a889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ce12266)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1922a444809) (leaf 0x14a864))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf3de0258)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbc5712e0)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x126645274)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123816)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x106e06262)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12a8a4)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb355f2bc)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11ee36270)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c440871)) (.fork (leaf 0x1422744681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11161b434)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x72064)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xfbdf025c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xc3d802fe)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13d84a)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac71863)) (.fork (leaf 0xd219c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xc6d8623e)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x640a813024043084)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12f8ae)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21d439835) (leaf 0x144858))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe2dbe24e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be33c4f88f)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x113e2043e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc3582f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd5da4346)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x153876))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10960b414)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1101f7)) (.fork (leaf 0x14622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeedd63aa)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6565234)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121e3c272)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d21a433829) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xce595242)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde13c1780f)) (.fork (leaf 0x1a626c49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff260)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe7dc8250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1378be)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021c437851) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb2362)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xee19c2b847)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10e615266)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x85)) (.fork (leaf 0x15626c45883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbf57723a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12964b276)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xca58d240)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1005f93f0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1288a0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x17e2dc578a7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1368bc)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd9dac248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b22644b889) (leaf 0x15587a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1338b6)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15226444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba56d236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x125643484)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc214426849) (leaf 0x105e04406)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021f43a83d) (leaf 0x14785e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xeb5cf252)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb255d2b8)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11de34270)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1e61cc31833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdfdb836e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x1422744a81d) (leaf 0x2b7))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x110e1a432)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x6704e)) (.fork (leaf 0x10f18d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xc357f23c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12d653278)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xee1bc33847) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xc8589310)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12620c09803)) (.fork (leaf 0x12223c46889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xff5f725e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d439835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe3dc037e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4f897)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x114e22442)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd7da8248)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x114197) (leaf 0x154878))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10a60d418)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023e4748b9)) (.fork (leaf 0x18628c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb8569236)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a844)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239454869)) (.fork (leaf 0x1d61bc35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x122894)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x131832)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43a839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc758e3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11be3026e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61d439863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdedb624c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10fe18268)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x4f01e)) (.fork (leaf 0x15a2744688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf8dea25a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xc157b2f4)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13c8c8)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d21c434867) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x121812)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x16625449883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd260)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe6dc6250)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x117e2826c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdbdb035e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x20230440841)) (.fork (leaf 0x1722844c889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10d613266)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf4de2258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13b846)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21b42682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152874))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10760740c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xed5d3254)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4561234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11fe38270)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc79873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe0dba372)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x111e1c436)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x79072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xc4d82302)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12f65727a)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d466b88d809e133c245e64f4f9e122f2a7a6cf0917913d2e7848bc69e933c245e24efb9df62b8a7a3cefb15c13d1677d8ade9e873bec56e4f419df62b6a772cee515a93cfe7728ad29e7b3b945684f3b9dca2b3a79ccee515993ba67748ab69e6f3ba455a4f359dd22aca799cee915613cc67748aae9e5f3bf45534eeb9dd62952796ceeb14a53cae7758a509e533bac5274ef79dee28d2778cef114493c9e7788a229de73bcc50b4ee79de62852771ca071dc63b9c4fc4f259dc627d2791c8eb0bd93c86475854c9e3f239c27a4f1d91d2016278dc72711f53c6645685370d093c5e3c183dd07553c561dd83ac9e2723c432189890c813c461ae8eb89e1f23dc2278f0d85720c7a785c5bb0b7a242a6e5cdcb1d713c265e08ec717853c1e0cf88f09e0b23bc0728da101d13c0e03c80729e03200c4028eba9dbb28b45178edf8a72022447c4eed8a96027c4794ee995563b145564ee595922b2c770cee10bd623cc09488fc9dc323c409388fc9ddf2ae449f8aba9deb2b940a68ae69df72b5c7668ad89dff2a5c54a8a6b127229b277eca591dfa3be47758a911dfe291452a8a651dfa3bac77b8a911dfe2a4c53c8a7b14d629b45308a531df6290a77fca83150228ec49a8a3c9dfb3bf477f8eeb14ae3be45248ef514723bc45158eef1dc23b947748eed1dbe3b746bf8d7d13753b7676e89c89dbf3b7c4eb4eed9dda2782774cee913dd3b9677289fe9dc33b845074eef9dde287277fca5914d13bf67758ef91dee29f453f8a6b14da29645328a55148e3bee51a8a2d125a28ba771cee313c63b044f24ee39dc6279a775ca4b1d96293277ccef71dea28da77bcef71df23bac7738ee31412282c50189f713f227cc4f38e3913c93be67798a189def3bc45134ef59dea3bcc7778a1a9deb3bc45144ef394223b245094ef1943e3b0c5104eef9dc23bac5064ee19dca3b844fe4ee59dd23b944f64ee99dda3ba44ef4eed9dda3bbc6be8d7b13713bbe76e89c69ddb3b7c4ea4eeb9dc23b9c4fd4ee19dca3b844f54ee59dd23b944ee4ee99dd23bac6bd8d79136d3bae76e89c49dd33b7c4e94ee79dc23b8c4f44ee19dca3b844ed4ee59dca3b9c6bc8d7713693b9e76e89c29dcb3b7c4e84ee39dc227647718ee51aea35cc4d84ee59dba26fa771cedf13993b867708ee31aee35d44d94ee39dba2702770c9cf1dbf23a44e54edd91ca26f276dc0091302002a76cc00912fe002a76bc00912fa002a76ac00912f6002a769c00912ee002a768c00912be002a767c0051236001a766c0051232001a765c005122e001a764c005122a001a763c0011226000a762c0011222000a761c001121e000a760c001121a000a75fc8eb11ce241a75ec8e911ca241275dc8e711d6240a75cc8e511d2240275bc8e100153ad6467800a9d6723340054eb19196002a757c8c900153ab643a800a9d571fd40054ea98e8a001a753c743000d3a963a080069d471cfc0034ea18e7a001a74fc73b000d3a7639c80069d371cdc0034e998e6a001a74bc733000d3a5638e80029d271c6c0014e918e32000a747c71700053a3638a80029d171c440054e898e1e002a743c5ff000d3a162fe80069d0717ec0034e818bf2001a73fc5f7000d39f62fa80069cf717cc0034e798be2001a73bc5cf000539d62e680029ce7172c0014e718ac6001a737c561000d39b62af80069cd715740034e698ab6001a733c559000d39962ab80069cc715540034e618aa6001a72fc551000d397629380029cb714940014e598a46000a72bc5210005395628f80029ca7146c0034e518a32001a727c517000d393628a80069c97144c0034e498a22001a723c50f000d391627480029c87139c0014e4189ca000a71fc4e3000538f627080029c77137c0014e3989ba000a71bc00709b6001271ac00709b20012719c00709ae0012718c00709aa0012717c00709a60012716c00709a20012715c003099e0002714c003099a0002713c00309960002712c00309920002711c003098e0002710c003098a000270fc0090986002a70ec0090982002a70dc4bd0011386625d80089c2f12dc0044e1589660022709c4b10011384625780089c1f12b40044e0d88da0022705c46b0011382623480089c0f119c0044e0588ca0022701c3f5001138061f980089bff0fc40044dfd87de00226fdc3ed001137e616780049bef0b340024df5859600126f9c2c9000937c616380049bdf0b140024ded858600126f5c2c1000937a615f80049bcf0af40024de5854200026f1c29f0001378614e80009bbf0a640044ddd852e00226edc2950011376609b80049baf04d40024dd5826600126e9c1310009374609780049b9f04b40024dcd825600126e5c10b0001372608480009b8f041c0004dc5816600126e1c0b10009370605780049b7f02b40024dbd815600126ddc0a9000936e605380049b6f02940024db5814600126d9c0a1000936c603880009b5f01bc0004dad80d600126d5c069000936a603380049b4f01940024da580c600126d1c0610009368602f80049b3f01740024d9d804e00026cdc025000136660028023000d365e0028021000d3656002801f000d364e002801d000d3646002801b000d363e0028019000d363600080170005362e00080150005362600080130005361e000801100053616000800f0005360e000800d0005) (ReplayFast.packedGroup 6 0x93a77ec3a70f9623e2797c32511ed3cb631086231d753bae20b88fca0c711648314ee99d8213aa772c61d0c2a3aea77dc31d062e0eaa777c399072a242286cd0d91dde3bec7728f37158e3ba47758a591e5a29847978eff14e93bae7978eff1dd629e45478efd15513bbe77a8af0a1b32c0c58090d91dde2bca86ccf3715863cfc7a38ef39dea2bba79bcf371de63bc454790d91dd629ea779caa51de22a2c5408a8315462a5c49d8a949de3436453b8a5921bb3cac52e50d99e563cb45314f2b9e56436486e8ef11de6436c77150dd9dba28ca86cd0c11481436e86d90d911de28042858a02a1b723dc86d90d911de280c2848a00a1b723c450180571401436650090251405435e5d98ed1176943565f68ecf17dd434e47a8bfb05c62ff2868d0d111de32e41f48cb6a1a332dc7f98cb8a19f23d468a84431a2d3bde47d8d4120b634fa866cd611db2358a77ccd691db635aa775cf2d14ce3bac8608ef914893cb679690cd1dba3bda866d0c114853b765168edd11da021451750cb97c223f415d8bdea193089447950c7823606b40d350c591e206c40218f88a1872dac1248b6ca18328ec7768a3ca17f2a5454b85c50b863afa85ecc2f1886311461a8c37185225bc60f50bb80f601ca85cc8f9068a0a941bc50b79d7e3b2c75e50b591fe22a43358896a1671c943d250ab8ed642aa858c8d310be2132857c853134a2132856c5330d09406647683c5077640647c250ab8ee23afa854c7f9214f217442850a5a0ba424a851c56909de13aa850c7810a5a14a284fc8fb11ee1c9440e8e9d1d4e1d8284ecee11dda1a84112509b91de416484cc5670ad23aea84bc33f11e9425647988ef0a7a167c73686ac9d1b23e429a85690f3e3a3475d50938e960eb2848ccf9083e33ea74bce9b1d2e4232847c8f10c7a39e47298ebea11b23e484389a70f45422e47d88191342206a844c8ef1cca39bc2cf50878f3623e2842c1c7121139e647890291cf218f2841c34106723af2840c8f10e0e17a4814507f91e223bc38390291f9a179c29e8ebea0fb23cc252903920f723cc81b907981263af281cc8f3023a40e283bcc871912400c3ee88f89e4723c4814863d1dc239e47915075838a05ca839c8ff111e269c44b4f1186b23c42838c22f11e541be426899910a941b682d88faa0d711fc47f50698e021672833c8f71ea63af40228fa6a0cb0e1c6f5838ca0c70ae42095061829610f40bb505f8ff61ff475d505d878623d282dc8ab091e23fa82cc8ef0b42398482bc5ad1d7d41561f083aea0a7072c0e68eb8a0a3242413c82330455413e2c688eca09b24bc10f504b822606b40bd5049846a044c1105047892208e410e504582460892821c1cd00e5384e3a387491d754096812805311e138567678e151c260b42820c8f90f4226843d14e6191de1684730859ca07f093c12c895d0dc540f63ce88f8a077205447d5039846a08b281bc2250456373481ac2371d7940ce04180b8a0633dec1c4902f8fb21f7c75f502d8fb21f543ef8ebf2057195c48550298c7223c2813c41d1286105a812c0550a1a23da811c2b107420e227eac49f1fa94086479847908e6089280fc5c70b92242a80ec7cf0f9a3afa80dc9410349406629a88f8a02f0c8c47b5015963e2cd2809cb6b04762db2808c9870b4d403e07588eea01b1e9447c4fc9916e3f22805c8f11f6e250c7c450098bb2174276acd291daa34aa803c957049d40167328fac9f7b09ec7de5003990e0e746445001875e25cc1d54eed813a3bb44774fff98b231ba7feccc31da633127facd4b1fe93fee477828301cd3fe61ad83aa9fef0fdc23d4fd39fa635527facfd31aa53fce3f983e711ed3fc638387010e1a3ef44794fef8906255423d4feb9fd6168a7f6c25112a609327f5c9850b493fa630788db10a53f9e1ec88f69fcb1fcc2838fcc9fc7159c2944fe1891a3f7e0e7847e9fbb123423f4fdb90a226bc4274fd98c9219344854fd78ed226243b34fd5839e12127e9cd4f1dae35427e6cfcd11dd3f2e47785071f953f4634186811d753ee63c38fb89f9f235c4714fcd8b3a26442cf4fcb91de1c042b5859c9f9322f44854fc79ce23afa7e2c67f0cfa3aea7d8cfb111d93f0e4ba83ac9f83183c4294fbf9cba3aea7dec1e104993eee30388569f731e1475d4fb7835223c27dac8f30d62267c3544fb383aa093a7d8c587132216127d7c8b51176242a7d6cea91d7d3eae1a183b29efb3df447c4fa98832259c20d4fa791ee3e944b283229f4b0c9c47b4fa38cf623fa7d0ced709693e7e16c82d31d713e76043853b11f13e6e478812508a23c1a7bbc2e51eed3e6647988bf0d4d3e5e76286730bae17427cac12508253e4e47f8673115a22427c8c25f03aa094a7c7cec50bae182c2e84f8d8392095a7c5c39b072e3af27c4c1a311e13e1e476808304be02f27c2c58b11d93e0e24e847a9ef71f147bd4f8187860eb47bfc36506ce3ae27becf5f0f423dee3e48ebe9ef3163c4764f7785ba3ae27bac8f3093a02541124f7381da03bc75e4f7191e6127c04c82249edf25643424f6d893e11ea7b5c7790efa3aea7b4c47b1ecf0d8c1b08eb89ecb23cc117894504553d8e1e188ec9ec31d9447b4f5f91f21e7475087a09ebb0d441a68eb89eb723b41e78f5980f202e27abc2df1e293d561ab83551d713d4e19683331d79)) (q (ReplayFast.packedGroup 6 0x434c6064f3397ba3cca79dcbdb1e753cf65ec8f3ca1ab2f547a250d39e92434c86a8bd321962f8a86ad0d517e1434e8698bfe9e132e8c7844f4f97423d3a7a6cb9f1e99435e5cd8f4a9e9348bc7a490d7173244545d450d7a1ae2eda917cb83245b2dbc915cb5924532d0c913cb33244b2c74798cb091e733bd457a4f419536430277ad0cf1dea3d0479c8abd15323cc277acef515d1433e54290cd94b629ba794c9f31e513be64f88f289ea33d4477c90cd1acd3be677c8d6e9ea33d4486790cd1ac9433e77c8d6c9dab3b5469390cf1a393b5676a8d30a1b7436c69290cf1a35436e76a8d2e9e4b3c9469190cf1a313c9676a8d2c9dcf3b9c8688cc09dcf3ff46664f279e4e434465f4f279ffa332a76ecedd21a232ea76ecffd198d3cce7998edd21962faa76ed0d517f13cce8698c069e773cec79990cb17d13cce86a8bf69e77434c6024f3d9e7a3cec8658be69e7743545fa4f3da1a6300a7a2cf451e7a432c5f24f3da1aa2fca7a2d0d318013c267848f45222a2ec27a2d0d7177d3d3e7a78f45222a2eba7a2d0d717793d367a68f45222a2eb27a2d0d717753d2e7a58f45222a2eaa7a2d0d717713d0e7a18f451e6a2b0479e4f439dea2bb2860d0c11e863cec7998abea1833bd45754f299e52430476e8f271dce3c9486d522387fa23f2910ccad078a32aa7f9cff307d223ba851d0e91c263aec28190a2a0571f1c3e1902b1ef540b63ee902ca06f40dc4794f6991fe126c7b45111990e322483b9110a43f3b0c2988528a16723e43e890b2a43b0d7c1ee90f89db33b6446988dea4373b0c03b8072a4330eec87d5217a15e214c22d88f6a42b3b0c04a80729da73b4c62e8c5f0f221f843fb50a19d864282909cec30ace4282826c2350226413482452119d82428a83ac03520e940267629008a41f3b0c04c8072a0873b0c821520d9d8601e41a48072a4170124478804b009a23dc43686389f9f3b140a8812102193b6e76d8fcea4133fcc7fc52079d863f8a902c8fd117e23047ca88f29fcb3f944775203a1ce0a3a900c25f1f1947fe32a81bd152e2a542dc85b3223203fc47651fd871a259c1c750bb9d86025c1a481d3217547ee6da8dc3071547e61c88933071547de476858913163de28fac24f1296094a8f9c3c11db210e425c51f182ee24f40bc51ef8e163b6c43787f111c547b624088fe9faf3f5c47b51eb9d9602d28f4c63d11e1479e32188f0a3cb120447f51e388f623fa8f0c48311fd477e20988fca3bb1abc47951db8d5623ca8ecc6ad11e53b467688712a3af18fc47851d58c8223c28e9c37111f14746763871ea39f205c47d51cd9dae23428e5c75f11ed472676c84b8a38f02f447651c58b0e23b28e1c58511d947067658564a37f1e7c47c51bd9d8e0a8a790ceed1e4146ee3d088f8a3733b2428e51b79da61fda8dac76911ed46ce3b388f6a3631d8447b51af8ec623da8d6cec5021946ae1b788f8a3530dcc47c51a786ea23e28d2c37911f1468e1bb88f8a3433b0c039519f816e23b28cec0c111d9466e05c88eca33302ec4765197817e23b28cac2ff11e9464e7608028a3230694478518f85fa23d28c6c41511f9462e20d88fca3133b3409c5187834223c28c2cec900d9460e76285d0a30308a4479517f845623ca8bec22711e545ee768829aa2f308b44795177864223da8bac30711e945ce18288f4a2e30c0447a516f903223ea8b6c81b11f545ae40e88faa2d33b6446f5167865223da8b2c31f11ed458e44988fea2c3225c47f515f9db6238a8aec88f11fd456e40988faa2b3226447f5157912a23fa8aac89111fd454e07288eea2a311f447f514f8b4623ba8a6cec30a51452e2d388eea293167447751478b4a23ba86ec59f11dd45162d088ee9de33b6c25f4fb591e61ad47da4f359e6a3bc454f8aa1152e2a5477f91451de22a7c77f8a95152e2a842d98a83150e29c452c90dca28b23b407a8a81150e29c452c90dc9de33bc48a291471de2296486e8a7314b63ca48608edd1e4e3b9c86d8f2513e2247c4f951479de229b45388a5921b945165358a7114b243728a1c1c9228309f412c501d990e4074644506391fa129447e812520c544fe47686e90a6e3e1289ecb190c9e2c6a89dc0e911dd44e63e987db121544de6d58ebca1b7436c5024ef79dee351289acef71a853bc67788a8c9dbb3b7451850c1a18228fa899c1b50cbe23c2898c8f5006a36b418050f385be0b8c16a90f3109544be479809b05164322896c63b11e144ae0e99120a253216442d8fc8a24f347c690845b11f944961e188f4a24730d419a8c36a2433b0c1a890baa23f2dac35d8b6ca23b321c3e58c88a2373c1475e4def91ea0bfc6f78300a23319740e28ebf222f3b3c75e5115974e439c5d2511396f22dec5b58b6d16be256c5ab51118faa242a887c6a711e5443647f883b107a2242885c30311e94426092841aa20f3dfc2425105a04a142c477510390ba42ba880c353076143fe0d388f0a1fb2294450890aa1f70d0c1d850f9876225ac1d5506791ee0b541f09066a1ef21b487ace13109543ce43688f6a1e31f1c3e1890a9f073e0c47f50ef91e6026c876c4a5219143ae479823304593e6647985491f3143a630586111d75439e140828911e61c2447750e584c2093a871c261049e43860f581e91d71437e2a4859c9fdf3fbc47f4ee38296) (ReplayFast.packedGroup 6 0x2c9458c8b1b2466057c8ff8ef91e6d3ed67da88f29cd32dac35f8b6ca05f321c8178c889ccb399472f91ba9ce339c473491baa703476473d910ea6ff21a476d4e6ba01a39ac81e537d856e477a7dac5e71f694dee22e88f0a6f30bac1738eb8a6ef07740ef8eb8a6eb09d4128537383a2074c75c537191ee46bc4d18f60a6df098409e8250a6db2c6432a8b1aa6d712a447e53698ba6460a7ccc8bf0a923e6473d91d8a6cf455c4d79162a68f49949479267194649a47939346a6cb3bb41c353538d664d4a9aad35511f94d8e47b8ff307ba46bc9b0c50711dd4d7e84491baa6bb3e2c8d1535b80663af27cecf9d0a6e466a9acca97152a03fc0808ebca6af460c75d5355856e409a9a9c6b912154d4663f8c929c9738c47168e4b211d391e5e7930d17a139367268e4721b94d3e1e183ad05c20b6c870534d9d7614148f4534b877e0eb29a4d0e910994cc699888f6a68f49b466b933f268b338c9a1ccf11a013bf677e8ebca683347c22e8d20a67f49d48688fd324763d1c7fa8f34a67b1adc75f533b850a242299cc27d11dd4cde1d8896d07594cd630086051d754cce5a48b5ea6634cb44d1932f91ee13fc4368f60a65b23dc27f886d235d4cae35b91d8a6531adc2a091d8a64f23bc3f688ef0a92141c8a45325877e0ec2740d03b1d0245aa991c24d1292094a990d14b131e451298fc8ef0b5614fc8a7531d891a454298dc54522994c6647685370dde471298bc61f21c94c5637592fca62723cc2528125225d4c46477827d22a540663ba877312153d8e7b183c30b564062987c49f11e54c3678d82a911f14c2e431885910a94c2647a843d006e4652983d181128245fa982cebb25da3ba2981c86922bd4c060f092a0a5ff0aec3dd8386a5fb180c37152fb9d5e242a97ccdef254a05da97bc15902b63c4297ac105020624227f0c8ff093e3f82979c8a711fe41b40e7906aa5e314f42d585a8a5df23cc11a81191f114bb630b86131d754bae0a38eb8a5d33bb404d9148a5cf1c8439691d0a5cb23c4433864d23d14b8e13d8258a5c3472c8d78e99211d4b7e30686091d753b467378e711da14b4e75c905325a54b7640388ff080623f296dd0e71dda452296cc7f91fde126c47e52d782224b5609091aca53f0d7494f52d3822204ec8d652d18c3221b442552cf91e608dc04991809d4745b4751903aa59b183c3715223a4460fdc47d92cb9152455276fcedf11d94b260d892c7806a47c2962c92f23453e264799179126e41c280dc8f120363e2282dc48d20b64552961c60f10ba215a819c8ed04d240ca960c277051a242295fc2a523794af6016813f23254aee15b91bc9b8f37246e391e2a57323fc24681db20d53f867f088fea56f1b8c0f092b58dfa23ca959c8ff093e478c958c1e703ca3ae2957c8ed04d201dc8cd52ad835a06c47c552ab88020ffc75c52a982e6251c0ba52a782fa4a960d681b11d794a8e1ee83b6a54309ec130813d04b1409e81388fca53f026403b9042a0b7416c47d51038c1e440a94ec269022205d294dc8ff114e1fe48aa52998ae2453294bc2ed05de3ae294ac7ff10023aea949c7ff25231cc48e8528f992632548018c7b251b3174633528b866a23d28cec8ed233a24ac8cc528999ba33b276eccd3195e3b72943cc8b19394a166318c7ca507318c63b52819876314293fcc0f184943566078c2aa1af435c86a527d96e22e1293dcb7117153a369138b5aa45f2d145ad4f49968a2d82798cf3116693bd677a8b109e8b2bdc5884f4b9dea2c2a919caf7161548de91a9237191948d6918923518f148c6918923318c948c688a923118a5445686591151879432e86990cb184d434e8698f4b1e8a3d245eb50d3a1a630427a5d22d1e9648bc5ce522da45648b45c3522ba45248ac5b95229a44e48a45ae5227a44a489c5a352259e62489459b509b9c6a38cc84488ef20b2159c84d8e911d1941464aa848b11e6121c8284f319e723cc45904f399dea3ce45864f039d8636247aa8f029deb3d0477a8af8a4f336146c18ec100963e7c01450b786821dbc3bb8339216d446632a81bd22313f8e3c3852b1d8619d42a28fe2a4ef21cc3954ef790e617ba866c8dd118d433e14982909e570fac02d4f379e6e3caa860cf37150e43048678a9c9e833cdc7a090cd15113b5676a8ef6a47348e477b523d9daa48f293ad239247949ce67b8d06a4e333d4683526f99ee3412936ccf51a0949ae66c8ce8a4d333646735267994e3b9a932cc851931498e6418c98a4c3321464b525f9906325a92ecc5918e1496e62d8c6ea4b330c462352579866311a92acc311891494e6198c48a4a33ccc60d4f0997223c22927cb931e1149365b48b7ca4972d9c5be524996d22dfa923cb3d16a1491659f8b52a1b343645965243a1b22caa795ca871e813cde79b8f2b14bd3cde52d8a729ea335647a84f359aae3d4279fcd591ab93d1e6ab8d5ca483490458a4ef3a4822c4a86cd24121b22c5a7a1cf4315f549069208ef31e8e3cfc79a8f37158949067a18afea47f3d0c57e4f519ab63d427e9cd4d1fa53bde69e8ef6a47b34ec77b51359a7244d291dcd3722693b566898ed4a473344476a50db9a1e436a868cd0d21b53c966858f249dcf32d47734f2799663c9a7feccb11ffa434465e4ffd9ffa332291bcc75246b3184919cc4f246330e488acc232197))) (q (q (ReplayFast.packedGroup 6 0x23d2a5ec6fd221d52d6a5a88faa977026c1c654b99ea6442a76fc0851dbd52de6fd8ec91d7952d68e7899522d552ce76494b187423af2a57c03702e952b609091dea95739ec8eb54a991f21c8c453900ca94f23cc8bc89312301529608882690431528e87386fb11e6026c86454a1917e23f4a3688f2a93f02048d34fbf9c8a3a547df549d983e3104605927ea9371864478549991ea00dc21f9194a92f0efc1a99336a92b466c6dd9198a75323c437c93a8a9272c6458d81bd038a3af2a48c3e52173026c1c352c5868a0a9496290b8a0af16ac82b548f82ea37440bb548d91de45144c69146a91708646e9821ca91323d41539174a90f141c8a2548581e203cc48454839bf23af2882c057220a23daa40c031029205d2a3fcf371e824f8c540547d9eba4d2a8d5c8f9235625c48e953ad891a474a8c8c8f1023606b48c853c79d9a3afa78dc8f9115a3c6a99fd30d11e94f5e47c93d7237d449e8938cf324e650a499f5221a24e48849e38c4518ae30fc9d64f43a6822c1c4788af3272a3d0c5878b22a68f449c91093c7268d51ee893933ea473449c91c5267a442499a76ed3c724423b72792d1271e493ff69108ffca47f4d0491f50d79c8e435a869d3411c8e3be48698c2a9e7b391c79e522ba6823be49158b8a9e77391c79d52519c8e4942779d3411de551e69a08f429deb3be49a08ef4a4834d0492052319df2391c9a0923118ed432e9a08e471df2432a746d3411df23a32914d3411df248a291acef91c8e4d0491a51159df24d04723911518a13d2e77c93411e9548b69a08ef9245951de77c934124562e12798d3411df23cc279cd3411df23ce27a0d3411df23d0279bd3411df23cda913d3411df2489c5b05247a486491a922d243248949d689392749dab449c76a523da24e48f286dd12721b5434689390d0a4d74f1c9355269a78e49a2793d2211e4d3b9e9108ca91dcd51d69e38cd4a8e74f1c66b54718ada15bc75d546f8ada15bc780546d824646b2a35c27d240151a675c8f11056e0e1aa33c6e9289d51960a881531d71518e47e9461824a45e2a2fc5690c3a3ba2a2ec15902b63ae2a2dc61f21ed51668098b78a8af216442d890aa8ab23bc71884fb20b1514e36386c51d7d51461ec83aaa89f1c0430c86e2a38f0aec47e5197a32e24748e3544d8efe1e0475d544b986a42dc61b544991da0f0c017919aa88f439c383917ea88b2dac1238b6ca887485c47e544191b647d2a1fc2db05c23ae2a1ec8ff0cf622fc8ae543b8cf623ca997c8f111ee21b4725932ea1f70efc87d543984be47d27efc8ff093e3f7aa1bc14521c950d646d92d0a8672a5c2d98a94a86323e462f9003218150be47984a5024a45f2a16d2951e523aeaa15c27b04a950a66818ceb19dd509e67c8dfb19f5509613e8252a8473be49a08f39202a3cc489e8b06a8430cbc1988908a83f3d4c1579166a83b020c042903ca83723b48cc8929232d506603e8237044140ce4768037079e40caa0bc8f104f6049487f54158cd619c447981e304f6095aa09cc2111ee310c6229123185250466048c129f570efc7d5540f9fa648ec7fa9400a81b097c8fa540b884e23f2a04c2df280f0f0c7e1cfc3075d501608882209e5323ec45390d98e4640ea921d341248643649ca8b04a1b33bcc86c53c7999e4b7466853419572045455d5127a24e23dc47e8d2126824f1a77cc8f51df200ec7944e479c8e23d2910d22111e9500e9de88eca803357c7a853ff8a8645329b7c28326dd4ff66da8db3238d4fee0a593f9889e10da9fbd13d15e54fd647e82b927e7113c8ef53f1829238e29f7ce5d1cb245229f6c0410056464a6fdc82f105a3afa6ffcdff1bf60e329f5c3d3076d4fa6776854907154f9e22e845110a94f96158839723f14f8e54b80f515294ca699488f29c7300b48c94e3b9c7638e48a453e1a29e39248a453df91fe22fc9b353dd917e129c1c8532b91e614f499553db8b5e16c448553d991de16ac29e914a9e3723e478d853720794f5e4c5900c9d3f3a9474f91bea7ab23bc75f84fd20b14f4e47b88f110da141c77292e0a7a323bc2d5853d229d4f3e015803f23254f362288436a797150c90353c987b223dc4369362a78f21b447853c582aa4f0e1418feca78323dc436850723954efe15a91bca77b4ef41e888f4a77b1f9447c53bb91de13f49db53b98062464a9dbc8ef0a923f329dac5b70b6a242a9afce6726bd4ece17493b187b20eaa9d7c8f10c8e179c8f34dd7a3be462c1588dd71d793c4e47886470bce3c4a9d6cc55268f31b463f93469cdb12742424e639cc639b486e537f91764dfa9d5c6471d7d4ea632491e89cbf0b8416d93769ccf399c72f90dca74b2dac35e8b6ca71b44f45839232a183319c77fcc7b191d3cde79b8eff21814e9e12f93a7271a4cdc47b83b11fe60eb48fa824f11e2367430f886d11ea0b6c01b81451d720f749b188ef1c96141c97093a5253e23ca9d2ce35274a23ba9d3d38d075a4e8c47a53a58a7a41fc86e85b923314e8e17082db26e54e8661f939f982630a29cecb190cc22c6a9cdc6ef1e314e66423884122a94e5e67c882f19f5369e8e38da723354e5658c81b516354e4e64383a519114e4666f8ceea71f23bc04d9152a71b0f0c47a538b9e8e3cd29c4cb190cba2c6a9c3c4a709364d9a9c2cb4116914e0e7a18b0f1646) (ReplayFast.packedGroup 6 0x3cbab00c6730cea3aeaaffc8f708b201448b253319c964cc2afecf2d1dca23c412e91f4abf757b42148852abf3116447b55f791e209ec0aa8f9aabeb026c1ee8386abe7052493c5241972e09b45ca526ba4d64904af88b0ea483490459355f196322c6c583894f160957be626835f189557b69bd88fcabd74a549ab55e9869e4d2aaf3c25d0296450aaf2d06d114e469aaf1c5b90b7e3afaaf0ce5b1cee3aeaaefc1cb07f651b282dd05b2bbb1fe447d52b5a1ce09647f681c92569576e476825f29294f862a493e09eb323b47ac8eb8abb30aac8de53058d021a0c982803b23e13e5647e849d1f29575e2b885731d7557560d981af1211574e3fc8fd111354536296914caba353f41d655cf9d7a40d404095cd9b76548c6d991eaab97055412c55c991de0f7478255c798d6340463f8cf119265594a6655a186860f64ad055c595e63d145918b25272a2c1491955c384c2401a9b0c8f121ce09f49b091e8a00f401c12855c1a37656fe1e288f4ab430b54ad055bd84ba4dcc12755bb822606f40bd55b991e23b9481455b783924b8aadac6fd0ad6453a966c8db0dfa15ac96655b391b63cb437e95b18ad61b8aad7d5292b5b323c648911d18e64a0a7ddc86d1f75409612f824ea20b441481288eeab37566c77455ab91de1bdc2d7914aab53020c10c55a78e4a4f5a908ce252421538e70994e2ab4b0f0448455a384be093aad0c3bb0769567ea269512a76f23bc3f693b6a42343a4908559d96d609145b651a591f2468c49791a4ab3700ec47a5599a14623ba924c8a72b214d2642e9348a49b49349248b6b16da2d8c5ab895b16a9565e12f92fb83aa096275bceb725f5565683688a729d1564e6c38d8d1e220acc1ec8386ab2323fc8aa899f22b13cf65408a591e6d51ce1ac9450a23723bc78883dd20ca446a773cee728e549a677392689e9b3d3479e4ef39de62c9a935d241165151cea39926a9e6751cc6724ffd9ffa322c6504f3b9e76391c7998c1cab1f3cec60c54759e76305a7fecffd28e93c9e6528f26ab1b400c47c902f0cb6195c888537b88b623dc438937a9baf375c47e555ba0be556aa89ce292a254cfe71588031c264cfc8e8558b84be4dcc129542da85a23eaa33c56b28cd4e0e52c93412705518e12f815525c54b6696e92d8a9871deca614edb90d63b6a9b5c8bf11e64daca3154559c5e5152ac4c3d905aa0eca7cccf9911e54d8e1ec9362a62f186498b55878ad61bd42d79144a5ff129c97f52938f0a4a4aac2c66f0a5e4a6296bc13b25ad442647e849d22113e1e47683bf1f0d3c0e6c18f02aa630124a9854dd8a025372ac1c76f21061ddc9e354df99f233ec84894de9bef077c1ae920ea6ff1fac9bf4de991fa37a46fb8414ab0341b443d906aaaff4c3447387289e8b48fc7a2557da1ce1bf4128557b86860f6415c838eaa83550447955799fe60ec2abbc8fb114e3a8aabac8bf22ad55ce7038908aae30fe41fd8eb8aadf19c48aa556da37a3ae2ab5c8a711fd55a637d867b2629559e1fb88fcaacb328c79355639c2623da7c9c8ff100a3e4aab0c5072051557e0279192aabb11048e4555b9d763b942f486672a995556aaa88feaab31fe44539158aaaf23c437d92e0aaab1dec45695538cd64f7aaa8c5e92a99553e3bd88feaa9b176c8c1554ba8be13c48ca545f8a02517aaa4d42122e9551e9ed9144aa8b23c447b95452781481e2969206a6cf4d9c47f55458e624f4aaa1c64b23ad550613e8f64aa7f394472491e6aa7b439c99153698bc64da2736c1e11cd9530e456866b298553fea7f88faaa7713b4774553984ba0872a9bc1bb03722422807c8ef2276248c8075535a0be41ba933d26724d154ce6058c12aa6304fc71c552faa22425c484552d9e723cc480a939516094416882850911e136ce6d98db7043954ae6479529a8ea327c7fe5527aa1e30faa92c82519f53fee47780511ff54c1e98388f2aa4736fc6e2821c9b7736ec6e0821caa43365c6c788f304fa40da827c8ed1f0a260c82753ab8c964eaaa8fc60f0dd6546c371551d8dfa1b8aa8dc6790cee3aeaa8ccd971b2a2a5c54a935901ee23b4a1988eeaa2f336c66f8cf324e649d47e994011fea48eca14d42921a1545637e88eea2d322c48b45097986a425c61b5513a0be1c8c8e85511986e30d419e88f4aa1f30d44b78c36a50f4a1c76e550d8a0e46baa85c17d124205eaa84c3bb11f1541e8ec899723b54c3e29e930eaa0b23bc13e913aaa0705140a48eb8a32f465c47655019dca212aa7fc5e110ba40eaa7ec2e311e953ee6fa8ebca9f323cc5aa911f29ef2d7c5ba547f91da29b4a3f54f5a1a24d16a399344a17b42f4a0950c7a18e23c2a79c1b102fd3b6e3858edaa06b08d481a54f1869e53be2468484a317477c6f6918aa9db23ec2ee903aa9d723c432385e723a953a647f849d039e47b2889cb7b22262d545af54e791ee3cbc4b190169fd73fac47754e5a3263ae2a71c5050c0a13bc77454e1a74a39a475f54df88462422a6ec6052421411647984a52089536e088817ea8a72daca298b6ca9b309840bb54d791ea442c4b09170a9ab06fc0e18908a9a7025c8d051319bde44c475e54d19926533e6808ca319e23c9ca66d47319c5532e4b091a6a99314d475f54c7884a23f28adc11522b5531633d94c3917e226aa60c52d297f1c8c75d530da61a)) (q (ReplayFast.packedGroup 6 0x96c1398250ae0b23d4ad2890922ea37f41db537584b64dd291bc8f50062464c187910a9c8f4a1c9208edda0063172893c6b70d6a4d4c3b68ebeaae71414acd523ba4763fd292dc8f524b656948ba525b9c0e496a700d19522163804ab9525bab4a24246fe83b4ad5b0f741d7568d894a23f2b79c4532de65be2b4fd69f2d1957beaf796ad24b55006b569400ac335ab47999619224d54b6b4f8a592a594906af78a592d3e490476e8e471df24d0491b8c9c9e1357bcb568f08aa2f5ab4a8b5703ad5a449a910d5ef2d5a4882a11d69f14b2508a9a3d6ad268d51eeb56947aa50357bc94050d3ad3e296492090d2a4572964b4f922aa4bb57bc92e4fffabde3ffa77aca591de948c6af78a592d3e49049184e8d94b25a7c746522994b25a7c9145235abde5a7c52c92412469445652c95ef2d3e44527a5ca591e9548b652c969f245951de52c969f28ed3cc652c969f1e613ce652c8f389e6f296479b5015ad3e4052913d69f14b2489a923d69f248d490eb4f9243167a2d4a7e9d6ad1fa53fd6b568ff4ae0357bc62a56ffad3e2ceab7ed69f16715beeaf78c56adf3569448483d307695bde04696f580ea4682b79c265035e05ea8e2c8f5238a45d2b78ce132a255bbe808914eaddb23dc3f6850323955bae01e9192add315ac82b8590adcf23c438085012b7147169de91c4adcb0f841d55549ab4a5522b71c03123294cf635a933ca4f300c493c56e1806258fc47756df806258fab6ec7ed27815b6e1ee8ff8a63f23bc2b587ed263e4f52984c8f507864c22865d69f2bde296486592812d5e4452a07d6ad247a503ab6cd3cd11f95b5e9bb92a0adab404c5aa4dfbac463b2c6fd52db91e60474479823520724b6c8c056d391e213ec32e964ca2b704548e789ab22b55b465bb8b41245d5896b659624ad9f2174307884cad9b593c0bb54af91ea593c42e94aead97229c04188f8ad93588c8c656c78a0e5b1673092e0ad87090c48456c191e2141c43691e8ad7f49ec7a656bd9dc240a2b5dc8ff115255bab5cc969231d374e6e98f88ad6f36846d4900a9b57370c6d594faad6b23cc0928f88ad67375411056b1822e043c8d6543b89361294a1d88fead5f307ca878c20ad5b23f46a384a71a914916b4f8b3b24895aae5b29112ad534bb438086e2ad4f1aec11f88f2ad4b091c1228ebcad4753f41d583d907ba23dc47790a50ad623b2b50c61f028623c2b4fcb2f03ae2cc2a2cc8f316ae2d8ca2c569d87860eb2ab1ce2311ee1414ab1569b806a0ccca6b569987ba23bab4bd4cd19e14bae0a792eaad234134b485695a4fe376693e90d6a38b00ec8e24dcf9b9e37647c45693a5064a1ab48d0351d7a0204110568f871e24dc1c8568d94b2524ca8c952cad172dac11e8b6ca9ef2d048098b4929ed5a2613e9322a6e309f40a5826104b1558eab19370ad0f0da41d5550986be1deca8483b2a8ff29644778a8128663ce2838d03520e13d0652c8f4128fd5a165a58b5f2c35583604d960cad0751d461656819d7202641c34f419e823cdca198a82acff0f64b1a567d82aa56dab3dc8ff049e401c0eb88f3117e458aa60c8f927ae530482054ad91fa4aac15c94ac9f9f4aac7e756798c42460ab3bc115207559d612e81d51dc5367e6d28d9f221556961dc95a4a78f0e843ec93c6a173129485c567385721294a485671986a420c61b566f9e9a2dd45c4566d986a59aeac18c36acd3375475e566783aa093ab32c38712e20e227c6c25d1f19595eb2b915cacc750c4a9453e59f164f941c680911d79598613e965f8392095aae3d10500963d827a7c5e70caa44b2b2cc8f90a6e59627a6d2411e993c26920924d16ca3c245bc9251171a49647a78fff28ea497c6169267188649b462b95c728f5435e92090d6acbb49047a7524fa482493ab2dd2411e11432e92090caa22b490488a565991f222b481e5657933a4562b2ac89d27b5594e47c8ebd1f160a9c8d15045a08a07744795651a0da45629e3d3c71d79593e22188f4ac9b186438091e8ac9721b47728856ac930f3c47c56478d3a1a7c8a7564591a6235c9ed564391ea0d3c1dd9092ac8309ec126563f8092464a73fc5e3230639fc322563d89124722a82c8ef01365412a80c86d2a0158ee7518e871d7d36e61c88db9070d58e624d84a722c158de7888eb9252e4aeab1ac3bb06860edab19c25d2b6d4d1647f88ad0ef6458a92dcc13185e42f49298c5724b631ac92f8c7f24ce324c9369565268a51ea85ecc2f217958c62b586e90dc558be7158e2711e2141cadc562d8ffa5532b15c1db06c6025c90d540198ce3204932926724da49d47e994011fea48ec8688d0119e25334ab28c93251e58a688e8c72a70b2de4889911f2709589e3fe9102ac4b41b44548218ac47531ca058ebcaa8723c427f9542ac432c643318b1aac3f23c428387011cf1587661a8777186d586e8098b74ac33336c66f54b7a81652da993d3270e0e23bab0bc48b2391585627f864b23d15326a6488f8ac273b3c75f54b7a98e52dab08c07d01853736479827d22fe3734864560f9dda46027bec54522915326a648f7cab4f23e43e295a6ac1b09f486453f3a7e623f2b05ce231c4e18042ec85e92bd554860479520ac1308e411989089f7b055c7de56079dc257aab02cee12301580e4798235023a529aa21c44f28853cbe47b9167124a) (q (ReplayFast.packedGroup 6 0xbc8c9577184be450a816c8f52b3600bc7c0554b9d764fce2a295849efb448c604571991de23c447b97190a0e1fb47be57318932121c8f25305a4fe4a02b9cc35b07864a8aacdc8f507864652ab7c8ff115a55ba800c3af20025702aa2c3c3075d5a9e5b596a716d942de47888f711de141c4c887ed216e159caa250b78a7e43729e5cfc527955d4ebb589752ea5571e47787ed0a92453a920d241246a31cc88e9286ae9b4bbc83d5637811e3af2b56d60d11e55c8644f9366a03330d480c8c36ae4b13cc2d691f6aee75dcc75d52cd8cf64b32bb9cec121455c3e33e91838bd2460abb7d3db23ed538e71094e29edb0d6c7b657658cf25d92ba1cb052e8623c2bb1c42f085210c421995ed2ec65dbcb87835f0f021dfc78b945107565c8c9e688fcae473fcc47b88ef11e23b9428387071fca420429e8e1327a55c3e47d97632ede5c3cb9188f708664b0cbb99375114e1fe42178429086257b4b3a8fed278a0974ac8916327325c949ef90e71c3623c412788d711a622dc47e81d103a6111425383dd2e425ab4b1b90011d825d3488280d1241639e48f485e92982366c1ee88f5221656941d18389238e571c80c90b70c9256eabb9c43111b65b6c94d570faec623ec3fc88a72ede23bc21992c32e1e5c8c47b842f085210c4af696751fda0974ac891632732439c127883711fa07440e984512c6e23c4b608ec12e9a141c6cd908120521a7c90396d9a85a04543138174ae1f23bc21895ed11b615ac37e929b11fa113c228835b11ee23c490486190a0e4f44b8792e0a587075c33d825d049d5dbe21988f32ede097480353f987ae0ee41d7576f91f65d8c21888db2ede4fe42b588ef1e2e1b6c94d53f9aede5d8c46d88fb114e1fe421895ed27f24a6c1af87810efe3c5ca2883ab1e5a23bc47b8ff3258623cc2199632a58723c4b0f87010a0e398482c93d31072427a9fcd76311b623ec3fc8429086210ccaf681d70d021a0c9fc8e1325865b64bb9835f1e2e5144a2683ab11de3fcc70c8503239646bcacd8e992216381cb9c88f12c3e1c0482c577391e6579cbb188db11f61fe4453976f22b25dcc47886830d024fe470988f511e612acaf696d910ae216442d92c303ae10a4218843311de587c38085072d8240a477093050d0210bcb98831927e54c16b8f92cf260a552c82b90591fa2452c7f987f10e46567c77693d7238e40b41c45773885e10a42188433279a23f2b6cc42f085210c421986192db223c29fcc42f085210c421988f727f223f2bb7c4312ede15acb6d88eeaedf0d6c479849f2ede5dcc47d95ed2ec6236c3fc9771258610bc21484310866073c7ea848b090e5dd43c0877f1e2e5144b4395fd11de3fcc70c88f51fe223cc22397112de609ecb9c81152c0e43aa7f8c8f12c3e4d8c7f885072ad95dd6479842f093e073ca78977311f65d8cbb888a7086210ccbba842f085210c421993cd11f95dd647886192bce23c4bb595ed11de48247f8850707564d7c18d92e0aadb4f0474c9058a06f419481b576f86b623ecbb1977111ea1a04bb988f3114e10bc21883ad07720eec7ea976f085e10a42188433279a23f2bb7c8f10c3223f4479849f086210ccaf6844f088a1134bb788f111de48249e08ff10a0e426c9705773886210bc21488f708664fe447e576f81364142bb8c35b2bda5d8cbb888fb0ff220e421888f51092229c217843321265dbc1d583c107723fccb5196db11de5dcc479849f1c3223d4223827b039e58247c49307023e065404c8383277255b2bb9c8f12c3e3fc4283909f20b15dc647b835b2edf10c41ec83aaa743308447b88f51816448c9d0576d91e2392c996576ba77a0eb2bb4c6150bd258b2bb1c8ff06b65d8abb3ce1325215d962a3914caec75d8c0ea88feaec710bc8f188ff093623f2bb0c28304b15d7e7f983dd27a95d7617c91f0ae873d2cba1575b9ef614d4820575989fe5322babc65d23e15d5633b86791c26546c82f9750aea74ef41d752918e461fec94857518e464a42ba7d0db281d5c162439704ae9b4ee447a574bac1245e275bc7e91d6d5c66b8c88f6ae934e4c75e9747990e0e84644574583b25ca2ba1d01527ee54b28afc7ef22bd4f569e893d4ae8338c49ea54b3990e32249c994b3205d5cfe29693caaa9723bc82b85012a96517c8a593bd077613b47328ebea993569ca64573d874a3af2b9dc72320795ce6479850311ea566c8f89195030e060c1e083b92c123e22b9bce9d1ec152ae32a865d1d7d3a0e74194aaae5723bc47b972b1cea58baaefc1112bbd4c1671a9119260a1dfc97352938e464a4ab9ac3b92c115cce255849d22b15cc647888ef0e025caab97c8ef0e024c7a719ce351c66415c8a5898727a15a965b596a516d95cb64c7914aaa7713e4796953b1d755cae47788f70fda23c428391491cae5c667099718ae5304448d6572786b63fba724ce491ca247a2ab9ce132ae54c7647f834f26395c9641f884522a95c8e2178429086210cc9fc88fcae434ef4b56571f86863d5ab8ecff327a55c6e78883aaae3323dc47885070fda3984aa2545186be5142b8bc30d075d5c563b693daae273d7c7388ebeae23111c22996f8add700acb75570f91e210c421995ed10920eacb6d88ef1fe242047f285431c255c3612d827104a93d8647b8f61130e46d2b85c66927955c263b78ebeae0f) (ReplayFast.packedGroup 6 0x2bcca3c926b2dfe29ac7a095c52dfa2d3c0a281491e221294afa8a8111da23bca19952d16965aac5c6965d28ea5a8496e884b0e921d1c09e88f111fe326c5828d3320264914926965b24a223d4684929b249258045ab8b4129ee48bc5c4927d1e9a435c60990d5217a30bcb7d925324ba549cb808cdb281d5e761029180aa4f549cbce4d9f84ba401cc07523791ea57b417092370062464c8858d9f1e3a381c795846108bd6046af681c911fa12941ad968911de6034b508149027a601c47888fb0a0e4b6442590f30e8e52c424292bb264643e4a8190e707b23b0c04c920f2b725c8c1029604a9630d6c0e484a504ba57b4205840d2556433c9678099241e44847b8976b0716460476f9361046a080482090752961603612e9006b01f601447688f511e6603c47988fd2bda0d6c47d92d9301a5a840a4813d028a212c3a394fd219e4aecb6d90f91d720f647619722b01f492447d50cf86b64aac76196db2fef43e41ec9722b01b075412e824e9c3f50fc95d580994d623b457990152a5a4db485f580591fa342447b83d919d6601469998091c3e23dc47a82d511e61294c068149028a5fdc66d90ceb01b23dc47a82d511e60724bef980b19b6433ab40cf112d01602e25297f92fed433e47981c91936433aa44c32d2911433e47a88f72246302c5c08af328f249ac92296ff14d63d04ae296fd169e4934b2d925118424964a2c8b8d2cba51d46168c432df6497447984a516ae23b420684052c1a433a70fc8f511ee448c6058b8115e651e493592452dfe29ac7a095c52dfa2d3c926965b24a2308492c980928b22e34b2e9475185a310cb7d925d11e607245ab98051a6623fc67588fd11da1154224825d2bda3424b278441124223ec66d87f910a65a84b30825711de2a0413894332a5a5084b428e1f1712537c7a693a12e02326ca075809b00a23ec924c8ff0ff24922c02c8f707b260140a281491ece43e447a5807ac9e214c96c88fab00b075412e824eb007121c2425801a9664a1aa00ccdb18e631fc932926711f6319c9478c7b2aca5002867ccf911de2a04a0794332a5a433aa00ccdb2802533467c8cfb272e545c21397ffa96654aabfec3632fb55e4ebc990d6aff7075412e824eaff30444a3657f785723c449df9680afeb446458d57f3812608c2bf8d4fd2b355fbe61f9700afdb23fc456867522a95fae01b94d8a80f0b54a0357e98616463abf3d4fd2c9e566abf2d43f2b355f8e19b9608afc348cc80a57df91ea0b6491b57dd879645d2a6acc8719125d241d1839f29a95f6e04b8386afb319e4b9f57d790a2266c42a57d592a245f2be9c3dd21f15eae7708f70a717307c60588f518e649f486b949d2e02319c9478c7b2aca53346788d0121a23b547e9938b1fea44d47928cfd19de337ca948c8f2f5656b2b35cc2d24a63ffc6058c73182657bc6148c87191248843ef8c35185a494c7ff8c0b11ea31cc60995ef18524e4cb359220afa307b4101906aa9a331cca2594b31886497cb7d926718d649b463f94d0af9f2a04a9657cd843624f410e57cbaa5a2d2abe4c3b907825694aea82652a155f1e80a8b4aaf8b419481a57c3ab4a45d2be0c8ef150250cc91357bfaa060962bdec35d2a055eee3809560af734054917507986863e2c83c57b7ada22dd480a944529254f1e6438c8927264f1abdac3dd21f138ce29e8e32af674e2cbd8cf252f5f44d47fa57adad2a4a02bd5caf3190e32249c997470fbe524cbbf927d21ae5ea693f966d25015e76579979d187d4f1e3ef93c6af4f127c1ec80991ff20c4c1c357a586860ecab5ed6bd23015e8e60f8c2d18e62bcc47a8c0b182642f461496fb24ba4d1c91097012f3b30d461b949d06721dbcbc7979caf23495c6398af311ea302c8ba83bb1826317461795ef1ffe488486a8c8719125d1c86b87d92f1e5e42bd0cc3f2e02319abcfce051c1205ea784cc2111ee326c47a8c0b2b42448c62e8f089ccb23bc2d58e6522955e76bc890d6af37386c7048ddb2b495e6612e813d2a15433eb809685219d5e5eb5297959d9e5382bc9cb5511e629ac47688ef15025dfca19947724fa447c5a05791aefe49f2bc7cb191636524c76594aa9e132bcca3c926b2dfe3d04ae296fd169e5aac5c6965d28ea30b4922924d2cb6494492c8fff18e63c2491093932e8e30a4a498c13244e59babc6cc7316c64e145c6965d28ea2d7c5ba9257185a2e246218f4d2df6304c92e8c292441433ebc293a0ada32d2cb6854d1a9a251ea901d203219e118abc5cf4d16962e24b68cb5529f22d7cb68540f98e631b4a07578998f654aa83cc391071a0ab483c5787914e226abc2cb891e995e0e6ca8d992b3a524c5ba901516962d7aa41c3911b72520abc0c8f5006a0ccc885577f94d623b44778a8128663a32bbec0351c01503e63f9265251e499cab2926d299a33c468090d1281d45d68ba88f4a84323d416a95a5284245cabbdc497090e41aaaa4c8f505aa5522b0bc26b2c2d5de69d09700aeef422c08a817ca2eb45d44909172a45b48b486b556da4da53349a1d34328f5581e405900caec309740ea9760accf0974b334dfb99f237ec67d54a3a1ce1beca5188f312a2026c8be5615ac2a23c276ecea9201956b66348c7b2b5a3b7464756f3aec623b4a0488f4ae23099c0bb4ff1abae3aec2818ee8aeeb0d6c1e183b69fab))))) (q (q (q (ReplayFast.packedGroup 6 0x57e4b0b98052bda23f447d8f1d1b3e5a84a7d845911ee115c4a1844b09365e6c1e98e5b1d8e1fec42a930b10b64b041ee88ef07a623d42b5961706b6115c22588fb04ba075436b86cb04b2061c13991f1121200dc01d8ed72ef647dc9ed88a7117a226a960c8f3039e582498396b506fa02640c392c123e2121c7d08031080a4b4abcdc8f506b643e2acac8ed006e0f0cacd929d300f4abca1f4e5b87ba23bc2b583d30c46115c225849b1e5a5f6447981cf2c124c1cb5a8eed06fa4b048a684871f423f4420291eca0234f5482b90109e3b23f4a7d95f9300a23d4a7e959b1e3a23b2b0bc3c12c2d3c7622c88f706b61d243a394fd08ae112c47d95ed04ba075409e92d92d465d8447795b704b23f0c90488f3030e09ccbec951b02f6569479697e5022a3b5cbbd885b10b257ac453889b117a4f6cb2354fb91fa57e447d98052bda23c430c8d9f29f623c4a7e959b11da075430c849b2bda092c78e8ff307b20f7447b88ef0e8e141c72d8fcb0e02601c8144f1da9fa3fe2c03d09d11e553eeaf688fd2bf223ecc0288f10c32367ca7e849b11ea53ec1ad959b257623b40ea98072ff23c7447b87490e8e23c40ea88fb2b2a0d6ca7e8619093657b412e8fef090a43e48a083ad04b2574c2438ff311de439cbcd8fcb0a0e05ec77686a52052080cb02580791e257e4af688fd11f6601430c8d9f29fa53ecacd88ed03aa0d6c24d88f30df6601c3a387492a3653c496c8fef2d46214c453889b0dc6216c42c86e51f921f848598ff911e21bec1ee975f2c3e23bac03d8052bda23ec47b83d911e218646cf94fd1ff13c76a7e82b904ba3c72a7dd5ed11fa57e447d980511e218646cf94fd0936102c20083ff06b653ec12e8f1d11ee1d1c47888fd08160d6c24d95f511de141cacd88ed11f623d4c0394b0a9f757e4af688fd11f6601447886191b3e23cca7d874706b61004a7e88f52bda512481690f92db6396c47654fba89223dac03d0f91c3248da78ec8f507b25a046dc8f1cab3723d401b959a9cb723bcbec9722a8930d6c1ec90f911e93c76018910b291e3d4aafcd80511fa57b4b2788fb2bf257b478e96a111fa3cacb27885325ba5122afcc8ff25363cac3fc86830d02186442a8e132bf223c296dd60325b551260ea8149028a3da278ec8fd093623d447d892108823814b2798052bda3c741ad944904d20f0c72d88f3253e073cc03894329f6115c4a188f3039e4a7c1ad849b29fa4af422b894311e6073c94f835b09364aacba59192a57b4aec969974b257953eebeb92dd0ff25fe4a74943f25764b4c95e8199031645e4101817cb00f0d6caf688f10c32601aa24c35b11f6593cc0295ed2892075447695ed300a23d478e87470e9253f41ad88fd29f653f43a388ed11ea593caf692dd10a6186479688f11d864aacb6f88ef2fb24b8c47954fba57653ec47992e31ced512696c97d6ae970ecc0cc83d32e95396e134835b11f62484b2795ed1cb623c4a2495ed1cb623c4134835b11f62484b2787470e9253f4bf2951b1d86500495d93ff03b25b82a24d7d7109e4b743fd86231e5a3b0ca2481d9287e4aecb70544986b64b5ca1f92bb27fd5b8675c96e1232651240c581f102f94ffe134964f11f65f94a8d94011d860f0c49092d729f63ae48cd953127fd5006761840107fe4aacb70953128924ffe4778edf0ae24ffa72dc35b0c32601abf6d18107a6582273bd5ed06b623c430c9806a9f7593c47d97e529f623c496b96e0afcb3cb482f8852adc33b0cbec96e11d7153ee1ad8619300d4b8e12e92e29e3b23f4c0295ed11ee1164478861906b6601ac02c8f52bda601401b8f1d2fe253ecb508d9f11f553eea7d8f1d11ea601401b929d11f64924479929f2fc953eec0288f5006e3c74bf895ed11f653ecb508d9ea9f70754ad198049b5b36b4a7d4f1d9e3a601412e8b81181623f4579947924d65bfc92295ed1a12593c47d8e7711f6593caf697ed2d4205240a288531ece4b62bf6c1d52b46601273bc8ff1a664a6c9248f2b0ff2075c4798b572d4239dc42a901328d6384ca7e905d249623bc79e97ed1cb6395c64d91752cb657145a0825706224944b7e8b4d21ce09ec60f945929ee23c45c68b890a0e59747a6914928ea304c7f9874d185a42f46148fab186e494cb7d8c5d187e3ffc635970119d6500278ec8f711ea601401b95ed1e3a23fc71c96a11e560f0cbf4578396465bf271cc8f711ea601401b8e3907865fa6bf491949c733c7469988ff11fa23dc22c8b0511ea448c22a8c21300a09745c08c0b15e651e493596ff248a57b4684964f088223ec66d929b2492229c3fc81d711e62d5cb998855202651aca7e924b1e7a596cae2923324a25bf492c8b4f28b22e34b2e9475185a310cb7d925d07860f6412b917504e20c3c19794df1c72602c20692cf19d63d4cbc18b891e9a4e84b808c9b281d3c7647a9805006e57b478e96a1029205147b3980711f6367ca7e959a9e3b0754ad198049b3f213c4d5884ab0234e24a70580fa0be3b94429580591f623d44769805301e604447f8d9f2d4223f40a281491e223c7409e88f10392129494d92490ff243cc95d95031d86516c73a9815302657d2c0ac1c904ba57b4477962f21ce094ac09c4112c193caeb2795dd10a53c766cf95ed11da6014c0788f5302223f4205840519f233ac47d8c0b1702) (ReplayFast.packedGroup 6 0x23d4c068a6b1e825714b7e8b4f249a596c9288c9b244a097447e8d092ff634ccb30922511ea23f496381d127463c74bd188f5258e07449d18f1d039223f4bfd8d33301a2e042028cf919d6336c6058a6b1e825714b7e8af328f249acb7f8b4f16aa2d8c9c28b8d2cba51d44769433248a4934b2d9251193623d46848a812a5a5b445c48f4d268e116447b8c1f2cd631741a183bb07595e8e7f68e1b2f464ee48828199246d59864778a8307ba598412790f924323fb49ba8b5503a24e8c7888c5d1c362d8c7e193f92fbe4ee49c283c129be23dc60f8cdb01962e3454a965d19d654b4a3a978b2cd557be80388f2af4707449b98f1125753c769a08fed01be4ee2963c25d049d5356a6a92c72e91489660588f511fa489447a8cdb0882593c5c08c0b11fa2bcca3c926b2dfe4914af68d091e3a23fc6998c9b2f463c7447f88f52c9e57b4af796a10292051409e8fdb1e2253f4b4e88ed1d3a23dc1ec90f8abdf3c7447f8c9b11ea34cc66d8e052c9e2e0460588fd15e651e493596ff248a57b4684980d11da29aca198f412b8a5bf45a7924d2cb64944af78fdb29fa5e440e48b5519d62d8c9c28b8d2cba51d4af9845908ae4f0c47b8c1f150254b4b688b891e9a488467c8cfb0846376a910cc2d24a6302c60990bd2df6497461494fd11ea31cc910966b186a317417b8343075957ce6058b8114d63d04ae296fd15e651e493596ff169e07245aa8b63270a2e34b2e94752c9e3f6ca7e9245249a596c92888ed286623d466d89211a122c1474e88f71842448cad08c2d24ae310c62e96fb1ffe57cc540980527415e4612e824eaf4723cc5ab901303925a249258f3d2cb6571492896fd169e51645c6965d28ea5e8cb5081610292051409e8fdb16323c444788b0529fa48ccb4e90152d0a2e247a693231f86386c13883b905ee537c61a8ceb2f2148964778a83244a05240a29340a44b0974912825d1df234cc5c08af328f249ac92296ff1e6e5714b7e8b4f249a596c9288cdb124211047028d0919360f74b30980d049e3fb49ba90f916aa29ac0e893a32be6386c7888fc327f2307c67593b905ee5694a6f80cb186a430c54a97cb2f194896b3088f2a6830f7478890f89df3075412757a384ba401a784cc0b15e651e493592452496596c9288c13185e494c79e95c52dfa2a04535952d1696326c47a840519f233ac78497a322460b5418897909bb73f0cb8395a4b00b54b4bc555f3abe651cc9b94e9d91e21d1c3a485071f8a4204b9f8e12abdf302c5c08af328f249ac92296ff11ea3c74c068a6b1e825714b7e8b4f249a596c92888ed2866326c6998cdb0882381447e8d092bde07249d18b5519d63fb47e18e1b07720bdc61a8e9d08b24f0cb838c1f1502537cad2952d2186601274ec8f52dce3c7447f8d0911fa34cc421980d11da57bc9d18fc307720eec7f68e1b2ea623ec0eb8ceb2e7e0724a198a6b114e26bc66d84412c9e09745c08af311e22c1430e86151dca50b476387232a2604549b9916b1cd63a74a8593b92956376c06f8b1b29be2a049a38a591df24d04912580596965e32af7c25d049d4e8664d8c0b11ea31cc57988f718424e8489195a12e0231746338c6d18f631fc64a926524d25594a66970319be54a4ad68c8f25024e4cba3927f29265e4ac06c3c32b463f9e9d18fc2a68f302c579947924d65bfc79e95c52dfa2d3c5a596ab171a5974a3a9245249a596c9288b0511e2326c47a8c7316aa5b445c48f4d182642f461796fb24a649749a3970127423f9c6058c13217a5bec6398c9b15e651e493592452dfe3cf4ae296fd169e4934b2d9251185e494c92e93472e024e8458288f111ea448c16a95a106223174bc8980d2bdd3f9e60f97a3185256749d2944b24416036ace93a529653c7647a88fb08823814b2788fd2bda126c0ea8f1d301a3c74b7388fd093623d447d964f2bda5fec0a48145027a3d9c96c885129fa5a7447690cf1fde2224b6d8ff92e7e0f6447b87472e456036479980d029205147b392d910a253f4bc08485090e3fe499195d12fdb386413895a4af03052447981d50936102c20683ff25565e0404c8e192fd9433ea7e8f672d3a23b486787471fce3fe278ed6a12ff55b9e47d96e71e3a6014af6929b0dae367ab11ccf92c4633eab73c8fb2dce23bcafc8f1d11fe601447e929b2492075ca1d86830d0223cc709809b11ee564cb39835d301623cc206960cb017540cc0556e791f657e4c028f1d1a6623fc47e929b249250ec341868111e6384c47b82b907b25b9c763978111fa6014afc8f1d11fe34cc94d92490d021a0c7098c2118162bcca3c926b248a5bfca7e959b14d63d04ae296fd169e4934a2c924f24a223d447b912324b223cc5ab867129ee2e3cb2e9475185a310cb7d925d1936404c5a0943b03ae23b4a198d093016103493d840519f233ac66d940eaf0305240a29680b0170f64a7e97df30155b9e34086831c2630846058af328f249ac92296ff29fa566c5358f412b8a5bf45a7924d28b2493c92888f511ee448c92c88f316ae19c4a7b8b8f2cba51d46168c432df6497422c8c9b20262d04a1d81d711da50ccaf68d091fa25b9c7708ceb259e49ecbc082b92f9e101467c8cdb281d5f3e775962319f6336ca07527bae024e847a6927b245e5834be74f1dabf223d4af688fb1e3a367cb50959511ea)) (q (ReplayFast.packedGroup 6 0x2a5c54a97cb26b14cde1a783bf266d60d612e9503228552f6479854929795b7e17096deb0670d6cbe9583183ca079ca1f582f82764a728b4c7e322d160b609e9632b05704fc09d8eb8a8ef51dc86b56df827e5b7a8e2d1c511d960a604091eab04f2dac5b690c304865522c12c8f3039e07fc8bc58238df619943715821a19236dc8bc575d85ee5d72885c35b2be547168e2910ab03f2dd4b5f5605ac0a5a12c0ec8f5078a46540188f7f2ed55f8ebf19034b03723c447787012e3160661a78f149e9b1f84485522ba4563d32c0bc1e104fa0962b2fc25d2cbd604e0c39798af3731a4bcd9284b02b3204bcd8c669c7309740ea8254adc30efc7ae9336a7ff0724b4454018a8a481ab96c8ef20ae5cb482c5343a4da4d0a73bd0151e91415616a9054a5c705247bf50e386ce0d94a8190e2a4fb3a34809927cae973fcc87c567bac024d12bdec2d507b243e4a3997bd2cf552e60b194b8a57b0d6c47a83d921f140b6a668cdf19e233bc6808cfd21a244d2b03c8092c0d476e99e91da9dff3bfc7934f439e865bf2ae2d5c52df95c066209700a8930b549d854b191da00dc1309198ade3188cb788f2ca1670d6cbda55f991fe3c04afc5605af1a2dd2b9ed0232e793e8647f92452b214b061a18e5b87760ecabcdd5a118b953eea1f93b8ab2b384c7ed536f8a865c8a79ecf3d1e824dbc53557b3aa52340466f90d119de3b5467e8fd32f655f3e7768fe4a81f50fc7e155ef91e21c1caf7527b91de1c1c7f252039c0e463a6eecddd24054fa68fc839127d23fcc7e6558389f6452a7faca9701f22a52aabd0152aae2c6a89aced51e4a3f4c89a8f3f1fea3d4288ad11525022a5c54a9519186a30dc2e19582affb0f94bfe560d87a62422c05c28304b156162a19584abf323fc46d956eaf1b447c5ab555795e6555ab4fd69f21ad5f2e76795e29df305f408a903aa743540c127580594d623b457988ef150250cca964ddb87ba0eca910c09b0516454a860d0c12a51586eb0d88f2a22f2dac5b69453047e08f488b55f387ba0ec2bf3c8532fce367ab88c1af2e215e467998cf0af17061c12c534787b20b54bba57a38ad65a6487c50439c26367a963cc350ee630da78ec76f0672435cbc7969faf7249f2c04ca6b15e6602480a8ecf2d3d3c2660588f511ee30848919304a7174db4a255709986a30dcb0e9708a9ef13f4a4657a7a8964c12bc0ccf11e4e5332a4ecaf32fc323c458393952fc1543eb80950f293941d661497eeaa4f09f47c64e9d9b3e23ea9c1c24122f55e76b68901316e957be2f4962eafb70f74bed5237990e32241cf83a312115c9e47f849b2e4d480e901845e9c3b0d0c7778390afdb2c1c0ce8b04ae6f3a9cb9b522583aa093aaabd0152a5a47fc58c524590063f14b9f8f00adcf23f447a96e7248a236c47f849b06b63fbc205840d08020ffcaab96e7248a23f491288f4aaaf23cc0e78fdf2ef6122caab844b08ae5f6448496f907a60b84b405557893623cc0e7840d2aae102c24d835b2bea073c0a488f505c25fb49dc8e1d1c0a441491b57ed84ba43e412c97ed1f85555e9558099230208146fb57d991e609dc8754f639fca23da867c3c31f854896af69225029204f4867522591b623fc1ad849b21f20f4c70c81d520d6122cbbd86cd0dc209744cd95ed04b2489487c83d911ee0f744778ff32bda0b849dc969d1f8644140cc88ed1ec64204bec9556a44b433c22582731211433e46d88ff09360d6c7f784011336433aaabce132aad4916b738c0b11ea23f46398af328f249acb7f92452bda34245c092252bde5a840a48145027a23c4582979d2bde04f40a281492d42489447a88fd2bda59849c18f112682126c8678fef1d3a43e29c1d2252bde0514b3081491e2223d49a0813d2d4257b447f8e9d21f15e764798b5720260724925965b24a25e7446b88d319364d04788966111de2a04a1993832dfa2d3ca2c8b8d2cba51d4a9388ef028a59840a48f1111e60724252813d11e25a8412e8b8111ea57b4b0b907518162bcca3c926b2dfe23bc09e8b0511e22a049c196fd169e51645c6965d28ea05240a28f1119362d5c92288f32026492cb2d925103921294b508c732bda3424206840525565e0467c8ceb19b63dc404c97a7253e37dc84b8e0921ce44ac8c088f7183e496458c8c5d040e141cb608c2d1ffe5dfca7b8e792b1a310c92f8b892df6499c7a68c6b24da304c63f8c29271541d6242932321f2439c1ec88f70a0e5b047f290291dda3b848c08203040a41d46fb90352a0650fcaec55279a66549c47a959b253e50faa93ca6b2a5a5a145c48f4d182642f461796fb24a64974a938c0b17022d5c579947924d623cc80996ff169e51645c6965d28ea2a04535952d2d0a2e247a68b0511e2342466d8f08aa4f4c8c87c90e707b223dc60f85072d823f946148e792b1a3bb4a93925f2e0231b463f8c932aca3b9c78e912b18ba319c963579d91e6072425288ff1ece3da4835840d25560264bce9042a58f31ec9634f1d829205147888e1f2a054b1ea9596189d3b0f6474e566191ea23b401b83c3300e566a74ec8f111de23dc2838ff30e0e3a74892cfe50a7a4b82867c8f1268223bc3838f11219e4aac87c8ff326c60f6472588f72782141c74c907f11da449401b92aeaff72e34b2e55ef84ba57bc6058b8115e651e493592452dfe) (q (ReplayFast.packedGroup 6 0x51d4921924d1e7e307c616925316ae07544799689300a5a14bc28c13217a5bec47e849d29e23174b7f92611936404c6848d9f1e5653f4b828af314d63d047a292332dfa6014b429785182630a488e90971c124244bf78b1918ce5dfc66d8c811bb2499c649927f2aca4a04a66928524de323ca948cdf19e634048688ed51fa63d44bd78f2519fa33ac6775705ae0a09fc99158279dbe5702c3cc25d03aa5a84127570591e6611424e88f52c2e09740ea9323200e09c40a48f7f2e0a441ac3bc27121d5619e3fc88a7117e226c33e867f1c26367cb509666b0d761ac6058af328f249ac9218a6b1e823d14476986728fe5bf45a7924d300a2d2c5b2911324a223d4b73911d2bda23f4684961730ee4b744bc840d080a33ac66d8cf930f223f4200840d12f24b7447a961718162bcca3c926b248629ac7a08f4511da51fcb7e8b4f249a60145a58b6522264944477943315025b9c88e8d0905aa115422c8449224623c430c81d52bf6609c74e92dd08b223c430c95fb11de1c0447681d511ea448c6058af328f249ac9218a6b1e823d14a3f96fd169e4934c028b4b16ca444c9289433150261a412e8c2124b260745a0985f2cba51d46168c432df65e045aa844908aa23d416a8401081a25e4b0b97df25563dfc83584872a9208cc138823104b236bc045904929715e0661088f52c2e115422492dd08b223c430c95fb304e07545829123080a33e46758c0b14d64474684922f2d7e304c61497ef30724984bef97809d3b23cc5ab96852cba51d492b983b168248bcb5f8c13217a5bec74e83110fda45d4b9a984a9d3b308447a961708aa1124c138459160a448c2028cf919d6302c91796bf182630a4bf7983924c25f7cbc0587991ee307c64d987911de1fb447a96170c320754c348fcb309657ec87988f330e23bb411c82331d9e432481a8e1b2ef961e64788b07272a112c22b97c12f3a5974a3a8c2d24a661e447787ed0ad65d9474e86fd0a92457c9db95c72ece1d542d785b110a6515c3e39872b0f323cc5ab9013039e5dfcb5f8c13217a30a4b7d98752fde30d4bf1827b22f161deb9388fcb0eb34d4c1c926124ce49b4a3d8d0119e25334ab28c931902319c1ad8fe118b961ce45c87c0b07723d416a88ed0ad61ba429b91c52fbe0c34c1d54b9a9720882bc0c8f52c2e609c66d840112f234d457992ab1efe4ae48358c5d090e319caa48c8130b6324c91692691e1249b4942947b191e5e04680587191de1fb4af686191f965cbc776961f033a065c864586f8ffa19dc2ea85e52cf160763329630b083126c8f1586dafde5c04b0e927f28a63762c35c1d530d623f447a81d504ba23b4c3388ef2dce57b4c3692dd12f20ffc2009841244a23dc09e96a10292540c99187ed0a0e61a4afd90f31efe4ae487388f3303a3f34979935f2b4e423c3de91b0b0db5c9c47e586b91e204f492e586991de141c38393b6aeb32c14bf6813d1c7160f61ff840d11ea57b40ea976111e218646cf983d11ee590cbac88f304fa3dd4c1a583d880260f2971c1d5263a5d8497188f12eb223ca971c25d03aa605c7c1814525c55d6630c8d9f0e921d1ca7e88f52eca1becbaa8e132fca417c76285e92cf2110cadc85d5101e6074bac5761827a5d82c33d0b311e961966708cef1a06434476a8fd31ea2618ebd78f2519fe618666d9288ab5f4a14ad7585f96822d247a4979cb0bb3204649515f9186457ac2dcb1903822c6a89accfd226961665a092291bb25b54a3b52d391e65b7c75c81e725a54c0e4619302b0af23cc30c929111e161566cf97e70e92417ac29cd0130a30d046fd52a791e6073cbee94a6ae8b23b41e18ec304d200dca4a919b28363b7c94c88ef290a5b7c9559745309e50fc75c81f12bb24a9abeec8f52fc65f74b04584f892a121c8f657e3ac120cecbf157678c425d9c79652d391e60a2c7ba5291a9fa0b8416d92911e5a3b0c95592d2b09b36bc955584ba94e46047768fcab0931a2c34257658ada5d9274ece9d0c424a4479694712ec95b0e5b58b6d21865b0ac23caf31bb251dc73497f5afea2c62c22c1452ff152de67c94b719f5610e58c94ab1635545e7999516b08323d416a983f87b23fe2c1ed27907c260ee7bf90f8ae2f5c5c8ba525d84ba093a9dfc365277d54ee2b78e212a7552b66c48d85295938ce71988eea79738a471093ca9f9f07a46c48fceab3f3894715959ea59b1bac9664f3b83aa568ab05ce2b0cfa582a927d24f1e75596eb2d8f3aa4a3493c9284f3facb649427e9cfd31e7d3d1e7e98f46adf75bec92e5839adf631b2b7fd6fb18d53bce77996fea4d749acb7f565d971e5972b7ecb252df960de25388fca0234044477567f85aa59faae9c8db2ba5435e1ad97a2acf759ec47f52b783ae4adabfcc1cb2ff15deebbd88feae4b5c9447657518ef25d42b98d73111fd538e71194e2ad375a6c47a537183c24dc2b6ed6dd11ed558e7109562ac9b593447855b5ab6a23ba908ce21242157861cd84a506860f6404982b90725544e7129512a6c309ec9b0533f9c524cfa962d2c511f1518e0e49462ac2f1104b0b57698cce5da2b85c52b2e15456e8ad88faa6d318049b455fbac9e57ea7d4cfa911f9561eac388eeac0b5814b6855adab5a50c2b42d6852da1390e72195e0afbf0524bef5279829249e293ed27d21ad485603b9214af97) (ReplayFast.packedGroup 6 0x4b4c1e1910ab017098409e980aa40723d421f9202a6634cc447858799e6e48cabb3c8f525a60f0c01b95ed2dce438cbb392d311ea61e40f581e9287e5ce2c3cd2d321c623dc130949b2646439c85293a6aecf5d9c0f581e9287e3f0abb3c8f711de1fb413090e5264647d4a4d96a121ce23c4852976d0a0e5b7473c92e10e5e3dec7338e611cc614fc85b91c12bc64662c08cc432dfd46f60ed92ab03b60764a1f8eb91efe46f2889c3bb07594b4e0ea8c0b15e651e49358a6b1e823d1447692d328fe5bf45a7980516962d94889981116ae5a14b2e9475248649349289767183e30b492988fd11e6127447a986b2dce44746849617202661e446c88db11aa326cbdb8cdb18ba3ffcb8a840d080a33ac67c987111e22c1c9ca84572fb25dfcb5f8c13217a30a4c3a97ef06b65deca97571591fa6044c3596e711ea23b4bb392d330f2236cb93587191de15ac47b87ed2bda61c428387010e5e569c8a291b1115e5c52c3cc8f3093a23dc47787ed2bda61e412e942b11e2141cc2a83ff244a526ca81932325e6439c7e68eed0a7e44ac8d092e12b4e3b7c849908f2b821e9c8d8585591ee23cc12e9879093a57b4a4d8e6d30aa0b6c95d585591de23cc12e942b11e2141c991824f21f2439ca818fe520523bb47709181040a4682a4dc36506ce4e82c08d6e725a623b4bb388f730d223c447e8457089623d4c35981111b60974b0b813d04b209cc1ad977b2c1a43e2c20c35b3081604612e91f4af6f0d3c7ee579daf3a5edc5ba90151d9e6042969d0b311e9618e6708cef1a06434476a8f4730c63cd2815d02923d25dac2f4865b20565302bb3c8f505aa60faa15c13d2855609e01b83c3233561aec3595ed11fa5b9c47a8037304e5d9c1e192d3114e1fe4a4d94c511ee23ccc3398552fce3b0c71096a10c32574c478844b08ae250c94893f311de0a2cb6f98572556566cb2797d721260ebc7c0847920425284064816f23314a4630c88f130ce229c71095d30d06389c479849d11ea0f0c01b82692c2e073c94892a72fba23bc9b595d70fda1514873921f229e467ca42821ca5a75d9cc13986b2dce23f49698f832dce57b4c3588f5006e5d9c96988f730aa3884c1388fd2eaa151c94c4f8391e6073c47a9617093a57b401b88f730aa38a47618e270786506c7c196a10c3223c4225845712864a44bec91752fba380c8bc89090332613c9dc92aa9f0723cc0e788f52c2e12741e180372bda367cbf394fd1f064b74a4c9175075e23bcc278e031c32575c484981b12865f62a42c48725e95d168708258a53323d494c96a10c3223c4225845712865d1294cc8f5078657b46cf94fd1f8546f68de840f1fdd5d16b0b82691d860f0c01b919923365d1476f929911de5214b6f8495090e3dfc95581d923c94b4e47a986b07860b548ba830d075d5f0e24680830439438e47a83c321c55d9ec13986b11ea00dc1e18f3b255e05140a4943f1f01609ec13986b11ea00dcaf688fd2dce5d9cbe188f707864b4abb3d82730d65b9c47e976711ea61ac1e19827006e23f422c97e911e2593c30c921725ba5c9abb3c8f711ea00dcaf697672bda60f4971576791de5c9c96e97e72ece1b5ca00549babda4b4e22c97e911e218647954f8391ea00dcaf68f8325ba0ffc20684012fce4b4ca4d4f8391e6073c47a9617078657b47c194e92e620d94bf88d9f2d421864bfc88f1287e54c475c57f191e6127413488f5006e53f4bf89499075e4fe470c890920a25f74953948504f2034c091917b1d7205849dc5855aece6152c13d86b2bda0754c1381d511ea61ac1e195a305aa45d40a28149061a4af2c13c8f72b465a840a281491b3e3dfc85250e385aa45d4186830f076e4fc487152bd9efe0edac35c8ed11fa5b9cc3592bd2f8661ac3fc95ed257a23f447b845911e2186447a8f2b08921154b7388a7298a23cc24e961703aa609cbac840d08de1004a53918111de60ecbef984d2a715d6647e88f708b223c4c3587f92bda4af430c8f2b2dce229ca62975911ea0b549df88f308aa1124b0b982703aa1274bef825d308a441c75c983b090e5524138903904b23d946d7808b29715d6647b88fd2dce61ac95e88a70ff25314af6845911e2186479581d52eb223babe1d867114e1fe4a6288f3093a23d4b0b81cf2f86188431186191e5a51c47e888f12142112c22b89432fb24a4477697e3260d5f0e45387f9298a23cc0e788f52c2e619c24e95ed1b3e3cac42994fd0e92574cbe19867114e574c45d88b510b2216caa388f3039e23d4b0b849d2bb211d41ff840d0802529c87c823904660f8c70080311d7209f47ba55d991e6073c47a9617093a0974c22827d228205247bf910721f2121c1f195d92a8223caaecd8352bb246f420894a721d65df481a554791de15ac38087ed0a0e551abe1c8f10896115c4a197d92fc609ec9b557e391ea08e4bf197c2b04f08e41199548aeb323d416a93bf11e61274bef9845306a3dfc8839541812a46841029540b0cf1d1c94952bdb0d61fe445388f511da57b447e96e703aa097495e88f730ce23ccb4488ef30f2367c429975929fa216c42c847507fe489409e95032646606487c909311e2439c9b08fe50a0e4dfc73c8eed2056609c8d05759adce44746058b8115e651e49358a6b1e823d14bac92332dfa2d3caf6986b257a23dcc3394592ff6)))) (q (q (ReplayFast.packedGroup 6 0x619c9ef81d71f8a439412a850326113cf65c0937b272a2bcc79e8f452f0623cc5aa947924d62d3c5b193852ff623f422888fb08b223dc6059475248649349278c1f185a494c66d813d27862a044778c9b1a6609746848c73301a23b4535980528665a14bc28c13217a30a4b7d970317024dec9ca8af31e7a3d14bc188f316aa51e49358b4f16c64e14bfd88fd08a223ec22c88f7181651d4921924d249e307c6169253027a4f0cc0698052d0a5e1460990bd2df630a46398cdb193634cc12e8d092c3249fc7238b072fda063c12b81f52f315c0e5a0922f2e062c1cbf6818f04ae5e640f68b6b2d2a5862b81d47724fe5c04c1c8c7f24ca4a3c9339565299a5c0c66f95292b5a4a0488a8c35186e5674a229082ac3333acb80983918fe499494792672aca5864a66952919e256b493998532501398e445888710955fde62196faaf6749b4bd94e4794d623b44778a812efe50ccc2ccdd9223e6162918d2311c8d4c2687393b711d95bcec2c8e8d223e3762c29cc35186e5874c29947aa6f74dec47e57e7a69e43929bdd37b2fce5bcc98488f4b00f39a487ad4452fe94c261b49448a24f1dac893537b91ee23d4bf396f306d223c4479937b09364c2485988ef2bde43d47f78401300e23dcbfb88f2b00f23b401b83c3300e433a984d763261223b2976d2972db55bce47a97e72de60b54a2856f391ea5f9c47f96f311e623dc3c088f10efe4bb41af937b1cc65ed447788db2bde384c6cf88fa9cc75024bb188ecade74decbf396f31cc60da447688f5006e09849a790e307864c2499190f92406466470d80cd1bb9398eb7988ed04c25f9c47988ff0f020d7c3bf88f5304e00dc1e18edf23320f0cac488f711e25ed487c90a511de3fcc383850727a6398c8448e52ae2f0f0cac456f3ade65c5cb7997e711ea5fdc479571791ee23d416a983eafef0da4bfb8315307d5fde9bd90b311de57bc47885070e0e43e47f993ef2fee615e7098e91239543d63c0877f1116221c77290f4af2b4e14bca93892f05565612e9224a5eb439c99156f391ea5f9c47f877f06be1e049bd88f32fef5ed4bfb57e791fa5f9c47f932711f55f9ebf3932711f55f9ebf3964f11e65bcc97a937b11e223ec45393df03ae19fc33e959518162bcca3c926b248623ccb79955516822d3492697e711ea23ec92488db17023cfc45393df03ae336c220892116aa2d8c6998e0525ea342464d911d160a2c3c478985711ee308422a912319d64964b8b8a6b1e8248ccb7e8b49270a2d7cbfd979d28ea5e146168c13282641d4b7d9839302a498464992672aca5864a66952919e2323c939979b28f63c24680985519f233eca198423308e508413a9322ab2b23b4b8b93172b2a23dac35c7312db95e565bc979530d55c5e47a83c32e2d5f9ebf388ff264e23eabf3d7e7264e23eabf3d7e711da23d4b308037028a4a72bf3c8fb11e65bccbf393df0cf609743fc88f530ae5ef447b507591ee30848919074b08f29ac58288f116aa23cc5409805308d615e4789869258605240a29340a5eb4bd4bb1843311fe23b4bf393df03ae19ecad152919eba444aae9c3dd21f55f9e45388faade75bccb735025a6e6409295dc25d26e6093ac2ac8ef15066022c35cb79270a5114c35542ba52a5642c3ad4e11d925a92729c53d1ea316e48e0555791de2a04aab4fd39fa63d42996c8f711e24cb427f8e52afb34384c0557b398e652cca258c932fde559463394cd18f633c464797b2a5eb4c9c47d54bb86b652eab98c0391fe145262a19148a3db073ca78578dad7e5e3491554bb87ba52ea6fecc8f1e4d506e0ea980ab0e309ecb2f5715ab1e30b29abd2ed26ad5ca60a39728aeef579c540580996aa23cc5a08b0515e629ac7a0923311da6024478501f952e407c54a55df828e577ac04d809245e5dda729ce5323ad52ee24f94ba9fbb07547ee5327ade64c9a984c8f505be4c2279ac665267a1a127a3cf471e695d9e616925311ea3ffcb3594d1274a5afa78ecc0b11ea5fbcb808c35186e3c7493f586ba9265e0a7eec3471fb939267248ebea9f353e4bc252d38ca2194c485558391de23c472495829c7723bc2a487ed1c763fc298ed31d12f25eda8a8c97922a1611e9178dd9288a611abbbcdd9274a5114c238a97152a42fc07c8ecf2d494c9e47a93272eee0b6c17090e0aeef5ddc969532791fa4c9c479849d11ea4b4c01b83c3240661acbb388db2bda5c5422b894330e24b74200941b29fa0b84a1f97d71efe110c1d8906b231e37f447980991ee246040c3819104ee38440bb826f1211506e47a83c31f8561c6bb3986b11b6610447e5715adce5c5447788f525a60f0cc3597672e2e23dc99388db11aa266c46c95ed11fa23c4380850720523b8447788f507865c5c47b85070e021fb4479849d006e480c13496172f6e61c4957941b233647b4200943f1f8547b647991ed2e6208148bc91811c363bb497a90dcaeef23d41e18fc2a64f23f4c35976711ea4b4cb8a932708b223dc46a88d9078600dcb739777255e3f0c170943f25564b5abbbc26911de1fb437e85492eca4edcada93bb0a0615dc2bf85b10b6616bc82f80c3010604f482095970f8e43c47bd818728ae208cbbb5327ae2a23d496983c32ece5b9c47888ef2bda5c5c47b95ef264e3f0caeb94fd2ea31fecba8571791ea0b54b8b571591ea) (ReplayFast.packedGroup 6 0x5afaa73c43d27f5419e6c78d911b26419ac30d0db30c233fa975d2eb087a10da9b5c8ff114e4daa977d2ef2f92539a876c8f3024a43b2bd9c70126294dae94a9154ae8b0a0cba2515991fe45548ac81d726d54ae637e867b2b615cde7e89154a21f23b41349826a703026481657c9865a5f22861cfff24bd38ee43091689da73bb48d0533b84e64ceabe4c2ad22cd5d6e9cb975b284d5d9e3c6878f2969573681a95cd1d79433e8a3899321b950ae47f88a7285556c637595b09c0b0a2c479557591fe19ecaba4de782aa10da6f9cdf31bcd405e0239016a97b23ec81dc85d0ff240ea79ac423083e24226f3cde723195566aac88fea8f73af47a980470655552e8e6890a9ed73dacaa553bb83b24b5a79ed3952f055496a928cf8b027076c90d57d7a20a5232ae6c07d2b994fd647e849b27e940b6479849d024a4322a30c8f3093a51829c6cf452f064e34b7e50df8dfa437aa56c8fd093652b2793cc732b5a4a3ca948f272059539e83d80470666539ab51c1550506565a984c7f9298958761af93b0aa9b22cc2ed954d0a6e1ba47708f6f22f1495660f88f724b2495461a8c372c3a30b43b7947529c2619e5ba965cb09322cc2ed98492c59387e70f8eb89fdf1adc856537ba6f63fbc22c88fc9fdf3fbc9bd986726125a8cbeb98130efa1de41b4964f1a123cf49ca88f311ee307c3a48e1311ea302ca8d88fb0ffa4eec85288f6a77760cc579947924d6490c5358f411e8a5e0c5a7924d11e62d545b1938524a223b466d88fb19361dec69a911d11de2a04c0298690dfa1fb42b594332d0a2c1c9db93bb1c6659743a7942728ea30dc616925718865beca3d88fb1166176c37485371d463cd2a3dcb412456304c61497ef307249849338ceb24da51ec6808cf1299a55946498c8118ce1ecc62e94bd0f321e5c739903ab0274c9c47d57d7abda4c24b51964f1e7a5f5cc33981306d24b6447d5813b0ce4c9c47d4fefa6f63fbc22c88fc9fdf619c9bd9761261223dc7f78c0b15e651e4935924326f64e545408f371e8a5e0c5a7924d11e62d545b1938524a257b479e98672dce5a8c47a88fb2c9e3a543a498131a6a336c64d94fd183e381468488fd19d6115c24d9727219e1014476980519f25a14b2e94752ece5f2447a5767968248bcbb38fdd18b9604e44387812fc93fbeaf68f3d26125b9cb51964f2fae619c731836925ba23f424d8feead474decb51845911f95a8e98498672d460da447d98130f5a1ed43d98c9b0ef634d43bc911d26f64e545798ed314d63d047a2978311e62d54a3c926b169e2d8c9c29243249a23b468495ed1e7a23dc60f88f51816585c9288e3b29fa1d2447e951b0896115c24d97272186101466d983319d633e44778a81300a61a4ada86fd286616acb428b0727023a34b84965d2d7e4964a3a8c13217a30a4b7d97ef30724984933926d28f6340467894cd2aca324c6408c671fba317271dc8ed06d24b643bc877d1e5a5f5c6cf885910b6236447b87ad0f6a1ecc47997610dba1b544778e3b2b6a443c9c0905727b639cc3929737115e473ac09d37b3026116447e5813abda3cf498488fb30ce5a8c1b488f718164dec9ca8af31da629ac7a08f452f0623cc5aa947924d62d3c5b1938530262d045a48b5f11ea585c47e844b08ae4ae473194fd21862dd4b2e9475248649349288c1f185a494c33d87810efe384c796874924b623b412e8c9b18e6342409e97612c864b2482597b3272e435c67c8cfb105a4f52bd9d80519b63174ba4944b19d648bc7ff8c432d7e497cb7f8c1324ce31fc61497b2a4b717942ea95eaa1872dac5b690c30486496a95cd86711fa126cc098b4126f64e545798ed314d63d047a2978311e62d54a3c926b169e2d8c9c29243249a4c24b51836911ee302c92888f51936307c6848d352e4e10042028cdb306633ac67c98052d0a48bcb2e94752ece317498e83bb257246f4a1f96e2aecf5d9cb35959d2d7d604e79e8ed311da619cb5188f711ea435c9bd88f30dd214dcc0994fd238a381c47e84572f91604eaf68f3d2612619cb51836911ea4dec73188fd093604f412e81d520d609641099812af93126c74a86e90cca0da409e976103aa23bcbc5977b20d6424c10997c8a9a338bc2ef8f34a7ab5d849ea8ff321f15e2e3c095b2ac8f1b7c370884a9c771df43bc8f6b11de1bf471d4ed39da60984af68f3d26124decc3396a306d223f424d8e6311ea566c01b96472f1650fa769d4fd2b355e2e09e978aac8f04ec6e38174a33300dc1e191989cc71e043bf8f2d1cc55a8ec33932711f54f5647786fd27a94c269bd845111f95e2e13097eb03d65e2ac33d5ed1e7a23fcc3388db26121e043bf8f2d1e564dec47995ed1e7a619c47f9309134e23f422c8c1f11ee33ac3bf87811e5a0d7c46d8d090cf634cc5aa88fb19b61fe46cf88f51816214c8b094fd2b365ed4579947924d6490c9ca8a6b1e823d14bc18b4f249a2d8c9c2925111da19ec3bf87811e5a0d7c3bd96a304ba22f445b885b10b2384c3a48c9b11de601437e95b327b65a1409e8e330dca5974825945728ea4b1c3f48c2d24b24514b238c430e9e13f4af596fb1da6509c2ea94d0a6133cf447f88db11e6492447d5867a6f6114447e4f3da6f63cf412e81d523e93cf647a937b027a4f0c47788ff04ba23f422c88f711e623ec4538f3d0ef6)) (q (ReplayFast.packedGroup 6 0x5546a2692952bd6554477088f3094a07248c095d91dda43e47b1c3d91ec561eea0488ed05be1dfc1af87812c0219cc760856909de4c64adf83b507b2428c47b587386be5ed447a568b86be5a2cb8288f4ad1723f447688db0bc219c437388a90a6e3dbc3c0877f25be0d7cb4586e70ce215aca8e96312f6623cc87388f103925ad2b45c8ef2f6a23d2a29d11f28a623cc764968b1d793ede47890ff124e3eda8becdb51b8245f2a06c1d52819547633d951ca2bf0524ae1577d8ff25df277ec8b30d721f5c41391cca03b40747648efc9c2f0f749604e119bbe384470b8908ae6b0ac41cb838aa09359a408d8ebcaf03439c37d82509d3b3ee4a624e09868e45529b5c8ff0efe4daabbec8a91c395506431886926a53c0678088fea1d743acaa088f911f660b447986e124920d6cbbe52eb85be4baabbed77d2ec223ba6f3c2df1bcd5df62b588ed2e0a23d2875d0eb06d25df447688f52e0b0b7cb4e577da1d615acbb088eea1d7550447c814b11fe1dfc875856b28e223bc76282831e2e097412c81d3252d43ae476940911e95506b8f88f49eef10f47bb984c9eeb061c97d55ff91ee0f9415c95fe9c0323ec2f0885d1d453b7e8df93d71dbe466aaecd0e70e0e45e2a0fd41f1d79551ea8190e49dd313e477457e3aa62512a9dbc24d2c824edaa50c8f906865282bead7d521914ede87393b711e54286bf7986d0ede30d2a5cd5292006323ac14c093305142d647f87f9216936be45f9786aea31d1cba8515191fe454483557878ef61fe4bc35039aabe3af2aa4d10527714bee12e92faae4f23fc1fb9726a20f38ac71381152bd623eac22cf79007623d2b4cc56b2d320eca9dfc3db1de154e647f944d2add61360a093ccafbf23cc6cb8d8f039241f2c1dc1c904be5062a53cf112fa55706ae09759a61a46528a9d0131cd223ca99cd1050a0e4ce48a952bd87ba58d2b4dd04d2d353bce7798b1924d651e4579894d1635489e47e84a7118955ce47c834b0f113c7e47a803b1e3d4bbe97788f6aa9b19b4aa64e219c4255cabc5c67b2f1561263339848af1b5e34c2f4e1f9e22387aad9c67b2b653fc67968ff09e633cc491358159e626052badd75b11f1534671b94d0aa773894a9d4dcb839a372a8cfc671233d5286a5088f89bd737ac47d501ba03623c27aac1db1ea95f26be488f6af6715acbd95199a33223b286fd0df11dd609ec1388ecaf6f5edc47f531da63a23fa7eecfdd11fd6106c2088feb03b1bf4c0e4f2b887a3caaa36c40103ca51b270ec8ff22c226a48aa5507aa0e23ca867d0cf11dd38ee3788e3aa42b073490a57658efa5d929f9c77d27e53f3e6c28fce9dfb3bf46435855b0aa3cf29c6d38d2b895c360f0970cac1b583470e550daa1a23da8bdc081299541466c98d8f292554c66cc8d9529255fe62528388afe3181c85354e9806e4a72a00c8f1027a505a971d0e70dfa4322c1ec8ed305e4abc75c57e991f20a9c1cb91a4a3cb41b445496cb2949606ebe282309c333e2cb474dcb813244826cecde51b3a372a6d2d1671b4a4592ae4c8ef01365722a4cd84711e5613e3fc96ba9c0741b48e957ddafba23e2b2ac8a32ca94a6645788b112155d567a98f82ae6f5cdc47f5669a1fe368cb344f8391ee3e944939166a90b3bb47e6519f91b6519a9abc5e30baa4d5aba7ccfd1a665d3a847c8ef1f9a14fc84758538e064dfaa11c8fb0ff252ea77ecc8927263bf280aca6d11da2a04477901528462c6458d939d30a65f2aae7c8ef20ae3afc29f9146ad370974b4d95cea0d323bc280857320d1487e33888a922c137d66fa91a4afbb0a948e950c591e20a0c86256e585d25b92953c77b11f20d7c6848f5711e9527e47c84910752527ab76c7492dd9368e87f8da31e0d461e4a39186a9430204810c39b234d611ec2388feaf7b00dc47a51a991ee116402891a92bfd50863fc96cea0e341c44795847aaea26b4a1e4dcd9152458a6f5c5e1115245b2782cd332a2d3eb646d944e9d373a6c75291b0a9db53b47d6916aaf9b0204be654bba0da12348b0504d8392097482655f591de0f741ad88f304fa57d4a5d809b1e0a37ac6e68ebcb0ab5e0c89e95c4ab53097c24681d52b515e6e88e8c5eb02b489cbc24f27a4da3c9aa09cc912a513cbe47b96031d7a3d4c1578f2ea1c7020487197ccaf3b09a4ad44dbd9b7a438a729c8a9252a226a6eec09723413c0e04b8f029c37063c0c69164a35325a48bb555f9b8636d41c64f9f9d723e7ca32955ea99723e4a6591a8a1c723e46e294cb21c53cf691f88f1160e2c3c79e5203969251645b29384a1c737146de91a8b0a7193c0db88f09e1f44142838f0ea1733c4485c4ff19c263fc292dce2324b544561ec82b91b714a0647694af11ea059c1e19494ac0b0b5447a55dda9065774b1c52279e8248fc58797831696489cb02985ead2b10f447a57ed856e42e2b6ad0d12da9586642e884c9f3323cc37e8f98ae074a7caef9296b01b33e467d9397084e52ca703c8ef27b656d28e2c1b100663be2b35ceb527b55b8e1a195f2af1b48a4bc6547796ae51da8dec7ed0a7e1f029eac3db07a65752b6ad23d24763d1aa01c3c928053d566c18f5500f64682aa5c3bf06860eb280dc1b1008e406a9bbc27d26ee4c8a87ed0fd2a9548ae12f81c92849617e7a0923f161e5e0c919901530be2d04914922b2daa) (q (ReplayFast.packedGroup 6 0x51649c28b632ee22d52b1dd63b21153e26478813d1f113a167428e7d23ad627e2d887e9228d4bbe47b83d925dd45e647981c9047645e29d0c25d27415906a3296409ce33d7c73893aaa37b1f248de57bbaf7623c2c4ec445089a2422c4dc8a711f545ee7c5917b1d795d0eba1922ead7f2d54916585fa866617cc0e96be9ba7374c4794dc591e6024c6e2917ea4af3e244784ded8dca1bb44854f699b1a361c47f83ff1ed13e56a7e964f085a41ba884c8f111fa44247ca8ded28c158f613184412c794eee20093baa4a7494c92b96af1859521ea4388eea7d33fcc1ad93e8b1333d0491952f191ee23c4283870725e24b82c4bc549312b1fb42d45767824a5d9ac49c6e90a6e22cca685645ac2e5912c48c56f0ada556ab0dd61b2f094fa694b83aaa3f32c3cbc1514991de575c8a48eba9dbf50fc1e183acaca31a5c34d9028a6af388c7138e2b0d024d5abe1c083043a5f0cb2852fd8df64bf2806d00d2b7e3b7a6ebcda31bae43fab5ed2a902e606f4b605307a60e5af2c47c3910716623c8fc93e911dd623e7f992e911e562360a592c32bce23cac45c27104fe2422c44d1e90d3a475aa56c8fd08b252b298cd0d5263145b647d85df1d0e1b0c360945722d961fe32591b8a2ef2d8c5bc586d904620a44855319a63261b26e2cdb71b8a0e327d2c8f71f4a45dcaf6987eaac321b4ab05887a5be4ae270cc3431c31508646d9420af930f64be4575587b25d52c42cb41202648b2ba0ce2d2e81459688294fd05720f6422c875922c95d067179740a6a72c1c4788af326a5620e33d9160a3a741b4b6591d2b10323cc24f96acad7f23cc5ab96be9f8321747e04fe990ba3fa2c3fd4fd05ae367ac3ed43b2c7153be24d94ee9fef3fdc47f560f86860d6c1af88f911fe236c9244f89823206b47db4e4d91f20d0c1dd97e8a0933db447f4ef79dee153ab5cd7bd2c9e5ae447a546191e604946d19461205a36dc8245849806a06c40bb5551a2b652d48b5964f25515486a9088f2aecf5d9c4784e7391f61ff473991ce9f7f236c47f530991b64c22aecc6e92b655d9e22c8f06ad735ae48ca4fb185b623d280bc8f71ea6116480b941eacd736646ca8113254a5e628f5c1b12f3136f647c9523010236f48f555ebac9e21749645349865a4d228cad64f2f7a46528a7c8ef0b621f9c8a7504f8bc218c2b5fce8d20265afa990d32111dd3a261539174aefb5df447f5645abaa542a9a9d39530bd41e61ec9078aeab23dc16a97549d6b183cad84ead91f23e2ca655561aac223c298dc7872635374e08c8dd2b0e700ec31681749f8f5ecc4784e7b87b25d7c47b54f3806a53caa8bd5652a523b9ca8b4e49ac3e3922810c8f900fe40828e1cebd254a00cca6c535b84d2412c9ad94d8a7034e04479537da6fa23f298cd6af2fdd514e61490a1afde428461b56a7ad4e514a9a4c2a722e55a1e2529468a52b0f0c06150df91de1fb486f4ff789363fda844c8ef0a0e4222b45c8f506be5a2c94a96870efe1e0487487f910ba21449a4969d28920b8416d88f710da23c49b99438a6935a2c3bf87810ff25a1c9a490e910ba214447a931905aa4e8c47b886d11e20974a2053198efe5a2c3c087f92d0e4d241af88ed11ea5ed447785e10a6e221445486ef1ede4e6c874885d10a24c641d683ab21322644a0183bb07b23e5c8e188f71dc239ec279886d11e23f1c392933d30e54c663bf968b0f021fe4b43934906be23b447a97b511de22142f0939b11ae43a442e8851216222a498c95bf0f261f841da881f1fe60f647568eb511ee4d4c485964510da23cc744914f11e223f40e48eed30f54c663bf968b0f021fe4b43934906be23b447a97b511de22142f0939b0a6e235c874885d10a242c44549319209e13bcaf58e7b20ae1c9440f8ead2cd53f1e40f908d1d523f1ac3dc27b21d95a1e3bf87812d1643a442e87f906be53f4b4388852c0242bc7228e3d11ee23d41ec987aad0f53f41af968729fa1dfc3c090e906be178445488ed0dde14dc7b788f52f6a23bc7d8976706be23b429b86ef11ea5ed447785e12736235c469885d0ff222a435b86b50d7257642f088ed27361ad435b835f0a6e1bbc47a97b511de53f43bf878121d221743fc88a9075a0eac7df8991280655441dd8ff33092470c3478e4d1d7e1c9440f8ea9210d5766b928ebf0e4a207c410935327b657627d8c8f303923ec41af94fd2ed53ec67d88e3d075657ac7708f8921ce09ec47888fd1ec61294b075687ad3a23d2aecc7e1209d5d9ea7e877f0f025a2c874885d0ff20d7c2f090af11ee0f641d995512ece23ccaec88ed27361a44b439072abb30d7c1ec83b3078623d2aa8d4030efe1e0487487f90bc24024af58fbf1c7a23d41e19318aecf53f41af877b2d1621743bf878121d21fe485788532bda3b8447b83d910ba1fe445488fd094a0ae48c68da52bba502c6f55295ad16236c3fc910311ee0f64b6794fd06be0eaac3dc3b30786500c98c587391e609ec0e48f88a66b4dccad1568b86be23d416f83ad2d164cd4478815511ea502447685e130e623bcc3d939b0a6e1bbc3c088a928060eec7d884ef09e64a547f6827b11e64cf439290871d525d9a99ac5e111ea502447686ef0a6e22a4c3988ef30f63dbc47e877f06be1e0499a9551281223b416f8e231d8215a427793192b7e0ed41ec90a311ed) (ReplayFast.packedGroup 6 0x5efe75c80991bee08148c04f7191e607847b897bead0b43249748ff306be43e447a562f827a58ba939d30524e558bec6a877f0f023cb4445888711fa23d4b17968507b60f4c9d998d7110622344d3835f2cf257b42258e6329fa42f487386fd11e639b40f086c92d6a384481f50bd8dc642f4136937b1f860bec7ba8176acf323f424d9679024a09ec85e918b0dfa1c040f09460acf323cc37e951d04da23ec47e849b03aa1214479986f07b60f4c47e849b08e2096413996791dc23ea48ef8e0f0706591479a8ec5287e083c8d04f359f865a741e088ed1e6a39ec3928e72acf359e4b1691dd022a6004b22562f82821144c5950bd84f61b8c09e826d03c20962b42c35f21f223d29d9d8d50ad623b4762835f11ea62e476f4f5585c23d52c02c35f11ee5b6e1ec9605075560062438249043d6356c6a813d1f656356b3a88f131aa635c441888b110e1dec4d387810efe0d7cc0088fd11e23b94579947924d6490ca7e96db15023cdcae28b4f249a34244788b8111ea302cb4e8f3f300a2d2cb5597fb28ea494c9d991ef10da42bcaf788f316ae0784b429785182642f4b7d962f11e221b4af788f303c22d5c283969d11da50cc53596db1502126c5828b81193631cc04c8f1521f23f0cc1f93231bfe31741ed83c1183e439c13893612dfe30a473c8c7f24ca3c9c6338c7b11f6537c675885b2b1a324cab28ee724da323ca948f3319e234048688ed51e8e5ebc7928cfd19de336c66f562fac5e361c9d0562f91e221b4af788f303c253f424d8ec525563ae470f82b7261a0eac7e1932307a60f6c1e090e704e258bc7708e731e6a3baa9d9d4fd307e23dac00d50111ee60d4c1f4f27afde5c04a25953124f949ce639928f2aca533467892732b5a3c9c941952919f233ec9cb9863281660027d9c25d1f6563563bf8887111663549d987811c265404478813d04ba075412753b391ee5814c1f88f6b1ab6354a2698d71116221c3c0877f06be23f49d9970d0296439c71c570dae1a5f9c1ec83aaafcf052cbf3970d2db6140c479909927b23882bf3c8ed2fce23d29d9d3b311ed388684c850307ee052c47d88f5087a62ccc268e1327a657b447895b90fe21fa49fa8ee51c42592c9a683b9078262ec42c885b0cb207044858ed731395c3616f88f4b1ab0d7cc6a88fd03c2127c93f83f7029623d416f843d31661114b8658d59116221c3c0877f31aa384ca8088f1027a61c2c6ac8f506be23dc1ec90f8b1b7113422296f8ae1b5c34b0b84872cbe09fcb7c58d79116221c3c0877f31ae636ca268ec131aa51dc0f090a32b3223b495088f0a8ef23bc85988f4b1ab23dc1af98d4b1b70d7cc6d888b110e51dc47a98d7111a221c85988ef2c4e60b47e388eca8ef182cb3a9476b1b7635447b58d984c2609ac6bc88b110e1e043bf88f331ae23b4c6c88f531b6621c85988eeb1b709740ea9675049e0534a3b58d986be635447b58d79116221c3c0877f06be635447b88f52e0a43a4a3bd0af10ba23eab13c8f52812589c47d5599a1d243dc47a9409216656644765803892e600a914d22928ed63561ec90f911e93d561df82db006e3d62736c35b1cd936266c48f54ac935b2c8f296491d7151dec2c94769b6311d41d64f73af3a09a40898ebd1ee636c2a52c08329494ece1ad93b2b1a716642cb91cab1a353f470b88f4b19f23e41a197e89de3128477858cda10e500c1da58cb98e650c2c64cb19163641446fd865d318f4e54478550fa0ea543cbf75829846e0e6cc1458c583ae07249ef88f2b1870bb4177843531864dcc12e824eb187236cb9388fcb18360dc24d9162a01f23bc048955f201d62fe47f835b20d53c566c48d831eba3c52b74c6e90a6e5ba293fc3f709095c06bf797012d5e49fab24d6492fb962f647f8787308d41ee0eb90e70d2e41eac5dc25d20c13e7e75c80311f3d62e64768077221d62de33f973eb02f09a447f93710dba1b5c980981711e205240a2886d1efe42946cf88fab16b3e0447a51c9892609ac1de91c8b1670b7c21b53f59fe60eca774c4ed1dd1559eab393f4b1630754a7750478106411aaa1c8bf1f8a45729a6c5e9132e4d32b0ad615132e550ac57c8f111e623f42289108b15b57b4882875d1e1962ae16a983ea27723bc1ee913a9f2f17a47cb50438d7a08ec47953cb990e1f5464454ef868e53ba783d5ed08a2367a8c3d1871e0d3df661088f724a649647be9474b06b0b5447a5055840a4c1a90ad215287d3c3647b83d91e194fc609e93c2b0d7384cc354db18066030ac52d38d28f23d0453598a511fe36c47a1835b27e25c9c47e53f190da1b3436590a51b3e23ea6d8c6eb281a6282c52d8a5271a3cdc540921d11e962a69b9921ab14b4e34c528f4114d6502447a58958a0e6252c52d8a5271a3cdc540826d315236c49c68f4114d6629447a83c327464fc26d8c26d271a3cdc5408f4114d6629447a83c31b62236c98b858120aa23dc436980b306a360c6c494a6b06b60d447988fb279657bc82158a991e23d0c37591f52786074ca3253f1a71a3cdc5408f4114d60ebc07093f126e536c612980cf01c643e4aa380371b62030ac53c3dd06b20eaac52d8a511e95c8645b9720b14b4e347a08a6b07860b6cc52938d1e6e0f7454058a586b20ecac51c7f9215d58460769610b14323c4582913d23f139f690197faa117)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c3838f4114da2a0433293e3aee2186c0a481452c62236c90a88feae735ce4935923f1e6e2a047798b0530164e8c9f157399cc6490cb9c8e632eee2d04731922b1e7e49445c0946f28125272a37cb55270a5024a3788ff220623eabbbc8f322123cfc9288b81202a2d3cbbb9142ae732d349268f3f24a22e04901973917024e94c2a96a3247e3e5c79b56a3a02a6284b519280b0ab236c47f53a595023cdc91f98a1274a23fca049280ae734054b9c88ff30aa4b3433d86eb15063cdc91f8f3d31424bf4875910311f548463a49210ae736154b9c9463202a4b345418f37247e5d84c505739b0aa1bacb9c860f2f96615480a914316aa2d8c5bc81d516da4adc3078a830ad61bf4ad886770cf21a1c70992112a3e5584763825f2c7e5d14b159464a56f3cdc91f980b31415f2e4778a812f9615ac95b8f3729fa3cf4c55921125a21c04479951f0ff623eaa31c8ef150215ac79b923f1e7a6284ab49462aac355844785739b0aa0b7cb9c97cb8c1e1bac4778a810ad6482495b8f3731563cf44798b55289e3f2c5b1868916da2de2a31d30111e54e9646d8b80a7c70f0c7e1563f805e054c170963eb0ab29b47a0923f30aa6284130982714da3d0491f93e3202a4e94980946311fe440c47d53a596aa2d8c5bc8b6b274a56740f797cb1dea602c54055679e6e48fa8a1c8ff0392097cc558f371502450c0a4814524295dde4799777220623eaa37d409250251bab54cf371e822a0cc0e8a6ca5030f0c9408f371e7a21b47e1835b11f653f496c97f0a5030f0c5418a810506565c0a981511efe3e041d8943f01b6604aa37c8f1314248fc79b8f4114da51bc7cb88fe9d372d3c74d549d83922d049158f3f17021994373825f1cc6183ca4e922b1e7e2e047319281216623faa4ec8ef0dfa0f0ca4e910311f55276a4e88f12ac223f4349931d11f623e42f088b3006e3e74342549d84be23fcadb949d02a63e0494f943e9d372d2cb55528191f6440e46d87f9220548ae5a08e632766601491581c92502199446d8e9b2eee51bc5368f41039248fc95098a09d373cf479b8f41150629b437e8eb4a50323fc94098aaa45748ac0e4825f15023cdc91f98a104f604f412b52118a064842ba5d29f07ba3c441e1943f07654a067cb8f36b15748fc95098a09f2f42cc54052159f023dfc90a546f91b61b9c33292fd0c1e51bc2b68f9721ed5ddea3198a1247e5ddc79b501591e62d5c8099176a71b23bc54094671e6e29b49c6923316964054aab549d82a256da9b8c8f316aa447c8bb56a3ad4623c45828b0f2f2a4dc45aa8b629cc723dc16a83c31f8544265ab88f32486404c92553b3a4862d3c9265385969e2d8c9c253e391de2a0c9f18ef4a4032e0479f980504fa4802c02cb5511e6490c925924d223e2d045a658d59d92588ac6bd8d711de42cc47a58d7b1ae222c44688870f021dfc1af98d5300a3cb49d9944d2bae384c7f885032212439c371824b1cc6439c7f895d71e5a43dca4e98ab11d9398e47882831cc6439ca4e98ab11d9398e8578e632bda4a042bc88f52e964512940d64f04da23f424d88ed007205dca4781b1030223ec94088f51d363af2884d805276651342818ec131aa1dfc3c095d71e5a222c446888706be442438096a910da43dc0a5826d2ace0754ae55567ab723b84ab3825903d207840f5929711e64bb4c5a83ab2e4623b2884d3b3289a3b04c6a877f0f02575c79688fd110e23c488484772d0a58ba884c8f1027a4eccc0298d50efe1e0470995d71e5a221c0ea968511e64424c5795ed1cc53a6e1e18e7f9bd237cc8c7549d8a0615e447a82df216648248a258aba81223d2b42c13d2a3a09b412c562f88ee4e069c092aaa76763543bf8781300a223444393b32c5e11dcb42962f11fa0d7c47d98d50efe1e04796888b110e60141fb88f52fa64ecc44690e70dc662ac87c8ff3293a141c4368e7f25a2521c8529643212623b4a0190570aea1c9474d908ca93b1dec47e962f11f663543bf87811e5a222c443980507ee42bc47a835f111a4ecc87398ab183e092c371826d31ae2bcca3c926b24863b14be98a811e6e57145a7924d1816593c6848cdb08ee11bc67588f1160e527413d8b4b2da223cc5aa96ab2cba61bc5af925128ea49546169849272a5f4c5798c9b18e6412ca59944b18865bec92f926730be6074b4a88ecb0bf512c87c8b4130be50fcc5c975f1d9e3af46d996f4b0bf43e47f98a81193631ccb4e981911da29ac62e943330be5d04b7f8c132f2e31fc614922d24e55a1647e83ff2d0a1c04b54850710da09b412c813d2a0656e4af797aaad0b23c409e92faad2b62e476f5273afde49cab17d8d50efe1e0479698051116221cb17964f2d2a42bab17d3b331aa1dfc3c08f2d300a23f424d962f11e21c04283886d2ac257bc77088f303c25a14443888d1116635cc6a877f0f023cb476293b32c5e23c438096a9300a5b0443695ef2ac23b848c588f303c223f4736826d06be5b6c24d827f049609c4bcf88f303c223f424d80991bee08148c0579faf3e63543bf87811e5a4ecc478980510da57bc38095611dc223cc0f098810a0e3b141af90a51cc64fa4b62579f91da122c24388f521f243ccb7c8ff32f3e080cc25518b91e6078447e8e6d04da126c8c5937d1ee2092cbdf826d2cf207140de92cf1d7959e60bb803111e9) (ReplayFast.packedGroup 6 0x23bc145938eaf972d5cbe588f2a6f30b54c1f50ada67a42b2959d5eb1d79461e13d8258ae475c8c88f9866ae475f1cae252919b1a362ca1f9290a15b42b475f5831afde60e295fc2db257d5a9ea2596a6a703304c9764f81a4023e02be5d7c72f9552b686a9700a62323bc1ee809b262157fe47b95ff11f95a16b4288f9068618dc88288f5077652b447d93810dfa23d4873983111ea23f446d86fd11e623e41dd834321ce0494b919186b06360c447e538191fe236c37e88f321ce23f40929723230d60c647c8343303223cc16d82e130624e0495954adad0a23e447a83432f6a23baaffd5ff295a4de2b42c8f511f65a1437e960f2f6a23bab42c8fb11fa18dc873910511e60494b4287050dea264c2ca859b230e116447b84fd0a0658bc47e86e9316a23cc25288db24261fe4aa688b311b61fe495b88fd08b223dc22895ed11e6049429b86e931ae4c9c9869301308a44fc8fb87e11e3e13dc86692271d5e6094aa85227a8ae489cba897e4aa9b4daca9c8f2d03925532b17c6d511fa439c092918711fe0d6cb17930111fd58be89f93bd2e455a16479910511de0f7404d9310ae47116447b86d121263c1ac5ac8f3094a049445985370bc245e434252edb14a5bfa889c34322254a8e16f83bb254546a647b82b907ca46a2c55c8f925925fa4b35848d22f55f8e9178dd9181623d498297e3219558ae3809486aa3f3d7c7328ebeabe32c1447896a91e9657c2bd6d6a92f594ade83998d711355eb658288f1150223b453594331e9647fab53d6a72f595a7e4798b5720265a7a80ed01d19bd5f2e5af9463a02659ba875cb412ee14bf6a8788f49e7b44746398c7aa75b020c9d651ad91fa3ae495591ad03263ea2940d7db2dbe4aaa6e2c621109948ce8829232abeb23cc0f088ef2bea09f41ee8dc4a07b500c1dd903c9f2f524cbe35071a7ae44e475f5349a69223d29f0c6fd27c1483e0e6920eb1b363644765519a45e5ee4a8c97f4a5974b2c47f563791e658dc8384e4991de141c7249486ad4723bc2b59058a3ff5f1c58d8b1911de2a048ff95f0b0ab050421e92c8a74b33e44158cfab16710f4c5955ad98e656b28a1c8ff1f72611ab84d70911ea448c47b5671ace223d2a1ec8ff0f0a50f2a4ed7f72d5e5beac50cf4131422bcabe6c2372f995aa658296a8adff6044b7f96afad5e30a2a37d0e70e020932af8d7c727ee3d12a1dd59122aa075c989542f91e6026c9898951285d5bf647e96fd05060d641ae94651fd944be9bc832aadfb0d0c47c835b06be5bf447d88ff11b61fe4897849b287655acc60512fa4924a6c0eb912eadfb0494479960f11f53d067a097832dfa57c4c4c522b85060932ba5c20d042a466a8c3d18711e1480694f943eb02f5ee4c0f50a791de466c061856b0b665bba8f1d1e311f64b7485353e39bb2524cbdc57719cee59bcbc2908ba026422a80ed529203a323abcac8ef150250cc7a5541ba72a5e0a960c3d905aa4b02c02d3952f71485609e9870af9323dc16a97c8aaaf06c40d69078a467014481457fd89360ae4bfe5777a2724eaa74dd78d28b13cdec4c97b8a24f449c99e508b96aa5ee29c6c2a511e957164798b5720262d7cc33546d822251b2b54d567161e5bf4c508af330f1631e7a297c715e644f4c634e7da48e39f2b9ccf492f1a49349b89738a70b3d24bc6924d28b25ce2bf0d3b911e93bd6ab38ef4adff3114b7f5839988a60e2b7dcc452df5494e6219838ab1f563c92958a5ab1e30baa3ad47524a559765bb965caf0b2ddcbc24ef39de62d32beccef3169d490e7799242a4d749ac5a6578da4d62d3a7a4d26b248554b6a968f48a45f54b49174f45aa5a2d2a7a0cf411e8948fe7a0923ea2f745ec47c51c3827a470aa0fd41f11ed5e2e3bf978aa20f60fc47f5543aa8623faaa4c2e12a91388e71191069e633cc4bc6525b8cfa496ac4fd89f11dd63160ea98c4ac2b58544785721ae4223fa7b6cf6d11fd61ce08a9872a43f487c47f51d3914e474aa44d48911e93fa63fc8fe8a6d738a49b54f6387ba3d8aa9dce232a75613ec2788feaddf5bbc4775657acae23faa69c35d29a562de3c098b6ac7b0f34b1e535790024d5aa9bcb192a6e2c6a724ce611c91602e2d980c2ac7f58fcc0597d906ca4d3a9d9cc0b1cc5613e46d984ea4430f74910510991ee0b547864e7da49a39f2b9cd7fb2cb539f673e965a9cc7398cb9c8af328f249ac884973915e651e49358e6327663cfc9288b81314a5ce49d98f3f24a22e04bf08af328f249ac9c283c311b61994579947924d61864b5495c5169e5aac9b8982d160a4e348458149028a3c44af9538591e23d0cc168b5527095f86731973927663cfc9288b8111fe5f84ae28f3721662a02bf0d7e115e651e49358b4f1d364dc4bbb9301160a48ccaab908b0292051490a55578c3221b447795572f7629b4350927b06b643e2c52cb41169a480c7a195c51e6e3d045418a8114da62942b5980515e651e4a0d8b05161e5e545b18b552ee205240a29214b00b23fc33d8faca21323cc8848f3f24a26014a2c8b8115e651e49358b4f1e86571479b8f4115062a045368701233e4f8cc0b8b80b00b2d045a69014afc32bcca3c926b11e23d0ca0d8e9b15023cdcbf053b3ae722bcca3c926b24864eccc02924d1e8657145a68f3716822a04bbb920102920514ba557779e6e)) (q (ReplayFast.packedGroup 6 0xf6447e82b908b219c446d94d1256e58e49ee8db9027a37e447c88ad0dd219c446d978b22aa4de447a4df991de01441418df90572116408d812107b223bc7fd80512fb636ac8974df9835646346fc92a4b0471864c11568591da23cc6c488fb2c1e5c5c47a4e0986a638226c4cd890ff223ea808c7f911f5362647a8d892022236c338968511e61bf4b1886230c4215ac7aa938f299e23ec454984f216a44047f995872292451474a8e8f1d2216c48d9912922d63a047538e7aa2033d5447c8d89077623ec880984ea99f23e41dd83dd11f64404c274d8991e623f4b428f55202223e446d86710dfa58c485983430c4618841dd938f21f23fcc7e691491dda0eb476382e12776362475c501191de42cc47d921d309d3d56b4286e911fa23dc479867111b63d5437e96310ad65e2cc5b95b311ea19c446d88ad29a258e4bda88fb0c42384cc4996f125ce471c73d90109eab3d5447a5011a6ca40427aac8ef07ba236c47988ad29a243e2b42d68511ea40cc47c52f991da00dc1e788fd25f253f47aa918f1e0e04846f4568591ee5a1488188faad0b23ccb4288f7299e23eaa68c35b06be5642ac2c7812b09533e47a88db0ce222b43fc88fd2c7223b4130813d271e0f0c01b9827233252547ce94cf29a242bc10894aea9a3583c3fc8261027a22b437e86210c461b7c365944d29a24294ac28f2d25ce1c8caf196cd229645149528eed1fe64192b66d6cd1df15bc631096f0ad0b23d447788f3299e23eaa87cc151852543aa67c3dd2c1e43e29c7c67111b644149c794cf2d0a467cb1888fd02ae5b5cbb388f32ffa23d2bb3c27b2ecd5ff6a6788fd271e4414b6b97fd1c825b5ca6788fd05721164882938f07b20b5419583332ffa467c46d86712d0a58c40ab9191201e5dd447c88fb06863e2c3fc93dd243d390672092c111f15b5eb6b88f4a7cb0d0c1ee93e4adaf4e3ca6788f72dae390447c83bb1f8623d446d94cf271e19c4b42963102ae3ad413d825d1cbe096275aceb50ff223ea75ac25d18160b8416d896b271e533c47b96d71c8223e48018c7318be467c58388db0ce25a1475a8f432fb24e545798a6b31325f1cb559243249a2d545af9723249e23cc92a8fff24be23ec66d911f09fa307c68496bb271e533c47b96d71c8223e48018c7318be467c58388db0ce25a1475a8f432fb24e545798a6b31325f1cb559243249a2d545af9723249e23cc92a8fff24be23ec66d911f068633ac2b5898709fa307cb1881571a125d14870963d27a25dfc12c9427303e0a141398c13270230a463f8c9324d249b464d9565299a33c468090d11daa3f4cbd78f2519fa33bc66f952928625fbcb36949f2a5d5aee69996bb243a326cbbf981f2a2d390637486712d0a236c2b596310c42390429b944d1f0a23d4a7e88fd0dd219c446d96851c8258c4310944d02ae0b6c1708fa111e6609472f956f2bf24b7496a4f85aea63e142c992131c2657e4c128fa111e95b5e47b900f2dae23e41df8fc2adaf23d416d82e12dae302c9c794cf0ce25a1446d88f7130e403c479919f1d6a58c42b5815711f6326c5838f432fb24dc45aa8cdb276623e41df83432006317c67584fd183e4e545798c732dc62a049e89879284e5f1c5af972324aa5a0c7ff925f24ce49b4c5596d5192631fcc088c35244259ac04182f126b962ae47c83bf068623e4c5582f32759403e80794cf271e23d4a7e82db05c23e84b6b88f2a01f3f0c1e188f49f431ba433888db2d0a3904b188621289a22b42b59585248a3e84796835b21f223ecc4992e71cf53d6647683c3054a3d62a67ceaf11f55b566848d332daa326ca6757fd91ee1164884538f91de4e3c1af97b511e94b567618eb902224b529c7c8fd11de441433888db07ba4e3c479813d11f6583c45487f92d764e1cbfe900f204e62bc95288f92c864b44141900aa04f23f4454938707ba364c6cc82b12bba409c94088f4b15f23f433888ad270e4414c57968511de236c37483dd271e23cc924960f201e4a949a191050c320a0c80553438dc6435c47a504396da410c5b558cb9b32365cb38508d9c5a38bcb844e379c6a38dcb8452219b1e3644b3858af91f63abe75798af309e0d7cb0293b0b15f23d4c57922111f242341af88ed04c24a849a581dd1ea9545e9338c5f18e633ac6099381185231fc64995172aca632ca6697ef268630d4c288c36a4433abc47f908d220a62bc476922111ee140ca268ec506be23d41e197e507594236757984ea893302c9c058afb15e23ccb07944911e962bec5788f70a063abc47f984f211a23e481988f4a11b23b4a268ec511ea0f0cbf28fc2b15f3abcc5788eeb16b23fc33898b4b15f613c90e88f4ac27584ca4955adab5a54a2affcdef25495ff647b88fd2ffa57fac51c8db3145489e67c8cfb2a4a509c41593b49dfb3bf4a2b556daaca34d4ab64eaf91da23d41ad803707863abc9579226afcb23b401b83c3255e50fa757d3bb11f9489ea1f969ca19b1d3c3a98d9ea7c34f844774e3f88a20fdc89f4e419c8238fc37154c391b61fe4a614f1f87b6242289fc14131653f3ea7d92aab04b23cc0f088fd093a049413d813d304a096298ccdd92631371e6e38fcea44348844774ed19da244e280dd01b1c31611673b9462a64f376498c8c66aa9b5c04633541b961e506ac5ac8db2ef958beb6f94a6a71f) (q (ReplayFast.packedGroup 6 0x371e47a9063316a23e41a7934b11fa0efc1d8849b070a4d3c6e3920d287d478647a88f9069e23f4831906d1152126c1bf91e1299601ec95550cf91de152486753e191f222cc47786fd20c615243f690df27c25bbc75785770af615fcc4996e91ef64f2a994d40911e956ce3f6856b1fc619c437488f31f3222fc2a486fd2b664ca4c4b878510061cc43a38ebf0f823a848e8537f8dfe4dfa72dc2d51cb5625e27e85ad312d3a2647a83bb1d1150be3a48d9ea0c7418ca17940911e94f5634a95b4a85f418ca1788fd07ee23fc9ea88db11da23e483188fd285e58bc1fb88ff0ce2488c3bf9585305a23ca9ead0632e3e23d2b17c8ef20c650bc47e83fb2c5e23d2a17d06311fa114447a843d1bcd3e6e17698a6a7cb524447c50c5a18a4f927bcc4f31ef14efe14693bea44f54949d28f0b244d441688285071f353816702942ea7971c948435063a0c64f2c9ea539da73a5884b09528f98e64a3a9e5c8ff26f223d2c1cd7ef2cc558d61ec82d52c694a3e947925318fd5abe639926324be31fc8018c5d2701494e92996af307141de83b93cb25a55a3654b85c51529407e80f96f2a7ab60b49ea4e7baa4a4e9448557a38c3221b46cf558d8786376a7faca97152a3fd42e293c6a5a74b4cac653d5a0c623fc47e849b1fba4f52808c3dd07614f5683193d511e623dc47c88fb11ea22cc42e85e111fe0d6c30788fd2022624cbd192d9215e3a8c36a8e7b21f1404647f835b093623b41e18037269e5d2cc5f53d591ea418c47f835b11fa126cb0b81d5317e5dec10990f927aa5e62956cc1f2fc623da805c0432015418e09e9063255a404433888db2d1a519c988568da02209ecb4692ad24ae406c47e531191de0144988501b87b2116415c901aa0c74ab480888fb20c64b7446d88ed2d1a19c41ec9605077e22a470483b2ad1b404433888f9115a5a3495688db11fa116415c812511f64634b7e9685233e04f413d8da3218e0f64a4895dcad0b4ab447c867111f6236c47694912e2e23d2b7ed6fd11dd52461ad835f25355bf625282b92dfa5242956c8f511ee4ab488188faa55b4ab4b42901111fa23dc46d981b271e4be4c0e827b2fbd4e3e80888fd094a4e3c7ac8f07036206b495293e52e693c1e8088f5911b604f48cf88fd282e23ec78383bb0686424a97cc3bb11da00dc13094949eb323f425288ed04c23d644a392a511f60a9c46d98a32c9e4be27acc8ed04c23d64c5188fa9eb323b401b8f5b0776593c0bb813f02763d64a1f9194ae6b12946c98d9905620e5cb9a8ff31c31606e956981b0ad6404413d9685068623f42528125271e43fc6c78d9501260e6c9f291fd1fe645f4c1450ff8c32404446d827b02865a141dd834311fa23dc87f964f087e110447d960d0ff2424c9f350ff8286188c30c86212d0a404446d88fb0ff243fcbf692a5054e623c72657ed91f65fb401a80313036186447e88db271e404447b9685255a188431181430ff243fcaf6827b07760d0c252812520165a3c01a96852cd63e2ab47d68f1fe60f74b9a8ebd2a723fcc3fc88a90ce24ab480888db04f6188c310968511ee4e3c9c692b122aa414cc2b8f2caa7354e41ee834311fa4ac415b83ff257d54e6a9c91a4b11f5134b7352b19fe623f4252812511ee4ac4c4791c70706472c97190ed0e8e4522c47d2b10ad623f42528125311e0e2c37e80991ba6373c8d6573591f61fe4454856b0dd20eec1a186711d9e0ac4b9a988f1dda1c14c4f90cf20ae177c8b68f192fd15a3eb4791fd056e0ac4205840901323af475c810f2d62088c8c457ed91f623f446d938f20225a1431086190c46050c3fc90ff2bda0eecbf681b1035a4a9489882b1054e53f470c918f1fe6420c8d757ed828647c287fc27b068623f425281251bae43fcbf692a500625cd47268099255654e28bec5b3291a45f2829d84f0da24fbab06c8fd094a049487f8da3218e06bc95282b1231a583470c57ed877643fc73f92a4ac1b10841ed960cb03740ccb4252ad91ea23ec3fc88ef2d0a23dc46d92ad31a24b42956c8ef11f65a141a188fd2022026c1ee91fd255a236cc0d96df2d0a0d0c47e901101360f748fe92ad2fda129414581250286402c0219052b0375004c688f06a0a7414cc0d568591ee5a1488188faad0b23e4456901111fa129409288f7271e19c446d88fb0ff24adcb4286e928da628c47a964f10b2216c97f835f0efe1e0413d8fc90ad604f4b18981d2f6a1bd438297d51dda627c4858eb31e3209742ed9872a5ff216c42c88f90a6e1ba446d8671115a1fe495b984f25fe15acb18981d04f6078437a8705216643b4b5a8eed1ede627c408890b1d624f5a97fd76111dd5a1647688fb11ee23e4b4287810efe3cb4c5197bd04c2593c95488f50422609ac39d8731fe13f261af97b511dd51b647c853711b619c445688fb0ff24adc80888fd094a04949c786210c32188c0a1944d2a720d6ca3688f51f92026c1ee96df25fe5a1c76196f09f9323bc13d8fc904f619c447e970b240e3bb40f090ec9f933cb4b788e131d8e1c8c8e3930b2cb240f43f187e11f920264049943f1d7200c4aff964f27ce36248b54fc9a5fe3fccac38fc903c243b2affd5ff23e15a1647688fb20224c04c274d899b465b22ac2c6e92b0a56ca7d5c3d91f5540468088d89258223d2808d01111f222b44798d892d0a) (ReplayFast.packedGroup 6 0x61946438c8927265d1c3ef966d29264902b58c8f303924c8a88dc8f303923b8aaafc7f921fd573e76495cea39b4444a95550591de09f40e484a507ba54148e6809b1e22557c83290350462047488d51259fe644928b6d88b20f93866478886d0c0e5b043148fdaa39b23bc13e95c89feb2a0c4778a6b11da4d449258c7b18ce543c7fa9228a853337c994973524ea3d1ca14923aa88f23c428398cb2442512cb3890351cf2024ca23586d914e30d461b92c7289640643ba8faf30da3a0c3e391cc9e2b3c5470c88f4aa73302c60f88f7160a54e4478560d8ff223c443695ef316e4924709877f2a013c5647b88f111da097447a8f1507763f0c9d182db2c193c5647981c9200e3c549918149028a439c7ae943f21f25f3c89551ad9f8a4f7a723cb051c8e23c28bec8fd22fa23e447f849b1fb9374e01898baa2fb45f447d88f911ee23c46e988db2f4623d4a7e83bb1f8562562b587013129546653588ed2a325ee26e7cd012e9d39a6c3394451cd14a8e1a192a29cd3619cb2e8e692fea5ee26e9c8f911ea45261a18f56a5c74d44ab28ee725064a1c63d952b30c9625629f85ab312942fea1990cab0c333ac9388cef1a0648f47e9986124756196670932919d65cd4c325519a6da48bca8c8e35217d47be45e91eea1eb336c98453f7af724fdc9174e479c8e43d46ec585796822c14478981f21ea3cc2829cb413192509cbdc92b1a2a637629c6cce12652618ab1fd52b19b6337c9949735203a58faa9cd0cb26da5f8a78ecc1f18523c7447b568f9b223654b1157edaa1e5fbc6ec908d311f38dca7050b7a16e5c628bec8f522fa23e4c4793a305b6372cbf6588f91f20eec7e14dcb9b964e82bf6c2db274623c447688f911ee23ccb06d3a1243244acc14ceed24f53c561dd8f15075a0d349d05845b00e518cc2293f72a5945f670c88f8a1ff217430388529c3338649d182db26464e84895835101ae43e270cc3bb075e3c541d6834d27424dcca8181d129f603747f6536f91de23c447b886d26de49ea8cacc0b21955b1e47888f72d8e23bab9acceb24e1371e47e8ceb29be371ac31cceb30c53c1e1a19010adfb48f467e96fc9dc709747715463a8c6601abd4d52b28264e4cbd492829eb3400c9e5580796aa2d7c479966f300e5dc2c50d23f3141606e62f88f92962606a80dc8ff117e406a9c7cc672aca31ecb4b952b271d4be6bec9458a71f340466f8cef2e9d606ea248fff2dd1406e3bd9156a4df33bc7e98d0324dd43162a196eeae9f5334ba7574bae963f0c1e188f4a01706c480550c7827a0a0c86390c4a0170a0c80556e998e6400cb74574bae9623d28e2d30d23895d2eba5901aa34723e403f839b23453bc61ef8ef0abbb5c54ac24f97a8926044a7c98cb1f2d5a1687490aeadfb436c91d8f46a5bb1844305944ca3b34984bf7926723b15bb647b8fb90f625bb28ecd26d18ce49d4c2e91d8a0374e8ca1c52579f2a463a76dc8bb1db54c4660996af251e4c2281dd30d11f61784454903aadd3497cb745553aaa623fa7d4c8fd0236109c7d451d99fa655948ec5223a4ea488a969d23b1fa5530e930952b24ce337c9388cef1a06530aa65cff321f53bbe77794cab0c749c4c315135ad2e340486892612a56499c66f8f3319de44d2b09d221278e55b2bc1d3932cd93c2e7858ebe9fef3fdcbc1936b9a12434286cc8fb0ff64362913d525274a489c48586f72ddd5e0ebc1936aac43471c9e054f5ae2a304cb578c2924ce5fbc936928f29e954cea999252ab0b54cca4e501d99d623f46808d0319f233ec9cb8cef084e4072b74d2672dd14c0e37f93029d5f4984c2e92691d5d488e9378fd2a7974984c2e9308a3f34e548fc54c3a9864f2a9b5d36b1e8d58be63d908d2f413bd69ca8ef4aadb497c9a892672ad94f2e9e58f46a7c349c49f0563fa4ea58fa8ecd69723b13a8663390cea9eb530cab294f51e8d4f2e868936aa9eb53d49b556e9a6a23aba906d23b1e8d52c66059474a19f498c63d926724963abe936956524ea5a5c7e991d99a0249baad9d3512613499cab28dc7a4da5a5c9f0d2751a0258fe7a3926fa1a248ea7fecc8f1ff94a269448cfe9e673ccc93753299e6633caa66d4cd24dd49366408c94a4c731fc931524b98fe3252923d24724953d267a4924ca487490c92652759a6649d291ecd33247948ee699923aa98734d493a57839a6a48f29b5cd352475392672488f0ac9341b44539648ad9360dcb6454fb9b0653ea6decdb31b7636f29dfc4a3277d58aeb1588eea4b738ac92d52bf869a4afabd6d7ad11dd5f56bea88f2aa5b3d14a9651c988764722712ce2526d554ee3a4953a9e8b3d047a2574bae9623eac4bc6fd0ad6625a77acef52f055d2e83198b5260223d41e1974b05aa530aba5c8f311ea00dc1e1974b20c662d447b93290dfa15242b5963f04c24f8404190a6a9870f641d75329a0c623d41e198b5221623baba5d063316a4c0447a88f304c20f0c01b98272e9607dc8319329298623f4c5a835b22a147867ff9260a6534ca483198b5266e23e2b53c425105a502cb535329a652418c98098b4a65323d447b9063265262d447c834f077e23cc33283b126963fcc17091e11b8e418cc5a88f9077e0d3c1ee83b09b8f23bc37e85491b8e4c2445f937f2b661e1c3c291d91d5e3cb435c86b3219e628ca5885c128ad)))) (q (q (ReplayFast.packedGroup 6 0x446c64d88d311ae23ec6848c1f2d82302c83b8c1326a230a4a9c88f711de33ac478850710da1c1cab095ef1936234c46b86a32ca21a8493d8fcd0fd2623cc6b877f2132489c87a588f914e4d9c1ad90f8aa732d549fb92b12fda319c63d952b2d2654e4c479304a8c723d45a08a6b31422d2488d903111da23c447b917d27fe2d545af825d1d9a234c46b8d0911f6229c91f926b170239f490197fb29623c5462e8fff160a518c47887f910da229cb0586072fe2384ca7e8ec30f0214b412e88f107ba629cba990012a0656f47af97812a9247a497286492eed518e579989928c65124b75877b318a093c0a4814526815bae64d8c7321665ed4931835906ba540cade82e12dd64f1c6fd8ceb26a2336c9844ecd91ea3c5462e88f116822c1453588ed1d9a5a34479911b206245f49ff8a811e962e048098b5731422d245af966f27125a7c60a8f1d18ce38bc60f923f24d6480cbfd97151936234c46b8d09246a187c30388430c2a597c57990e7255a42dc942928f2f0548d678a8c5d11e22d045828a6b11da3b34b4688f3223640c447b917d27fe2a047a58b8120262d5cc508b4916be59bc9c4969f182a3c74633908d247e49ac90197fb2892326c46988d71a1239f4a588fff183e302c9829285249a559491a88f111e60724436864b26c24c8a91acaf3246a4904918941319c2447499492611dce618a766c8f511e223cc12e8ecd0c3e401a766cf1518ba23c45a08b0514d623b4479911b206223dc8be93ff11de50cc5408f4b1702404c5ab98a116922d7cb3793f71bb2305478e8c670a0e48fc93592032ff651240e48c9b11a6235c47d886d1a12229c73e94b11ffe307c60588fd1d9a23dc3fc88f11816317463388f327fe23bc28394490392326c4368d09114e307cbf8921129fa1d1cc36911d0ef6569c3f6926130ba5594773907d0ef623bc4538889271a4da475d909926354e36ba994c8a0fb58fc9429305186e632c910907cb0db319c60a88f111e64ffc47785072e2a0724639928f18f65214323936126453b365799539250a4934ab29231223a1decad387ed24c254ac773953d1d9a4db473c86f930da49049c6578391e6404c5ab8b41181654e4918553d91de3afc29f953d1f9948c65a098a116922d5c5af88f3202659bc91f926b1cfa480cbfd94b11ffe2c144788c73246141f684790e720f94c6e296931aa90b23cc25281c9205e54acb499305186e632c910944b0e9a40d483e811d2302439ca425231a4624a0c58d941320ee5a4a918d56516824654639928328265a4c9188c8719121f7cbc14f13aa565a4eab28c732d2648c2818d11b22fa23dc47690311e2623c427f814b04ba21b44228837108e23d4b0a945f108e052c12e88f1049e5e040e891e9268219746e9545f91de1c1cc5b95ef2d821974727950b28be0454a165031a236211c47a88ed11ee45f447d911b2062630c64d883711a6235c4788b0514d63c548388af3313248fc5a0926b31422e0473e92032ff652c462e8fff183e2d247ec843d04ba1fe4478886d0296229c78b824f2f020744a5397531d825f8401894812a92482c83081151cf247a42f48659226655dc75f913929813f664778a8130d250cc38396c118e661146759077289249849a895651dce3f645aa95192562543c6338c7b2a565e449388b812cea336c66f8cef18ba340c91e8f472476436c9448cfd250e414cb589282a5634ac47234fd982960974803503191e6052c12e90069e27052c479825d200d41c6476907102960974803507191e6211c478960b11ee235c469884520e223c447b886d2c1623d416f814b04ba229cc4696751e2e093cb9093672f023fb40e898371e26529c1ee97531d825f84aa494c101a2622497290310c923f648e3913921563aac7eb507191de141c38398b7275e4b9483856b19bf648846059304a0e323c428388a710da1fe446b88d3108a48449d4944d1d761c8c9739070a463338499496af1dce618abc1cc73183e23dc94397832461446e47d917d11ee23c488d96b10ff2406c6d7867f0cfa516c961501b91da23c447b917d2d6223ec43687f92236406c47d88f12d6223dc64d917d114e1fe488d88ed18e62c14535886d21fe2bccc4c825d11ea342491f8b4124d662845c08e7d24065feca588f1518ba3ffc60f8b4921665644b0688fd0efe1e045418ee5215e43dc7958ceb1d8a17a433e970f1c46336c406948119f65414c0498072a1e5124750501b91de5834c5b95ef28b63ecab58d11b22fa23ec45388f711e223b4b589869311a59d480d56b191f61fe4476917d11f6446c47e96b1316e50ac45394d111da052c77196752586074c0e88e25252e4dbc1d5542b8296097445383dd311a59d41278fed03a6074406c92971e2e455ca1598371d8251a2b58d17d11f6446c0a5825d11de59d412781d303a24a5c78b92489f771fe4709885d1f75446e8be88fb114e3c5447b88f111da23cc88d886d0ff25ac4873827d11de141c971877b2b4e5d443f68fcd0a8a3b94adc908f21ee46c473a87b92f0d4b8e88d917d11da23dc47996b104fa23bc64d8f1518ba29ac91f8b4124d662849018b812ff6404c5a48b5716be59bca2488f1160a23ec43687f921fe2bccc4c8c0b18263c746339433150254e447a8d091cfa52c47ff8c1f18e65abc942928328264934ab28ee725c6) (ReplayFast.packedGroup 6 0x31cc94792632611446e88d917d11ee23c4476886d0c32236cbd98e2f1c6213fca9d972f0df619ec81491e90bd2196ca2696a322365cbcae488faad4723bcb51856b23de547492287e92b0637b434f8fbaae5f5cbc3fc88faae5f23b447b911b2f6654ec47884ff1d9238b430c886d22fa23ec453972f03ae1a0c3408fd11c265134ba887232b3e23f48e397f911de15ac38095831dee3c8ab97d17d11f6229c47997b31d9238c4717911b11b623c430c88f710da23b495b98372e5e45f447d88a72236236c95b983711e223cc47b861910da4ce488d86c911ee23c488d88fb2f6645f445388db256e60dc30c84ff10da528c77091d71ca2393c36991f6a673072499c572f91de5cbc2b587012f765d04ac18ee129223fcc77681c92f8a460277bcef71e415fe647984a501360f74b0197f92cca5cf49eb4fbb913e4adabd9d11b11b623c430c88f710da45f447697b30cf623ec45387f9256e22dc45e95c911de141c2b597bb316e57bca27869f1c261b94c4f945710ad5726b0797b511e95ece47d911b11b623c430c87f911ee21b4bd986830d025724477870111da15ac47a8fbb21ee10f457988f320262d0453598a116922d5c5af943315025d0cc0f8c0b183e48fc93592032b8a5c547a4924f29625614b9596af18e6075c6098c2922fa43cc64d961f205e5eec77085072c9a2c140a5914904ba56ec62e944b28925fbc9a88c672aca3b9c47e84a530ee336c675986106b649fabd9c8f111f61fe447688f722fa446c46d861911ea43cc60588a7183e2d0453598a1169248fc93592032b8a23cc8098b5716be5724477943315025d0cc0f97151e92493ca58958510da587c81797bb1dc2141cb26856b160a513cbd992b70dda60dc6758f2b11fa61dc94398a310b2521447787010ad6141cc29974f2641521647688f722fa446c478886d0c32572447785070e025934bdd8ee111f623d446d97b30ad6513c13688a70ff24adcc1b88fd160a307c4798b572c3e40bc8098b4114d662845a48b5f28662a04ba1981f247e49ac90195c52e2a3d2492794b12b0a302c8798ceb1e5661dc9438d9f19b61b9437698a310b252144778cfb284e3adc73054859a1207246098c29193631ccb57948524ce635c93692751fa648ec8688d012d2e55949a8928f28925fbc62e904d288d52165798c1f182630a447688ef0ad623dc8aa948511e6092cbea920925d15216add944b2fde5214b218c5ca90b31cc81788ed11de50cc54088f320262d5c60f88f7168229aca2493512aca319c63d9485226a6324916574f916a4f6a943c8a711b61fe495b983715e609b447681c9182630a447794331502404c0a595bb28965fbca99926119362d04535949122923174633985d2aca3b9c93f8cdb30c23874639586198f654acbc88cdf19de618468192872e9e4a0cc64922d260949fe1fb961724fe10dc24398dab0ef23cc0e49876ab9323cc88d88db11e2186447b917d11f61fe4ae4911b0d9e23c488d870121ce23dc47d88ed22fa236c3fc88a711e64adcc1b88fd20ca579c4795065a0ca40c445388db0ff24adc30c98a310b2216c3798faf0fc2635c4368d9f0e8e23d487987bf206e453487b935722265322818c8f3039e0f74a48809b20615726ae486830d02579c87b55c991e2236c30c87f9114e23cc43692b7306e072499c5037a8e2385c9ab94c8a06340c481b5065a56e60dc38090e71c3a45541af83dd0136528c832811d2b9240e489d533991e623c41ee809b26725ab2818d5c911e54ce677093392051446e8be8c1f11ee2d0453598a1169248fc9359203160a23c44768b811cfa5feca588f1518ba3ffc88d90311a12235c4698c9b1d9a518c764908d2d1a4e2470c8af3313223d4bb88f131e2a3174535923f168249acc50920317025fec4788b49160a23dc8188ecd28c638645799899223623b48be93ff300e51249c48b552f72097464d88d311ae342447d88a71cfa52c47ff8c1f2fda187c30a861d049e599c7f69375289a0744c6293a3050e31cc9fc88fd19d63f0c9a092630782336c9dc94df01be3fd498457ed983e5c5447888f71c32097427f8e2f10da34244538b811816304c61497ed24ba53f43a387491e2e5d5cc6291ad2646439ca4d902aaeaf4fe46098c9b2d5e4a3c85997b52eae629cab2835d0882540c7f68ee719b64dd4a9c525d91ee386447884ff10da3f6cb2797569e275c54a2488ef150261a4383922918e63054a87926318ce4a3c63d95651dce3c4c30f8ceb24ba302cb494f139a1223c4b608c0b20ee4c147895693aaca31cc982928328265e44b4993e12726588a92ec1d524b954e61438dc6aeaf097447897b506b20d74a8192bb2f0200c4bab91e89c3323c443686072c29518e47a88f72062518c47788f11d9a1c1c8be88ed316e21b4af78e131c322bcc60f8a6b247e2d0493598a124062e04bfd8b49150250cc5828f4b308a5c54c348c7304ba446c2838c9b11f61fe468488a71cfa52c478a8c5d1ffe54e430f861d106a3b94a26872325ce59dca70950b200e2d549fb92b1182a543c633928f18f63d3c62e8b4114d640bca958c0b2fc65a4aa9cc8f111da3b3447b946330d231cc535923f168249acc508b811cfa480cbfd94b11e2a31747ff8b49150223bca198b051e966114a24926320621c1c8be98b710da57bc7098e1915e6)) (q (ReplayFast.packedGroup 6 0x31cc67588fd11ea23ec66d94ff15e65e4c9ca981518265614a87925f22da4a3c67c8cfb272e49bc213944b1f6d55feabf8c0b170229ac91f88f1160e47e4bc68a812f2a23b44779433318e5aacbfd8c5f15e64e54c0a93812446400c6398f491e7e51d47ff925f2f26304c86a92fd18ce3bfc7738c7b068633ac47e88ff11ea23ec66d88a92d2e58e4b9a8ffd06863d5c47a4ffd9a124ca493a8ffd1fa64a0c91d8f0921a2340467c8cfb272e109ca63944b260a307c15c845905aa0f6488a947aaaff23bc47888ff11da1bbc47d88a910ba4b2c2f08e0129fe37ac747957f24ee1e2cab9852b0ace1a1490a8e8711e6415c7bc90acb1ab4854a7c516d970229ac91f88f1160e47e4bc6939515e66264be396ab2ff623d447688ef15025e4ca19981519365c5460a950f251954465c08a6b247e23c458391f92f1a2bccc4c97c72d565fec63988f515025e4cc0a8c152a1e5c549478c672f1249baa61d3db0fd246da981c7eb26053cde4788b071e6d407e5aa88f314d623b49d298c9203d61feab28ee719b650a2b7ec8ef0e0e14f47f283aaaf2723c49ca8b0715e62e0490a97929e6733bc79996fca51b31cc94651ff94d63d04476947f23fd488e639900326a14ac69588a6b11da23bc5409433245d4576583980511e143ae9ca90ea9e6f4e5479b50098bd24022786cf0d2ae1455e47f915722b949beab28ee719b64ca666f93292e6a49d4675926ea2af26b48ab501db0ae584c93395652d2e49c480e9222a7bf229c33e93dea51716b4945987eae370f64b8d4e37b0224e04c658e372f1e5f2ab0dcb5714d62a047a2961aa9ef53dc47751d9b0224762bcdd52b2f3652e27f0d21516094d9613d96b4aaaf23c409284a52aad4cbe7168e352a79515647985410d6e541a6e2c7fd1b89402e09e900a9dff31cc8018efeac372d7cb0d581d9e5a6072a5cd2852971584e801985cb0af400c9304e9d91de1bf42b58e9d2caa571a8a9d81f22a6615aa7ad4f5211a317447c8c7329ea4e04b0957ad91da23bca198a8114d62d2477a97aca59f363c4798d97259e2504ba65805af2a6012b96cdf7013207ec11853bf88a64efab0fcc7318265abc9c08c2926125fbc9a893932ce14bce476856b0dd65c9284bd097246d5a460e4825d23d65a42ac1c7492a0160ce7ae83bb076d54ce60a950f2a654656c3a9194af6f04f47d950558ad64152a7bc5ad29ed415637e8e32a41f23cc25292cea02f363c6c890169cb73d7472d539d84ba04f40be4f0d91ee116402782eb1e195fce25281c904f6049411b97f2a77304f416a804f27715e961dd97a4aee359bca228b412ee259bc8a9939c9f6f4c14ad65557aaae3eda892d7852ef15f4e63d92212f415046610968311ee5e14a08977926215a6e5a08e7721155226a4481c92d3541269358f48b02f5124c0b9810a19f187c30c9526a3cf62b48f3528da4a65ba494690cea237075498e517d87aa0eba7b3d0bf25095976535965d11d942fe53588ed11de2a0485f563791e609f40e48d951b2e54844a29636af2b29acbca88eca75f4ebcc5694eaabeb187c4255043a006410c47c53e396824e4cba3904327c55046bfb949d22465042c0bcb413196488471b96a52f1e605aad9d3c72b65410e821959d296554cea9997b29fbf307c535923f168249acc5092031fbe2e04bfd8b4911e223b4afa88f71ece61a45ab8b5f11e6404cb3797151cfa52c4ac2917d223a2a0447794332e86376488d8c9b11ee307cb8a8c1518524bf4a99926130d223cc47f81d511fa127498e8c5d19b6319c933985d2aca33acb4b904906b662fcb9a977b1fee122c68088f521f233e484883d3070a101cc4597d49ecf3f7c88d88ff03aa0974127814502923d9cbe988f4abeb446c47f835b11e223dc43695f51fbe07544769125216623d2892c8ef0a0e1c1caf788fd1ed25654a81861f1d86384c47a912521f157d688d8fdf11e223dc47f88f3093e0d6cafa850703aa21b4c5f88fd1ed2565430f95032646026490790e720a93f7e47a911b11e223b47ef88f72f6e61a4c1988feaf6f23cc88d88fd11da23dc7ef917d11fe12740e788fb2f6e23c430c886d11fe127486b835b2b064bcc47785070e021fb4b0f972d1f961ed4ad3558391fe0d6cbe9556db19638dcbc74fdf9fbe446cb9388fcacbb23bc54094332e853f7e88d88ff11f623dc478886d0c320d6c64d8d0918e645f460f8b4114d662845a4923f24d6480c7a488ed21ae302c92888fd09365f4c66d88ef150250cc38095612c3e3b847ef8e3319d65c2492c965d11e2186447788ff0e0255841ad86a124f643e2b2ecb5516be5d0cb2e96832fee55b447b88ef11e221b4af7958328aa150c8e38e13265d55b681794272ada4d94c084fdf94d62a0447688ef2866446c47f8cdb093648fc5a0926b3142480c7a48c0b24a231cc8be8c1f169223cc5ab95c52026073c7ef8fe116be5d0ca5896832ef64b3c2458c5d303e3ffc60994492d5e499ca618c1f1816304c61488f32fde544484b98cb244245b2a61cc67251e31ecab28ceb2d2e5cd4a618ff7205e635468053659fba3172a2ac8f128aa560c7f99364ae83307c47b97fb2d065124c08966f2086512a845d86721165972a09cc7318ce31eca95941327265d1c941949323293ade4778cfb2a4a509c75b97409e0b4474a958f04af67) (q (ReplayFast.packedGroup 6 0x3bfca8793291d92509c64d96e8ad2323cc252812504f60724b4897d52e9a4d9404c91eb04060804bee5329ad4a3af491697f316a93bfe47c8c5f18e6319c77f93291936598a8f5c13d23d6044475c803f29f5379e47891c911f95ca61fd9728a39323d421e985508a259ac47c91c905be0eec1a18de71c9a0edc9f58ebd22f60f6ca4f95d531765e6401881f32dee55c26dbc8ff11e23cfc47d87f911de23f447a88ed0c1e4b3442e88f3094a09ec0e48db72842440c90b94fd25dd36de47c971f11e95ca609081d12e513cfe4788f3f2afe23d2abdcc73251e319c946926f18f64e5cbff547b91f20eecc67825d2cd60ae422c82d507b24ee4a3d839b010255ec962808d1b6e3ae49b994049e7f3cfc478813d04ba093a794d4b330ea3ca2b96d1f5094a049413d972d2c813cfe53588f117023cfc91f8b0723f22d045a48a812f2a23b4477943321d65dc49ca81c916aa45744798af330b23054bc692032ff639f4ac798a5293a23ec6398ceb11ea4e8c66d955d183e543c929928f24c649a464d95652d2e5cd486d97a511ea4e8c1dd8fc2af4b31746338c7b2f4a48f468450db91ea23e41dd8fc2aabb0744aae57c791e223cc9b2812504f65fccb345771960e5e545c08a6b247e23c48fc978d1e7e2d0490197fb1cfa2d2447a81c916aa2d7cbb8958f2f8e3ffc62e95a12bbb307caee5195905a465291ec8f102aa326c79f88f5274607245aa88ed11de50cc5408b4117022c1c6398ceb11fa29ac7f68fc32e3e09cc14283b907823174a6f8c671a0231ec91e8f472476436c67e8cef19be54ac82194129eef31cc93193092f664d4497e93932e8e410ca4990d2af8f23d44788f3f11f6336c583979514d648fc8fc8b4116922e040e48b5516be5dc48ae88f311de5e3490197fb18e633ac9d197c711fa23d442e93a311fe04f466d81c911e6074c0e88953170231cc67588ed087a3ddc78683f92ae248447f68f9f2e0e53ec01893cf050a307c0c2971502fe04540f981ed022607c48f98b6b2e92376492f8c152a1e4a3c9348ead114e62dc86c942d19363f0c8748c0b24b655941dc944b2d2e537c9828d012b5a3ccabe3cd0919365f1c9f188f5274623c40e893b92e354f8e60f971527c633e467d93972816531c41694b330ea497c6ec950f2f4a31ec6338c5d07760d0c1d653e3983e5c5464d88f52746336c0e48b5518e633aca9993e324be4c249a8944918ba0eec1a183acaf8f23d49d188f907760d0c1d64f3399be3cca756c8f906863ab279fcf3f11f5587eb41961f26213cfe79f88f3242a23c281dd6df26813cfe79f88ff11e240ec12e9440af4b54cc9cb97a4b07343e447a503b99b623c409e93c3170229ac91f88f1160e47e4bc68f4911fa3cfc81d98391f1e2bccc4c93952f8e5aacbfd965b223e317464d8c7311ea23b4bc997c12cde563c60a8fff314a5bfc9319267285223c4c0a88f4a853307ca87928f18ce559463d8c9b2cd609740fa81d3274647acba4952b2852342421e984d290255c2bd2cc152a1e4a3ca99987f19f233eca95940b2965557647a88f127720b54b8d4f29a1a643069a897ef218261fab92d3b907b20b5421e93fb07560d74ab85815a7720f6416a81d11e220eaa7c7c8ff0cd623b44d788a90dde1784b458f1922c61a447c7981511da1bbc33585e11e3222a47f7885d135e23d40e897251e5223bac0ac25d288155fe9e181512e4b4d040a993c29e5323b4794963b21325c92c1cc8f130723cfc47f88f52b422e04535923f11e22c1c8fc978d1e920eec7838a812f2a23b44779433318e5aacbfd965b296226bcabf8d09183e40ecc0a88f507763c1c47788ed11fe62dc33595a111ee22a437785e12d16484478c91630d6a1a5434686911f1e384c75d92e7215a415c27e90dd1fe64862c0acaf32f264e54c0a8c152e2a527460a88f52b42307ca87928f18e6494c9318c9b2aca3b9c09e825d049e09741dd81f903ea4e8caae97992f4a336c0d783d307b6371ac1cd21511e550ee479827b11fa0494252853711521bbc2f0921103924d948648f6f013258047639640a07740ec90a88f0a0773cfc47f88f92afe34248018c7318be23d4ad08b8114d648fc4788b0723f25e347a483bb1e0e2a04bca88ed11de50ccc6396ab2ff6596ca588fff24be307c64d94f92892488cc3f96632a1e5e4c81d825d288207e40fb91aaaaff5c7c47a4f3f9e7e23fc33588f3242a23c279fc8ff1e7e1fe447d4f3f91e23cfc47e88ff2afe22b447a943b06be5ed2965c8ff0ff25a2c965581b91f2400c6398c5f28ea3ffc92f8c1f19d623f46099381303630a49118cf919f64e5c9378427289660e2abfc8f511f23cfc1dd8f0711f13cfe535923f11e22c1c8fc978d1e922e046058f3f15025e5447688ef2866631cb5597fb28ea55fc62e8fff11fe23e46398ceb11fa23d447d8cdb0ff24b2ca48968b19362bccbc99395302a304cb5798a521aa499cb80928f18ce559463d980d05aa0f641d5580d983e60346759697027a326c47e82df07560f4c1ed8fc32e0e0f04a6f8dcf19de337cad6952b212e4c12c06cd09251a6034a88557f91fe55fc3fc88faaaff400c47f88f52afe22b48aa8e0919364b043cb88f7183e3d5c6848c0b170229ac91f88f1160e47e4bc68a812f2a23b44779433318e5aacbfd968311fe22b47a48f3f28ea) (ReplayFast.packedGroup 6 0x3c5cc3d827d309e45fa9e2c8f711ea0b7c47f8f17278a23d416f88ed2ea623fc78b8537115a3c6c7af91bb11f60f7447a82df11fe3c5c87c92f706ba3e6c456866b26ce22f49cc886d2492613c41b88d325d60fec2159571207623fc3fc8fef11d940ee81d80312a9247c4c4494ab0cbe196489c52eb91da5d8c97588f4a78b23ec7ef924911b64f127f7d3c51fdd5b96a3388fd11ea0b7cb72835d087a49e4ab893fa9fdf19ac45686ef0bc258547f7963b2735519ea3392e92eaa3cfcb3e88fcaa27582c4778707316e21743fc88a72422384ca268ebb285a544c39192e70bba1d6c3a893d7296a415c7e69089200a4eac8dc567d91f60974b3e825d029623d421e82df11fe23ec3fc88ef11da62dc3839729029610f416f88ff114e4fec1ec972507f63c3ca28971b25864d9c9248ec1006244349cc9889106e4204b6c572991ee3f7c283886d2e5261341fc92c31ce2236c2b5944f2c1e4b3430c91ef1c4a41cc37683ab116e3fcc93d948d0d3e15e49ed86451fe2197c759567d91e659f4aef84a504ba052c47a843d05be23fc3fc88a711de23b415c93fb07b20fe4787982d1e2a5a04ba99451256a236c2b586191d8200c4b9b8e650e4652a4a40885d25e653b2a40d48123e259dc8ad88311d0a3aa4b69567dacfa3f7ab69d6d31d7d3ace71197989ce30944ade819b29f5519ea3388faa597193447f968b0bc222b429b92cb27364d9c46988d71ce23acc7a6546791fa3cfcbaa92e928ce3a5c47988ef11da23fc8cf8f149d2f23bc47688ff316e23d416f919f02963a5c0a588f5087a23dcbb488ef11da62dc709870705be21b48cf850706be1dfca2696fd1dca42647608ee9279a0fe4ade4e979d2e0fe4ba996590e46556c76095bc9d2f052c47a843d11da0b7c21b97632ea63c6a9e6c8ef115a14dc9e6843726de39e4bb183b31d7e4c349de8e97319a3a947b0546791de4ba4baa8f3f11fa23b447f919f28ce3c54479546791da23fcc5b88f505ae539c1fd975328a255a4b8d54e785ae539aab4d6591d821c8caad52e9ae3e23d28dcc4f323716116279928aaeab23d447c975507763c1a8bfc8f3039245fc0ff8252aeab23fcbaa88db308a23bcbaa88f91e7e23f447f92e914d648fc47688ff2eaa3cfc477856b2ad22bcc7a0978d23fe5aac7a48a8128663ce4c2288fd11f223dca338fdf272a2d04a96908b249e04f447d88f52cd6336cc0d88fd11da23fcbaa8f3f11de15acab4984528ce47247ef581b9a1218641dd8c9b1816628cc67981b2bd65a9475e981f2fe62d549fb52e991e623dc283870111da15ac47a92e9229223d2974d19f0c3221b41dd88fb30f6367c97494fd06864fd2c3dc8f31fbe0724c3d546791da23bc33d9466b08b23e496088f4af972d5c5af88f32f9659bcc2290512712445a78ac1c91dc561165a088ed11de50cc5408a6b30895d56baa88f91e2a4b0447a538b91da23bca198a8111ea29ac5aa94f91826543c61496f32fde54c49c5575591f223d409e975505b60b84ade5755868623d41dd83acb1ab2e04c6a4db7ae3e23e2827c64b09e6413a79fc8f11e7e23f46db88f511f63814b0797b4a01723c48d492a3220659ac8058ebc9b6f3cfc47f88db19b623c479f906311f636dc47688ef28662c1cbca8a8114d648fc8fc978d1682480c5a48f4918e633ac47a975511e223f447f88f511da4ae4479827b0392508447988f111fa072413d96b5047243b404c97f3024a229c47a845105be05543fc987d2bee505c9df98771bae5f1cab882b11bd237cc6cd918d1c1a56948b95421894a50848818fe929fa57b4977575595e659ac9a9939504ba5a6c927958f2eaa23cc5ab827b0392621460a98a5293a572c684985511ea23f44788f3f20c60974baa88f304f60724ae58d0914d648fc58391f92f1a2d049018b492f2a4e54b4d8a8111da23bca19935315e62d5cc428c15314a3d24927958f293a43b404c97f3024a04f46759557183e543c64d928d19f2588c8f58da3056e101495f585598ba4bb49319855182a4bf460590d4b0ab326cabd57559e7e23f4478906311f623fc6db88a711ea1fe4c3e8a8111da23bca198a6b26a648fc58391f92f1a2d049018f4916925e549ca969b249e563cb358af319d619ecc5b960f2b2238948398f2d2eaa23c479f906311f623f447a8c9b2c1e2a0447688ef286629ac9a9923f160e47e4bc68b4124063d245a49795272a5a6c927958f04ba04f4b358af30ad631cc67582df30aa0eacb9297492e3e3fcc47b8c1f2bba56dc62e94f724be2d54a248dfb2f2e499c91693512a1e4e3abaad75511da23bcbc586ed0dca22dc45e856b11ea4b043c8879511ee628c42c912927b61fa48db90cd29195d5662e8fff2eaa342447688ef11fe1fe445395912f161bb4372867b20e622dc45e98b71c4a3cb464d86fd0ad650cc5408a6b20aa4064c518eb7181621648948c1327b644443f498a52b6a4f548ec86a516da5afc86a575591ee0ae488a9754a57323fc33d92b9316e389496f4db79e7e23fc46d8cdb1b6e23e44788f3f20c623f447a83bb0686633cb4888f9200631cc62f8a8111e23cfc83188ed11de50cc5358db726a648fc58391f92f1a2d049018f4916925e549ca969b249e563c7ff925f11ea23f4a3d9449244649a460f88f70776633c6f38d092cd62bcc47d8ceb20aa))))) (q (q (q (ReplayFast.packedGroup 6 0x493c8ff8f7d16ae2d7c479901311ee308446d88f51a125d546398ceb2c6a60b462e965d1ffe607cb8a944924c6326c66d9778aa5b4ba48ff88f707b223d4b0790f8a4a3308447a88f7224629ac91f8ef52f1a2d049018f491816494492c8fff15e654b4639922f1cd25a0cc08926322a6336cbbc51ff91da23bc79f88ff28ce4ba48cf87f911ea236c30c9755286a1d2445387472e6e1e047bb88f31fa243cc8ff982d1fbd3dde38387f910da141c7bb90f70cfa17a4af78e230c8a06d4bcc4fe197023f84614956d28a55a9e67c8cfb272e5a9a77acef531415de66059779182655ecb47928ca5d34ba4479932724be519c47788ed2eaa4c9c47b8f3f11fa4ba447984a5170250cc5408ceb14d648fc98c8c5d25f24ba490a88f2a5f32c14c5095f12f2a4be49c297cb2b8a563ca2495dd18e6498c53598a111da23bca198a812be22e0458297952f964be4ae28c9b16ae23cc6848cdb20265abc579913d24424234ad9525fa42a3f7a803c8f3039209749d09323200e02641ae91a121ce187c1039306a633400c6398f3f14d64c64c5092e9160a4be447688ef28662a04af897952b8a4c9c5c097cb247e4e14ac795dd24be307cb8a8b5711e6519c6758b05068623d41dd88ff11ee326c60f8b811a12336c984886d0ff2424cbf8530995e6302c6098c2926124a3cab690a0a61323b44779433150223d4535987f261233e467d98c9272e502c93e944b2a1e3edaab6d7ef2ada5dfa98cd2e9242a23ca993c8f525d223cc12e98c0ad5f336c62e8c9b181631cc60996af270262949938c8719124e4cba387df0fb25e3ca5b977f26325eca993d35130fe4c24a958cf919f6632463d882d2efe4c9a89ecc5d11fe326c283886d11e62e043fc8d09227a181c90890ff21524ea460588d311ae1d1c60996af270262948e697ef21aa5a7c5a086ef0bc258049658f1926c2475c7709178a5d34ba4bd6947f11ea5eb412e98c0a8ff48547ef58c185aa6302bd6d2e911ea5eb47ef947f05b60b84c1c547f970229ac91f92e9168249ac54088ed11de50ccbd68fdf1dea480cbfd8b491e7e23fca339755316e23dc7bb8af328fe601c73e94b12bba23d4b0f8c5d07763f0ab0fccdb183e3f7c47f8f3f28ce5d5447698b711ee3ddc47a966b1936342467594491816587a7bbc86d1eed5eb69748b412f5a544c47a92c118ba0f6416a88fd0572448c5aa8b811e7e29ac4768cdb2562336c62e8a6b247e49acbd696ab20925fec9278f7d1ffe2d7c61088f505aa448cbaa9467193623bc47688ff1e7e1c1ca198a811a1231cc67588fd0c0e42c460596833022498c9d783d911ea0b5447e82b928ce3424baa8f3f18e633ac4768f83202e4594c2253afae864ebcbc29411224a304c67c8cfb251e319ca0597ff30fd4ac6579947f300e4ac409e93b91c363e0c1ac975d07695ffe63d97feb08b6114ad950b190ba582c30383d9057262dc38387f9114e5fc4a6e90b12bda219443598ad289a3aeca1691670e46189c315862f25164f5c76894ecaa273cfcbaa88ef11da23fc47a82d514d64ba45a097ad1702141c9608c5d07b2448c5aa8cdb2a262bcca3f980725624ee41ac83aa9eef181cb058e1321514ac6535923f24d65eb4b5597fb2092493cac78fff2eaa519c64d88ed11de50cc5408d0918e633ac47e8b0525623054c5292ed1eee498c67c8cfb31924e5ca058425105a3ca29dcd3b9307304f4ade51ff87b252441d552e9aeaa519c4768f3f25d247fc47f88ef316e19ac47b97691c2660e446b886d0a0e1c1c12e921529661dfc43e944d21323b94adc8ee91c664bc47ed8e790d423afc3f495ab1df947fea3388ff0ff23cfc97488f710da5da4477975511da62dc70997f1170229ac91f8af31e825e348ff96ab2ff63d2492794b129f2577460f97150cd660e446b88d319362a046848ceb11ea336c8608c0b18265abc9c593a304ba51029c5cb0527164a3c92997b330fe33e467d9525272e56b4a05901f2f4d430666d8b8114d648fca3388ff0ff23cfc97488f710da5da4477975511da62dc70997f115e63d04bc691ff2d565fec7a4924f296253e4aee8c1f2e2a326c6848ceb11ea302c86088f507760d0c1d650c198ba43046c88d952cd6588c582938b2621430660f88f72892587aa59c8ef11fe1c1c45393670d46558430f9006ac3f31cc9318c132c3e30a49cb944b29664302c1cc8ff0ff23894a8051cd98e6319c94791cd2f654ba697488f505aa0974c60cf8f200d4ba647e975507b223fc33587f9114e4ba4c60835f30714ba666d88ef11da23f479f975528ce23d416a83d925d21c1cb458b8114d648fc5798f412f1a47fcb5597fb11fe302c9608c5d29f24e047a4925128ea3ffcc0a8b0518266294bb48537193662dca198a81114e34248f38b5511fe19ac3838ceb11fa0d7c43e911526565fd4a5b96f3295a5eca8f3d1e71d8e0d64ac9955b21320ed47768501277a3ed4a8f914aa3cf23fcbaa88ef11da3cfc47a82d5258262dc7c79568a39b31ecc3f95252399547e2d6951e9f1f05240a2971aaad35d4cab495bcb02b097447a88ff302a5102b45c8f505aa4b0447f866b114e23b4303968b0dde17847c793671e321acc34892cb23ce4752974c8ff0cd652441d555b39bf656caa33d46725d25d5479f88fd2dca23ec9e288f30136129447a82df11fe) (ReplayFast.packedGroup 6 0xee48be539791de141c3f68cf919f64e5cae788ef0a0e1fb467c8cfb274a54949cb8dfb105a416437c90f11cf61f843b894c2a7ff23ec47a82d527fe23fc45392e90ef622fc9b392c302920514b8d51f9968223c4535923f160e47e45a4979521d53cfeba89772a7ff23d496088f89b9b23fc3358dcca83f507c9ff8fdf1e7e23fc47d92e90ef6492490a88f2a7ff3cfc47f88fb25d21dec92488f327fe2e04a0f8b411e7e23ec97488ff0ef64924479901316ae229cc629215160a59746ec8ee320ea2bcc82492c111e94126974911d14d648fc5a0926b11f623fc3bd9249202a5fec479901316ae2a0447688ef28663bd45a48b5f2cde3054c529049249e563ca4e8c5d25da34246758cdb181652b46338c9b30ba4984479901316ae23ec5a08eaf24de63247b3952aa0eb23d4a0f92e91e7e23fc47d88a70ef663147718d09170229ac91f8b4124d6492480a97fb11e6404c5ab8a8111da23bca198ef516922d7cb3792152cba376460a98a52092493cac7949d11e21fe488e885d0c0e41d447f941f11f61fe479f92e90ef64924479921511e2181c47e885d288623d48268f15215e369283acc5d25da4984857907518ce617478492851bfa3b9c64d8f04a83f507c47d55c1ab8246faa0fd2e911fe3cfc3bd941f11fa3e4c94d87f92ab2075c33a964b11fe4ba479f877b283e23cc94d81d72d1223d48918b8114d648fc97488ff1e7e1deca0f8a8111da23bca198ef5270a1fe4456929b22b2302c74d97fb28ea3e4c0eb86752ab222ec45a946f18425a0cbfb8c9b223a33ac66d94dd1f12342471d8af32c36304c614982118ba569c8ec939720ae3faab25c8f71c26592cc469293262623c2b25c67511ee5d4475d8e13116a22ec3fc88ed11de4264281964b11de1fb43bd88ad11e61fe4b9981d711da09ec092813d220a5054864930b04da3bb48a3989f0b5e4f6ca2b9168ac9723c4b8c964b2dba1be4a2b87b9313d3fae3db87bf0f523fac9eb8723213138ee3fc88ed1c761bbc2f0885d21fe50b44328e451c7a5dbaa6eccdb11ea448c5c08a6b247e4ba447f8f3f0ef6507c54088ed11de50cc77a93850ff222b494d915918163a6cbfd94751f26075c33a9559117622d4a378c212d065fdc64d8537223a33aca6e8af31f12586c684906f182630a4c108c5d23b233ec40587a9237d608696088f49f134ba447f8f3f0ef64a6c0eb8ee2a9bb178442e94dd285951be47787f911da1fb4ba88e132526592c84c814b10b2216c9ed946f290d456616a88ff11fa23ccb9981d711e209ec0928459027a45647788f8930425004a0a96691bbe3d4c0d9816d02d637cc1578e152b4a0c22949d2932a015486a908f2eab9f20b4ae74f3f91f63cfc9b2827d254623e447a8f8d242a05240a28fdf07c2396a9b2c8f325d24a8c79f88f526ca23fc45f88f905aa0f8493c950922ae60cc0a292c2a6cb4fc47ef568590ba5a12951c8ff25d24a8cbbe866b11e619cc33a87f91e7e4d948678f3f11f223d416a8e16a19f23dc86790f6a6cb23fc974977d0cd63cfc0eb88fd262623c2a0fc8ff117e19ac8ab52a39e7e23d495188f89e7f23d479f88f7258223e26d2c8f705aa0ae41ec95e11b4a507a9dbc35f1ead441609e827b11de23b488293b69e7f23d447c8f3f25d223b49b2986911e648549608fdea6cb23e41a188f507764ba447e88f126ca317c5c08a6b247e2a0447688ef28663bd4bc68f3f1682480cbfd8e7d169223c4583979521d6563c7ff88f511f20eecc6788fb20064ba4675971f25d2152447f88bf0ff223e41a187ed11ea0eec476921110ba36dc857860b1f72550c398933f0f820e748d2571f95e65e4c90a9395182a2d549768c9b2582307ca878c672e3e342466d901ca6cb23cc0e4827b26ca43b41c08099258a519412b81fd03f6469a80ecc5f11f24074757928519f2465467d4f3f91fe23bc47692e91fc623e447a8f3f11f64b04b764f3f9e7e23cc478813d30e15bb643688ff2efa1fe43398e132dda5b743dd96569e7f4ba447f866b2efa23ea974c8fb11fa23d49748f3f2eaa519ca93949123522c1447b82b911fe1fe446d8619114e61f41ee8d0919d629ac4769279208a1bec33d960f1c4a326c96096732b120e1c62e8b5531224c541ee88f511da56c406a9108a62b2a0c98a8af3221262640628a9524a14c5633d86fb262a582ca3858918dd26244c11549191fe1fe4a1a874911b61d1c7e894912f6a23d2a93d2e911ea549c47b82d524f251ca884c8f7057244247d282f526f551cea398f8f2575549e97483dd11ea43e41ae83592a06549c97495bd217255a454192e911ea23fca338f3f243a23b41ee921918165d5429b8ceb2b7a307c45388fd21f20d641ae950325864e1c9ba8c9b17023424535923f27fe4fc412e92bb1fda2d5458298a12f02361417094fb050e032cbc697392ea60ebc9fc900101a22a549b88f5f0782408caf897fb29be5e3ca7c94752d065774b79886d0c0e1bbc2f0961529d642b2b79caf32de6336ca9950b9a7e23f7aa93d52711e555a697488f511fe3cfc90e88ed07ba4864baa90f906b20d74a8198b711ea23b495d82e12ad156f647a83dd21f20d641ae950324f256f2822c3dd11e6026c13e904521714ba6535923f150223b447794331dea5e3479f88ff28ce4ba48cf8b4124063d245a4952d2b8a)) (q (ReplayFast.packedGroup 6 0x2c1c7a598c72d565feca24926127fe075447d8c9b11e20d6c66d92671fee09748fa570994d648fc54088ed11de50cc77a978d160e3d2cc6396ab11e23d24a7a90089fef4ffc0ea911d11ee5d4460f8e2d11de33ac47e88ed312e15ac82a90df2eca509c2818ebb24da61bc7fb97091a025a5cab2985d18ce5fbc6148c0b1825421647888ed1c5a23bca198a8127fe23f447a8a6b09360d6c0ea8fdd317e5dec47c8c5d21f2122c1ed83d3210a29ac91f8e2d150223b447794331dea5e345838f4b318e5aac4788f4929ea4022842cfff210a47e49a98b8125e654dc9ff8b4114d638b454088ed11de50cc77a8b071e96631c47888f51cee04f412e982d25f62d5499d9805087e607c5b597972fa253ca842d3ff06b623d447e849b21f23fcc7ee88fb193629ac91f8e2d150223b447794331dea5e345838f4b318e5aac4789085170253d486b5085a7fe0d6c47a88fd093643e47f981d51fba23ec64d8a6b247e38b454088ed11de50cc77a978d160e3d2cc6396ab11e25fec86b825d23e9402692794b09cfb5fec73e94b0a9eb4e54b4d50d799b6342460f88f71c5a23bc9ff8ceb11ea23b486b905529ee509c60594f4a57b50fc95e518fa31e3e548ba573b91f222ccb9d51e389360d6cb9391e2a9c7538c82f90091d7562d636c94e32a355d6e107820b2a155316c6b87f9114e236ca62530391b24c0ac59c14b316538b69ff90b311e952dea5b8e2d2eb54ffe47f93ff11b662d2c2dcb191636616c84258b5b16a23b447f92e911f659fcaba88f90ef655649ff929b0d021a0c45388f90f6e1ea43df93d720d252faabac8ff25d259fc47c877b11f64a6c45393ff2aea23cc3fc86830d02186483395e721ed419e47e88ff25d24ffc47d967f11f2229c3bd95750c3223d43fc90f32536075c83388f707c223ccb9996030d9e4cbc13e95211ea657b47d392331dc243bac5ad67f27fe23ec97488ff11f21decc2388f1305a23cab3fc8f52cfe23dcc5a92e927fe23ecb19861911fe1fe4879985307c2542447e88f311ee419cb1b904d1ea63a2475e550991fe5424c23567fa7fe59fcb19861911ea23fcc5a88fb0ff243cc97497a310da628c3a387491e563f4470e906d101e52248c19142a91323cc47a83bb291260b47ef5853ac6623ecb3f93ff25d223d44769853258223dac29c8ef0e0215ac30c88ff0ff25e8cc2998a30a0e1fb43a3874910b245147e896551c3958ceb1988f111fa3814b1988fb11fe4ffc33d92e91b5e1fe445f94bb11ea0eec47e94a1319e402ab19d3ff2cfe4ba447888fb2c6623dc47698bd305a23cac5ec8ef0ad623fc3fc867b317a1bf42a4943d26fe571c70e914f1e5a16bc44e9457314558ce96088f4acff4ba4b3f93ff316a3f7c47a88fb2c664edca4c5633828258cab3fd67f11e962d69ff92e9316a23ea9ffc8f527fe5e4cb6f957f1fbd5b7eb6f979311da4ba447f93ff283e26bc91588f511f622a4aa996891cbe075c70b877b0a6e4d141ee87a92001385eb6f92e927fe5e4c47a922b11f6554cb448e5f1c2e23e2aa9c8ff115223dc43688f3117e19acaaa97692aa6515447c835f0f0a1e1c7dc83bb2af25744772850525c2472c4cb872f0f5e4cb48ed56dfa7e25e4a915c8f1027a5e4c97488f524565b7cae7955511e64ddc72f98a6ab9f5e4c47a88f907763c1abc9d3ff11fe4ba4bc9877b2b9e23ec7ef825d114e63148fa55cf970229ac91f8a8111da23bca198ef52f1a573c5798f452d565fec9ff8c1f11fe507c97497932aaa6304b0d97151e92493ca5895dd11ee21b45ab88f3115a3f8c64d89af11ae234c88e8ceb11ea23ec66d97511dca302c6098fe124a6498493398d52c266354a0f88ff11de4ba4bc988ed27fe5554c6089af11ee23ecba888f31fc63b944368507115a1fb441b88450296427c8d7908f21ce597ab09cd092c264234634985d2aca58fc9428c5d077623fc64d911d11ee5d444d788d711a623bc3f693cb272e15a4b3d83430f7657449e0508d95e6307c47b88ff03922c1447785070fda23b4a198a81170229ac9b6927d260a30d461b908d258e1dd4847953d0df23a1474190f11f5e43f2b09c8f710da141c3f6909f0e5e20cc9e058d5a5d25e4caaa921511e5630697497932aaa23cc90a88f0af274ffcbc98fdf04ba4854c6088f2af2723ecbc98b0519b62e04535923f150223b447794331dea5e34ae78af31e8a5aacbfd93ff18be4ba447b98d530d2586ca248b5711e623d464d8f49249e52c47ff88f9183e33ac6058c131fc2319cb0981c91dc5584e68496131eb26324bbf579391da4ffc97488f731aa61a490a88f2b1ab23ec66d88ff11522e04535923f150223b447794331dea5e34ae78af31e8a5aacbfd93ff18be23c4c6a944911f223d460f97932a1e319c7a4924f29623ffc9ca8b07193623dc974921511e62d54aa98e8d254e302cb09d61330ae33acc3f88fcab9f573c47d587f9eb261fcb5394b8ab9f573c9ff88ff283e4ba470092152b9d3806476885d11e23f7c303904f115223bc47b850710da26bc0e487ed1c0237ac742953ca09f1bbc82755cf91e623bc9ff88f711fe4ba447688fb2b9e1decc5b93df1e7d573e479825d318323e447a83bb25d223b49ff88f730d223c41a183ad274647d29ffd3ff11e623d412e98c0a65f363cb1b536da6da4cbcc21517d85aa) (q (ReplayFast.packedGroup 6 0x23d49ff88ed11fa38b4477970911e63ddc7b4856b0e02073c24e8edb0fda3f2cb1596170c32141c4368eed260e08dc2d992db312a0974c168fdf2f765b0472482d51ea63bc48be909d22323b3cb04824b206a10fc9f68035230a536c7bf8efa9db723d447b82d51db6441a7b4d3ff2e1223cc0e78edb11fa3da476d88f505aa441a7b4cfdf1ed25cb276dce2d11de3ddc76d88fb0ff25c2447993ff11ea23b47a487010ad6186446d90f326f2141c3f6886d2c56628cc0c95870b622164c1688f925323924c6b95a6a6f323d447b937927fd3d2647d8a6b247e23b471688ef28662a0477a978d2e1251647a48b5716824ccc479901330ce493c9ff81cf1eee33ac47a8b812cde563cb7c85070fda326ca0188f918ba4474c6b88a72b4e4854b0b936d160a3f7cba191231bb26294c0891e119b6499c865887f237a2bcc79897a130ba5594b4b927126fe302c85f50cb91da4ffc71688ef2e1223cc7bb88fb2df2326c535923f28662a0477a978d28b23d245ab8b412666404cc33924f170259bcac787f910da500c47c911d18ba23d445398d72b4e48547ef91232e863764c52981123c2336c9338b050fda073c283936d2c2e33ac87f8af318163cc4865954d250a61746fe969724e24dfa8dec86d11de1fe430397f10eae46f49d593612645500e9ff970911e623d4c0c82d5305a3f7ab7cd06311ed4dfe47a88fd27fe5c2447982d5303223e488e8c5d19363bc447d8ceb11da4a14a95939126d64dfc67e8cf919f642441ad83d908460eccb7c940304e25f7ca5b4f77ae1223ccc1688f0b163400c7a55709a7fe5c2447e83f731623ddab84c8f51eee56849ff8f7711da38b447788fd11ea5c2438397b10802606490c943f1ec63bb489557b1a7fe3ddcc5888fc9eef3ddc47d5239aa9a31ec92595652d2e498c91c8f472f6233f4bd493909eef418c47688f91eee44fc7ef972711ee38b447788f10e0e4ffc1ad88f505be62dcc6b97692dfa384c47c85372ed64824b9d93d2a27f4ffc47e88f507ee114489f537fa4725ec47a34f7791ea3ddc16a983f27fd3dde47c972711da38b447798b72e123ddc47b972711da38b447798b72ed2384c8cf870730d223d49ff835b21f23d8c29e8ff310da141c9bf8fb30c3e4b827bbd72711ee5c2471688ef27fe23d47ef8f77027a3eca7bbc8db0c323dda831d3ff11ea0b54c1f5727ae4e23d416a9106ae4f23f4b9390631c5a23bc4768fdd27fe075447e88f72e12126c38388f506b662fc7b48215274246847768fe521f1418e71688ef11da3f749ff88f72e1261a443688f50c3215ac1ad906321f23fcc9b7874725e13f7647e93ff09363f744768e2d11ee5c249ff835b11f223ec7ef88ef0a0e21b438388fd244a18642b5975b03aa4b648f18fc129fa1d1cc5a94e32e7e48249f7575b91da38b447b970927fe0d6c7ef88fd093623bc38388f5027a0754c5f984125f643e40c4819b1fca5d6c7698fcea44b04f412e92249e633cc49148c1521a55bde1ae81d32ded3bc622a827f1de1506eb54956728354dae681936aa4c734049b558a5982a6292bd8cd092f6149d66849274a473342491c56fbadf6498a7ffcfff24c55fdebfb92609e975bec9305701ae0231a2bf7d7ef18d1478e8f188fea18f431c4784fcf88023f3a9e1c8db27854bd637d92f4a9f73614a7d4edb8fde3b6a948cd8725215c2647888f72e123d2ca6297b71c5a23bc4768fe3117e19ac46d856b21be576428187851ca623eaa62cf4b11e24dfe9ff9063027a3eca7a5d70911e223dc7a597b711da23ec3fc8e2d11de4ffc47a867b11b6440c2b586fd21be4dfca62813d0a0623e412e834f091a07548c3966b1b7a590c7cc930b263e3a7476792b31b893d2e7a594eeaf6f5edc9ff54efa7fe23c409e8fb29e9723f447893ff2e1223ec47b9103277604f41ad88db0ff223d4b0b8f4b091a0eec0ea966b29de0ffc97d964304e60a14985917b27fe23f40ea94ef1c5a23b446d88f5077619ec47d87f9114e4adc6d89085117a22dca1f912b1dda381c3f186ed1db145eec67917b259247ac21f807b1ddd3b6642d8ed89e975c2447d88f7220623d49ff96171c5a2a0447688ef286629ac5838f4b247e3bd4bc698c72d5623c49ca969b26a63d2480495dd027a2bcc1ad90550ad6236c6398b411a12307c6758c5d2892326cb358cdb210a53dca1390f9305a4bec1ed83d316aa09cca6a93512aca44d463d8c672a1e48b4bcb96c3087e4b22a6ad4d5087e48da842d3ff06b623d47f990f8ae135c249ff88ed1c5a421447888fd263a075424d835b23ea41aa98ec1d5263a23ec47788f70ad6437c28185490dfa453c98188f927e61994c4b86e90a6e1fb4ba888b331263dacc0e931f1ef6176c46a872f0e4a569c342908706d2449caa093bd2ba246d2b84d08511e24ffc47e835b20c607548a891f5841a47d2842d3ff210a23f40ea931ca10b38b4842970911f629ac54088ed11de50cc47b93ff11fa23e462e97511ffe4bcc8fc93531702183c90886eb10ba15ac37e976503aa546c371905f1d7661bc2ec931f09360d6cac08ea2a5e723b49ff8e2d11de421447c88fb18ba326c535923f150250cc77a978d160e3d2cc6396ab11e24bcc5c094f528920d6c66d911d24c2499c7fb52f3a10a23e488e8c5d14d648fc7168a8111da23bca198ef52f1a) (ReplayFast.packedGroup 6 0x31ccb1753fda7fa47f46df8dc3232d56261af9588aaab5554a0388f4aaab55541ad8e932f6a23d2749ce932e963e0447988f122be23dc852886d11de57bcaeb8ff321f223d2aebc8ef11e2186447b886d2bad3a4ea0488f49f035554ba5915f1f02502447a4f8191ea23dc85288f10c3221b41e196292f6a43e47c088ef1fe63b14aebd6c72782575c7499646a2bf5554ba588f122be187c79d515faaaa0d6c47a88f7214a457c47995552e9623c44368261078600dc9a792f5286e532c47c8f9d11f65da4459910b21f223bc7f993630a0e426aa65c0372aaa5d2c47888f710da0984a658f032579532e477850729954d3e9a79554a2bf55540f0915f286e3dfc47a83c324020eb2aaac8f72aaa4dac47a88ff11b65d2c478861910da50246cf88faa997532cbb68e3525c13a4674893ef1dc95556aaa88f507863f0c80882e105b60d7478881d12a8d555647a974b11e20f0c7e182e105b6555430f9334aaab5d2c478955511fe509433588f51e0e23bc383940911ee23ec66d8b0515025f6447c936b18e6302c5c0886d183e367c9b8974b11e223dc436942511de1c1c2838e792ac223d41e188ff1e0e3f0c17087f911f24dac13095c30d461a840a28dcd1e221dfc87c8ff326c64dbc9e090dd23323a64af15371a6e25fecb4193b30efe0d7c3c0887d21f24cacb8e53b391fe4eccba58b0515025f649b897fb296223e447b936b11e221b4a12866b11de1c1ca048fdb10b65b046cf88d720ee33ac42c964f2ac21fe4bf88af330f20f0c7e182db05c2326cb548261006e3e746e697210d221a7c9e488f711e2141c73c88ff11f222b462e8e4b1d3e3afc9da8ecb23823e5c89c926d1d1633ec4068684a7934f241d8835d1e22540ca74509ba7824b8484d8e99267a4662783c34311ee4dac47a803707865094ba588f110da0984b4e8f0721f258a416d88ef1fe64d8c9e08e992eda187c99a576d91ee23c447785070e0e21b4bb692e120fe399c99e919caaab23d447d94252aaa23e447f88bf078619acba588f111ee21b4bb487f911525df47bb93ff22c6234c46b835f0f0a3ee47728e1305c20b6cabc95630a0a4cc489391cb0f5e541c9bb8e5f30d23d6ab63c8f111de1c04b63542591e623d41e194251cbe3f0aa12c8f726d623fc47d87f911e60984ba588f1284a23dcba588f10a0e23d4ba588f311fa129447888f726d623fc47d87f910da0f0ca0494351f860b6c803542591de50948a0814b286949b6861926ca6d753f482e8fc2a72348ec9c8936aa2c7458c1af934a9e17525489853b5a76a3c2ab17d62f1c5e4d426d4cda92ca54036754900c9cd74c347354f0383d63c0a99ec8f111ee141c43687072eda4b8499e853d21123d42998c8f111ee21b4998899726593d6e13080371eb6551a925cee12ac14d466398c5d11f24d4492597d3278d58be62e9381273e317447c9351249658bc817578998e6400cbc4585db0ba3cf49264f7791fe22fc6e653ff91fe19d43c39162b08356ec7c5539199b64e42921cef324855f66a0d97d8adf74d44b7d520dacde5122936d26724d94dde9489376adf7499cab292d2ac530b841d64f4b9e9658a4b7d52d3ad2e533493a926325a549b69a8926d2aca49d4b4b926324194aae95598409edb3db447e93ff1eee0fdcb8488f3093a47b27b6c8fd27fe5c244798f7707ee07847b693ff1eee23f41fb88f51c7e62cca738fdeb16723b447c93ff31ae23f47bb88f507ee62ccbb1930d115a14dc81e82df1f853dde9ff8f7720c6186430f9594a0c7418c47a91071c5a23bc7bb93ff11fa418c476970911e60784b15982d10da141c1ad9151093a23d487c8fe51dda0824983510791ee0b54883506391f64ffc7bb88f511da38b447790631b960b6cc16886d0a0e467cb8488f311fa12748034dcbb05a3ddc4768e2d11de418c6e595a1307e307c9ff98d70a6e302c454919f17025c2447981e1286643fc579961b273e336c7fc8c5d1db631ccb848a6b11da38b4477943315023bd491f8b81270a5e34a2c97fb28ea3ddcb418f391c6e3ffc64d926707a60f6c7f993ff06b6141c5ab88f319d623f447a962b1f865dac991935f07823d7c13d827130862c14a6f927d24da48e287fd8d70a6e1fe4454886d0a0e467c42e85e121fe50ec827888927363a0cba99712b07f4ffc47a82d5307d56869ff8dcb1eee3b6c71688ef06b65c2447988fd093a23d4ad0981929fa0b84b2192ab013237dc87c836b2c41590e47e88f3093a47b2b10cff32c420e2ac0cc8f530324ffa6e5d70911da38b44778f77305a467c9ff88f303c223d447c981905b6372a831d06311ed60b6b8488f3305a418c7ef4edb91f63ddcb8488f31c5a23bc9ff88ed1db6141c3f6964311f25d447b48ee50a8a07847de8fcc9ed323b49ff8e2d11de3ddc7b48edb20c65c2447981e12c8623e4459853710da1fb428388fd093a3ef47e68eed0a7e15149838fcb25c25584a7e8e130bb639d47b7826d0dd2526cbb587ab30d53ef6b1588eeb0d71ed482056439db63ddcb8488f31c5a23bc9ff88fd11da590c47a93ff05aa6062b21d6430c321854c35856703c23ef4b159718ac8723cc47781e110da1fb428396432dba5434397962b1f9a423c776902cac57439c38093229f9723cc0f0902d84f640b2c35c61530d63b9276dc8f511ee4ffc16a983e9ed3)))) (q (q (ReplayFast.packedGroup 6 0x37446ea525991ea302c8918e6324b146867b691a111ee501c47a5811b0225bea938cf6d03a250e488188faaf235e44938927527223d1a8d0d1a1232e3db412f813d2abe23ec88192dd11f25d1c9e188ef06864ad49b593a6ae8f336c7b692dd11f2267cba3905b294a557c8cb88fb10ba1fe485786070c4a182c04191a1027a097c45f88fd306e0efc1a191ab261a45bcc6888ef294253f43a38e1327ea23d4761803720660a94061909929ca16ccbeb54a191fa468447d87f92abe217496e88f91eda0d0c04193b12e8e56441df95e5072e267c82d91ab29424f9c90a8f6d006600b47d48ebca42b326c47e955f11f621743fc91a127ce465c7b695551682440c90a8b55215e181c5839837117e4b7447c98d11502506c999834301064ec4ba39591077e57941cb899f20b646aca50900318be2e0409e825f18e633ac06196b7160e3bcc90197fb1cfa5a946d094fb11e95a96b1196a5241a5beab5bcfa91f165adc87393a69f533db4aaa825f29163ea46f19372ae8f557c8cb88fb10ba1fe4857860725ba23e48d088bf11fa60dcba38f6d26d63db4aaa8b412abe465c47d885d0ff242bc3038b071de64684881860b242a2d5443b86251d4622fc96e88f9077e0d7ca5e930d234a0e5cc3a917724862e04bfd924f0c223a3c75d8e591cba468c66d8c9b0106400c62f813d04be4ec46398ceb11fa60dc9f390c71502506c999966f2b1e430c9338da711ea00dc06194490b665becb77962321ce5adaba3c8ef31a363449f390c6a5bb557c47d885d0ff2465c9d8899f25ba46847b6825f28823f9c47a52dda15e4b7494d555f91f6267c8d0955f27ca5d1c96b945b1eda632cc1788f5078637bca1f8ddd290650e2c65cf6d006e23d2ba3c8bf25ae5d1cc658d971b32364c7b68c9b133e31cc9d891972342557caaa8b4115e651e4935813d04be33acb2796f72c4a23ec66d87f92c4623d4857803707865c5cbf4989b1df2307c71292490f2e1e046058c5d1e5a3b947318b81242a3d0c92c8b5524065bec9999740ac4b267c8d0955f28b64b5cb7b88fb11ea1fe49d88f6d04be05a4b129591232e593c857899f07865fa471287812bf95bde9f288faa5af3db496b8d851b06267c8d0955f11f64f9476f88f4a5af516c7b6899f2762465c8d0955f027a23ec3fc93e525ae3b0cb7b8ddd254a4d6cb2790af26aa3af4019939d11f63894afe539d91f20efca1c948391de362c37e8dbea5af468447d8f6d25ae520c9ce81111d7237947b691a1133e557c47a93e52d39520e4cf88bf2342557cc1b88fb27ca3db412f88fd2906044c0888ebd1d7201f415b91fb2529520e8d08f6d28b6520cb3588f4a907555412f8ebd00fa08846e0929591ea00dc94a539d806606c49ce5355acd623d296bc99f2342557cc1b945b11f64f943fc813d1eda097c47e92d71d724d54a41966b11e9520ea418d8f03624d6cb2788f52c92471470f548391fa22fc15b899f2342557c47d93e528b63db4aaa825f306e3af4a4183d307b6548cc1b88fd117e0adc4cf91a12abe23ec9f291fb1eda383c1e38fb11f85548ea918db30715383e707813d1eda097caea8e0b04e64e0a705ce0f1eda242470597eb11e9609e6cb8d9319b6588c969545b9eda3f9c47a555f9eda097ca2088f51fcf0f0c7f351ab91f20efc8d551a191f623c48cb886d2342557c47891971eda23d41e1886d04be4ec44cf93e52e2e516c76382db0766376c9b788ef304e57bcac1545b933e4f94a2d87f911e223d47b6950331a656347ca94e9287d634ea2d950311e2465c45f8f6d11ea267c9f29717006e0f0c436825f276223f4c1b88ef0a0e1c1caf7958331b2030cc69937327463b047ea83b327ea51346d0936f24f623e471487471dda1a7ca9a93c1071644b4b279840b1a723c443688ef2bde1c1c283945b2a0623d47b680370ff20f0c8cb825f2762267cc698111253a4794a578f9522aa41bc9fa93ef1c25634e47891971eda23d4b8b98d911de555412f83c3006e030c2d9886d2bde1c1c283945b2a061fe49d8899f287e3ae4a7283b327ea3b046d0936f24f6521ca268e290e8e1a7cc6988f9319e43dca9a912d1d22416c8718ebd2c9e56ea8d0cf6d11ea0f0c47888db1f860b6c9d193a100ee0d748d098b91bba60a41d855838ff2020cb6588f922aa3894a2687812b054f961a193e4a8b723d47b680370ff223c48cb83c310da097c9d8899f1d865bdc0e9807706ba4684c5c8ddd01863bb447785b324f61c1caf796ef0766516c84c8f95291e53647128da89bbb074c03b835d1bb94f068e382b92781465e7b6940911e95296aaa81d1294937566ea8216aa2b5454853544da89a4a6a6d3c8f9077e020c62f82692066369c8cb8c092702488cab292d319f233ec8489623084640849fe80fd01f6124c78f52a984d2593cbde92a8a92b236c94d5199a332525489b53b1a7624dac7b653b1a76223dc43f88811eda5e24a6892d110da57d479d54d1af123db447a83c310fe21e444094d1276223dc47e88f1281a097c47d91032ec200dc9dd813d11de55f497d83ff1b7e3b7a97dc13d25f60a14139961703aa600c8f883d3076136fe12f8d83315201dc6df51f19212575421f91f09b7f3bb4853578991ea50247b653b190fe21e444094d12c0a4ec2b17d2232c5d5e6ebcd9788adf7430cb7d562fa73e) (ReplayFast.packedGroup 6 0x5247a3813d11e25a847b688f911ea3d7447d98b921e65a727a3c13d11e23db447c808311ea0f3c01b93471f7e63647a38149028a51f4b708f5d05b650fc9d188f7264a486cac58eed0192439c7f24df591ea23e41538df51d115b3e42e96cf02e259dca7e9758a55f607c95797b8a55309a408981ad2a165a84954507383aa41ca91dd23b268e49d2ba6c6fd2e99540ea8188ecad975b2caf288fea8471234a114f4784be030a950c1c925413eae7d58f6ca09b5554826523ba4763d1aa2ed45d2b455556aaa8f6ca90755547b6523ba68e48eac6bd8d711fd4aa695488feaf9f5f3c47f5423a84623fa7e2cfc511fd46868d088fea92b525447f544da89a23fac51d8a311fd440e88188feac93592447f4fad9f5a23fa961d2c311fd5b2eb6588fea86b50d447f5441a88223fa902d20511fd49c640188fea43b1e0447f561d8d0623faaa3c9a711fd4d063bf88feb1731fe447f50f9910a23fab82c68111fd5d3687387012e9a23c2b02d7a311e13f467e888fea2c333acbc84fc5a3423f148b058d79eda1dfc1af98d72c0a5c140e9929f29a623cc47a90f926de62e2b82d70506be3db4c6b934111ea5a747f382db2a8d58167b6940711e9534e03b94d2a6834d04b02961ca683236c7b688f106be23dc85297a311f5635eb828f6d31ae269c3c0877f06be39ac46d8f2d268223dc85288f5243a5a741e188ef255249c4a1f929f11e6620ca4188052e614aa647d92a931454d06b02961c9cd73db4a1c8fe711e95c161af8f6d2e0a23d2957c8f5255e3db473593412f9e4d1c47f57cf91b6568a9a0cfe71ed94abe7b68fe702924abc9a388fea55f3db412f8e6b11b650e41e188f1280e094c7e188f721ce0b6c9d08037286e4abc1ae934121f25f3cc544e6b9eda23ec73591cf268e4d24adf906f29fa23fc3fc9531163223d401b949322364d1c9ca88f111fe1fe48399316a927524c9ca88f111ea00dc88d9347249223cc9a495bf20de53f447f87f920e6229caaa825d2a62414458c8d9700fa576cc1d978f2b9a030c2c181690e4a3704acd8ea906da5702a49d4932262110cafd90af2f914d2683791cf268e23fc3fc911b114e55549ca88f116362c649a488f710da1d1c3a488f51cd6492494d973711e63b74221816102d23cacc07946b307618d43198e431cae39544779119229639bc2dc85ab1f0e410276ece6b11ea00dc837905d29fa37bc76e4e6ba0de4174a7e835f07594d2683794fd2c3a446c9a3906f29fa23fc3fc88a7272a23c447a803707863b7447a8b1b1632365c1969349223239ac8ba4edda2364d1c92488f320de53f447f87f920e6229caaa939511e20974a9890511632524cbc795cd307604540b48edd06da566a837d3472236473c47f87f920e6229caaa939511e20974a989051163241bc47a84432f7a0f0c6cf96b9306a5624a0e934711fe4e5447891cf11ea0f0c3fc906f10b65ef4221911b20e6229caaa825d16362c6432c865f2a624144b5c98352b124c346f791311e164924aac978f00fa1f84479983701863ebc83c900d1b8150769868def22624924a0e978f11e6030cae68dc106da3aa4b034d9f91ee21b498b8d9e9b8337046dd822120da456a8e7d40911e93b7647d87251dba473aaf2d5e51be2474a88dd11b1eda495c47e88f5006e414447c95311f16020c12e83431d5a030cb298493092236d407e91fd07b6616a92bc8f9077e3db288dc8f90686446a9a4c8f526920a9c1969256a23723f447c911b268e23ec77288f91eda020caaa825d16362c640e39025308e411c8d288fb1dca23e47b680832f86524c3fc88f52b220f3c1538e02a34b4694be682373076124c0b3988b077e030a8d2cf6d234a23ea88dd11b11fd622e7b688fd01fa36d4c458f64a34b23e49ca88f10ff20efca4988f92a622c6447a8037054e46946d6918eaf8723ec77291a1308e40947b6955504ba23e411b87f92f85611e77288fb11e6611c83687f92b21611e47988fb1dca611c8128b1904ba3db4aaa88f9010608640ae95a2a04b075c0e4902522ad3b9647d8f6d272a23c49a388ff0ff21e1c3c28ee511ea23e41a9939511e243ccb4e507391fe075c0e49073204b46844794d8b9b06362c812580b84be602c8cd534791f63db447a93472c3200dcb0b835b1e76372487d81d521664b6498088f7266e4dac01b9317286a21b4af4977b2c8e5b1c87c964f027a0f4c1ed971123e14c064789301027a23ccacb828504e64ec41ad83d321f14ec68f8977b31ae236c453867b2762226ab0cd0fb1e76183c1ad90b31eda075447a83c3268e23dc9b588fb25b2440cb0c96b31f8658a447e82db255600dc6df4f3b9e763db40ea940d11e23e44873825f216623bca1b949b11ea0f0c9a388f70a0e4cdc7e68eed075a604ca1f53379fe643e2af4c86d26d6214279dc35b11ea3db41e18f3b2bd20b6ca8155e99eda0f0c1d65503806e4abca8155a99eda555479d825f2b520efc04195e902c6466aaf4cf6d077e0d3c0ea940d11e24c5c7c890e71e7642cc47795e9266e0ec4a7e88f71fe63f9443685071dda4b84895930f1b3a53c26e4cf6d11f20efcaaa808303aa12341a791a72b520ec41be837b225653c46e48edf11e943ee47a8f6d06b65c12859d0b311e95ace87386d51f21620e47f91a1310537466e896b29f573eac4b690fa9bab)) (q (ReplayFast.packedGroup 6 0x6214a3c526ba92e49aa80ad88320293e8e7d188fca1cf620c5ab5885a2062bca7dfcfbf286d620ea049437310623ea881d40911f650dc88191a0a72750249c99436a667525c999539f9f864e7aac6d58d1ed9607e809981eb0cf404cc3357159f865c52b41cfc32d055556aaa98852b453e8e25295a2ae6f55acb9b9436aea323ecb2497512341499e64d9266aacb326cab2529fab464a7c7b64fd19fa250da9b3c701286d501e01b8f6caa9f553cb2458b9b17223eaa07c86d23414d2e1348f6cae070f0c7b6544da86e592447d8fbf1fa25132a04d40911e955ae47d956b2c9323f4ad18f6d11f20d0cb24970326955026a048f6ca86f568c7b681c9253e23d4a1b83c3281d404e80995a2a92f55545a04fc39f86307a8d0c8f71f873db447a83c305aa3f0aad1d5a32c9223cc8d09497280e4d9cab588faa80f3db4a038f6d11e63e8c12f81d72b465924a4b91a111f6556412990e7287223c4be7861f2ba623bcab088f50d3250dc0a483c32d3a3c441d88f632a05501e47b940711e9568e7b6814b2b4623eca4b88f32342455caa58d8d26e65f3a6c6c8fb0296568c6c688f92ad64e8aad1cf6d11e6075c7d195a2aa97552c4798d831b0e51749d1956b11f54e8ea4b88f323424d9aaa5cf6d05de552c47c569d9eda0d6416d969caba7574c7df88f51eda0f749d197b529a60d649d04e2b9c5638a493890f6aba723ccae99497249223eaa2ecf6d03ae3e8ca2e55d39eda574c47c549791ea3db4a4b88f926824874aa3835f11e65c5ca0488f711f6620cc5c8f011eda525c47c940911e60d7c90e934111f6620cb8b88f70786097c8d090f92ba251041d895f31fce094c4788ff311de57f4873886d0a0e4252780cf010e92540473588f0a12b425497054419eda097ca204f0191e63c047e254979eda0efc04194971eae592447a934106be23ccc6c8ddb1eda3d5cb2498d70106525c47a98d902224d041af88f3287e42eca3e936f2649376e1d98ddb26de51f67358f5728fa23caa20cfe728813d5e1af8f5711e9525ea4b8f6ca8fb620c47d4d8d9eda361c6c682ed28f93d2ec188f4ab1074d1cc415749a68e5d22a1ad34728693efe9a38fbea4e34d1c93858a3a68e628a7a3d3471e8d635e9a398d6af9f4d1cbe74fc5a68e3f128d0d34723415e469a39790a89b4d1ca265827a68e609a8abd34722ad440e9a391029f5b4d1c7d65737a68e5cdaaacd3472ab149269a39248a8834d1ca205367a68e4d9a902d34724093f469a38fd09e034d1c780521da68e48727d1d3471f45553e9a3954eaa8f4d1caa35341a68e4d02c5cd347317155ae9a3956aa1f34d1c87c5305a60a5c04bf78c5d2b5d3d2e7a59002ae035c04bcd542f8c4650ba9c9c8fb2726365c6ca8d8f2c923db447a8c0b290600dc5a0944500fa09a41e196111502559c93588ef221e4d1c7df98b92ad6620c47e8ceb11e62d5c80a8c9b30fa448cc4198b92c9255ac7df88fd30fa5254c5c96492ad63efc47e987d3106075cb82961d259e384cb025495a92a389490e8f2d20e65d32891c8f71842448caf0925918ba4f940eb907b259e483ca0c8cdb11e22c14b548ee12d9e18649998af330ce61e4b419817255e5fdc9cf92672f426174ab2916125a654ac6fd8c7b2a7e13ec9908c72a7cb62e49f2574d9b2e363c967920f2e9a492a887c56b221d4f9615c83d927ca38746dc5883ac923efcc5c956b31055d26ba4967130214e8e9d19544af3731ecbcd500398be23e480191e0a87350e47b6564991f20d0c7b696492d4243947b696492d424d1c7d588fb258223dc9508f6d2f9e4294bd152a1a54223c2b24c1c91f573eac7b688f511f20f3c9d183ac9f574d1c47991a129063db447a8fab2d4209a447c8083079e5f3cb248d831b0a3664a1f94fb1bea368475e8dbb2586508ab24cf6d04d223e404188f5079e00dc06188f32c925a847b69483268e5f3c47988f511f662e496088f704d223e404183cf006e44847768db520da23e47b691211dda23d401b83cf04d2020cb5092c111ee439c06390a71b1541b612b988320da5b2c7b995149b333db41348037018559267b6826911ea5a849a397cf11f662e4b249883049d4b0647c92c111e93eae47c8fab2906044c6cc8d95268e5a847b6826911f2020c47a803711ee413447991a1291e23ec7b688f5006e23e404183cf04d256a406188f702264d1cb5098b9295e440c85795a90c0e4fc447850afa15e5f3c9488fed25764e8c0659192a91f523ca8588fb2c9e37446ea92a503ae41b447893671e8e362c1af81d11dbd56a647c88f52d424d1c47b904d11e6044c7b68269006e56a4ace81ad2a1640cc47788fb1eda23e404183cf30164ad47b688fb22063b1c99a52b5a56a4264c5c8f6d1c4e3b14b428f5d2f9e4e8cb4e559da9062d04540956724d6567447c88f52d424d1c47b904d16aa45dc4798c1f022636546c88f6d04d2020c6058e6318be23c4b54933311f6619c92a9623295e5a0c7a38b812cde326ca24939f31b262c4c348cdb24ce488cab294cd2476498c6759696a13323bc84c90c52ee53d1e30c98a2ab5323d447c8d851b063db4a1f83432d395a8647c96a12b5223d47a3813d11e2469ca7e88fb2f460b5447b51a79eda520c47c96a111ea12341348083079e00dc1a791a701860754a45979d1b560594a6b56a1828a) (q (ReplayFast.packedGroup 4 0x50d6478981fb03e50d4a3c8e2b11ea53f482e97cf2e6e3f441af958d1f5a5a64a1b4fad91de3eb49b393f5290e15f47b65487a90e46827d6cfad286d607ec0f94351e8e51e471588f529fa4174be7964f2f7a45c46f7973706be563447793672332044c9a591032d7a46828ccd34b23313d1ea04943711f63d1c8d0581f94da607cc428f40b03f4cccc33981f21ce6214a4b8f36b03f607cb8a954f11e24e54c418e0511f94e565409395160e31cc80a88f518164d1c9cf8cdb2ce260c47a592671f8658ba933d2672aca5e44a048fbf19d6609abc8d791260a4d647b65305a60a62148739554a60b592464d8fc32609553eaa797512ab25cdc760942f287257b4a0798a311ea23c4b2797bd2e065984881982f1ed95986b30983d1bc63784902583da20660f2715cfbf281238ac8d0542fa8123efc8d088fb285e50daa1ad409317250dca1a91a0a68f440ca0494371eda46849a392a8b14750248d088fb314650dabc8d40919d65e4280ad0152012439ca4b9013248d4cce8739332b0cf4054c335551b1724d2cab59550a387440c9c991c31ed95ef6bde8f6cae6f62e47df9736aab33efc47d95592c9159c69c99670a54b4e4c952505da0ba3db2be7c749234150e63119436a8f31864a1b55a391fa0494ad1526b8c4250da80ad01524d6) (ReplayFast.packedGroup 3 0x286a568c47a9703280e4d1ca269867286a568c80a88f519b6302cb419347280e3b1cba893412c915d46ba888fb0e465922ba8d75123a21d1c8d051d1a3a25564aa88c73238e4a7cc15934b03624a94b6493932c455b26b648fbf28120a9c62e5409a812440cb7396489f7f3efc9c98ceb2812326cba456c9a7265b229a5d34b220662e4ab596cca3a362e48e8544da89a50bca1c95ed3146593c8e18fa31cfd5136a1a88f5268e501cb81944d1d8a49acc51964f253e50fc6f791c2a02b4054c33d867303e4ccaad1d5a32869607ec0f91031e85)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84004001000000000000000000004000010088000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84004001000000000000000000004000010088000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84004001000000000000000000004000010088000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 87, 91, 100, 122, 204, 218, 230, 235] 0x84004001000000000000000000004000010088000000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

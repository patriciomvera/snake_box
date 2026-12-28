import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a844))) (.fork (.fork (leaf 0x104159) (leaf 0xba56d236)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de344678cb)) (.fork (leaf 0x1021c437831) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a62cc49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xca58d240)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1141f7)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b23544c859)) (.fork (leaf 0x1922a444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xea19422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xce595242)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433827) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xde19c2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be27c4781f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0x15626c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb6565234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x132834))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd5da4246)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2444788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220430841) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63ac5d8ab)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x101147) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10f1a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16a2744a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x121812)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb4561234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce19431823) (leaf 0x123896)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1622b44682d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x72064)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x15224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x122894)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45683d)) (.fork (leaf 0xde19c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021f42e83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c658c3)) (.fork (leaf 0x10116f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d2394718c5)) (.fork (leaf 0x13625c49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc8589310)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a632c61883)) (.fork (leaf 0xe21b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb8569236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124898)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62f45d89b)) (.fork (leaf 0xea1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11218d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbc5712e0)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xcb58f240)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1a433863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846e8d1)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ca1d432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2c45688d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc05792f0)) (leaf 0x16a2cc51833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1101a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10915f) (leaf 0xcf597242)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d1e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ac2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f636c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c48851)) (.fork (leaf 0x10c175) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1b432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11d80a)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b899)) (.fork (leaf 0x14622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcd593242)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xde1a433827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744d895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c63897)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11f88e)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x202304588a1)) (.fork (leaf 0x1d61bc3584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb5563234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd4da2246)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45288d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e88c)) (leaf 0x1111b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0x15226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xda19416825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da394568a5)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021c437869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39471865)) (.fork (leaf 0x16626c49883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x120890)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb956b236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd85a9248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10f18d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4688b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc568ab)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcad8e240)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2844f81f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235462855)) (.fork (leaf 0x1021e42c839) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6604c)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbfd782ee)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c32829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac6d8cb)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xced96242)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45689d)) (.fork (leaf 0xd219c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744d895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc758723e)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb6d66234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e234467851)) (.fork (leaf 0x102175) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd5da4346)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ca1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x10e1c5)) (.fork (leaf 0x1da1c43684d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbdd742e6)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc29833) (leaf 0x130830))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x121892)) (leaf 0x17e2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12620c09803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11f80e)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ea1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1da2c45682d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11e80c)) (leaf 0x3643c85d0b616628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb0d5a2b2)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd0d9a244)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xee1bc33847) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2d4568a5)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x10a16f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x16625c49883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x120810)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b43584d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8d6a236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd7da8248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2744d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c861) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13a2540e815)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcbd9031e)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc4581300)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a804)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2c45688d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6b056)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x13224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1be36c6b8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf616c1d81b)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122814)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde19c31847) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021f43a83d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10f1e3)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc7d8830e)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631c61883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb7d68236)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x124818)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1d436865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a839) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11d88a)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a433865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c678c7)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xcdd94242)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee1a433847) (leaf 0x12781e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2844e89b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1f61ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5d64234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1ea1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1131e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x610a212422843084)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23646a899)) (.fork (leaf 0x19226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xee19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x114a27)) (.fork (leaf 0x1ba2844e895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b85f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1021c437851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc9d8c240)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb9d6c236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213425845) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c26880630425130e0898115057d130652a84d8897f23e447d82bc8437086c5728216897b2a5448d829d123d0d3e27587aa86970d3c1a582ba89370d541a982ba89170cc419b82be890f3c9c79b438f871e35fa23ec38f1af911e61c78d7a88eb0e3c6bc4469871e35da17fc2ff1925118e17f8c90887f0bfc647443d85fe323221cc2ff19150c5e18b8c84886b0c5c6414431862e320220fc31718fd106e18b8c7c867f0cfc6334417867e3192205c33f18c5102619f8c6088030cfc62f43f98016315a1fbc36b18010fbe1b58bfe87db0dac5fe43e786d62fea1f1c32b17bd0d261a48bce87bf0d245e6436586ca2f021bac365177d0c565d88375062a2e8a1eec375173d0f6e541888881332a1404c405b950a016a15cc2b9110e2a621ecc3ad07350f2e546875b164e1d621e2c75f0d761cb21d3c6910d262a9a1cbc10b15110e3e6b980031ae90e0663486c318d5075e0eb8a8c86ff2a2c397857f060d06c60d8872e80ab2a4c184805506210dee545872d16421caa1b7cbd717b20d9e2eb8a8e868f17b454b433f98b60b2c62e431798f231ec0b0431398d22b7c6354305992a325c0c5c18b032e2a2c37a8a8c85ff321c1698c8881eb311c6228ad9183503ae61780eb1861002e0058c41185e30c417e800b06d20dac62080f517e23004609800b06d60cac62080f51886309c6148c1b181e2ffc1bd8bee85fb301456a8c0681eb30c46178be715962fa2005c37f01ea0dac601836917ea0d9c5f2834917aa0c1417f8313062e0cfc17e800b1e6a3ccc5b2400b80162dca17ec2fd17010cfe19f8b8a862f0c5c5cc431386262ea217fc2ff17710c161a38bc681eb0dac1b4832b06920d9460b8c19180a301c6008bf117e62f9c5f48be1179e2f0407a8315060a2e845d18b9d1722057c5c740f597622eac5d680f506dd0dfe1b58369065630ac6168c1b06f2304c6008bf306f72f7c5eb8ac717b10de660d8c05159e301a1bac375171a0b1c5c74375860a2e421b7c66515110dae5fb82d117f10da6195836717c50cae1b4836b06560c541828bb3176a2eb45d08ba3173a2e440a48b8e86d70d945e1436986922f421b3c36706ca0d1c5e2436786922f4a1b2cbbb059a2ef21a4cbc905922f2a1a3c2ff06562eda17fc31305fe2e9a189c31706262e5a18bc33f062e2e2219fc33f068e3ccc7988b62868f002c5b8433f85fa2dfa195c2ff062a2e9217fc31305fe2e52189c31706262e1a18bc31706563cc47978b608657002c5b7431785fa2df218ac2ff060a2e4a17fc31305fe2e12189c313062a3cbc7968b5e862b002c5b6431385fa2dea182c2ff17060c141898f2b1e522d6a189c00b16d10c1617e8b7685ff0bfc1828f2d1e562d72182c00b16d50bfe5bc82fd950a2dd2005ca8116cd00260048b1f00150bee0048b1d00150ba60048b1b00150b6e0048b1900150b660048b1300150b5e0048af900150b560028ab7000d0b4e0028ab5000d0b460028ab3000d0b360028ab1000d000e0008aaf00050b2e0008aad00050b260008aab00050b1e0008aa900050b165438a8315450afe5428a8115410af65418a87153d0aee5408a8515390ace53e800a854f29dc00542a3934a002a150c8a5000d0a7e4518006853b2284003429b913e001a14cc89b000d0a5e44c8006852b225c003429390f6000a148c87700050a3e43a8002850f21cc001428590e2000a13bc86b00150926434800a84871b9c003423d8dca001a11dc6e1000d08d636f800684671b7400342318db6001a117c6d9000d087e36b800684231aa400141fd8d4e000a0fcc6a1000507ce301800683df180400341dd8bfe001a0e9c5fb000d07462fc8006839717dc00341c78bea001a0e2c5f3000d070e2f88006836b16fc00141b38b7a000a0d3c5bb000506962dc8002834716dc00141a18b66001a0cfc5b1000d05de2d7800682eb16b400341738b56001a0b8c5a9000d05be2d3800682db1694003416b8b46001a0b4c5a1000d059e2b7800282cb15b400141638ad2000a0afc565000505262b18002828f001c2b08004828b001c2af80048287001c2ae80048267001c2ad80048263001c2ac8004825f001c2ab8004825b000c2aa80008257000c2a980008253000c2a88000824f000c2a78000824b000c2a680008247000c2a58000821300242a4800a820f00242a3800a820b150c00441018a82002207ec53d001103e629c800881ef14dc00440f38a260022078c511001103be287800881db143400440e18a16002206fc50900110376260800881b712fc00440d9897a0022069c3df001103061ee800881570f6400440a985b60012053c2d90009029616a800481470b4c00240a185a2001204fc2cd00090236165800481170a7c0004089853a0002043c2970011021614a800881070a4c00440798522002203bc175000901ce0b8800480db05bc002406b82da0012034c1670009019e054800480cb0284002406380ee0002030c06b0009017e034800480ab019c002404b80ca0012022c063000900d603080048053017c002402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ab616586ac86230c44549430f861e2a4a185c30b15251cb64ec8a988e571cac54547298e5a2a2a393c72715151c6617d8a7a8dc324ec54b467d926a2a5a004c00914fd19ee3d58a8e8cef274454c467589a62a6a339c6791511170e16485c28a8b19f4544445b8ce62a2222bc67b1511102e33a8a8887db19dc54443658012151217ec45708b62a9201ec03d152502d620580b5189e03d46228c4718a21a245448c31186a307c1b28c05019a301a05ac6e107da30c461782fd07da30bc37080b506ca308460483e70d260dbc1ef83750d520f745cd8abb17390bf660d8c1f05fa0d9205acc05016a301a38ac27b04b51c4671b85ab1c7106de0db8a8a8deb032406282ba8ddb20a42ea86588abf2a2c2f9855f0f06133a373cccb0ece3332086c10d15111aa63548bae87db0fb461c46a38d463bea372c6a31df11b861f68c3a86df0dbc5ed46938d262faa36fc1ed0eea2a3236eca8f0ba61b6236dc75315191b6654787ed0f5d0ce66f183391bc91b5e68e87f11a3d1b5654787eb0d761eca369ce37129238e2051ca930612028c18546d18ee607fc16286cb85aa0afa364cd5904fe355a363cd2b1a5a347468f8d110d6f2bdc684430d861a2a4a359c15d08911ac6549831115720c322ccc2190426112403280f280b301642cc8a888d5f032c293825a83bf077c54646ab873e2c0c1cc46619476166c50b462d928a25045534575952e24f444a84448a1323f4228c50915350fe654c82b108a210721f7c4ab02fe11da1f1c6f90dfe0af21bcc26104a10dde130825106d7083c10682ba86d317ac339433f86ee252454a432b8e1a1c3c15e4317953211fc20c4313858e15d217fc7090e060af2075ca8f0f662cfc3d740e98d721eaa005c3130d560bfc18b834918ee0cfc1f783e300160cac1b4836b18ae311462c8c0506f203a46038c470c5a2f62074cbdf17e603ac6038c05188e31145f38be901d2198454440eb98022fbc5ff8c15184e03ac61e43e387c6303c1fc80f518450fbe1fc80f507de309c61f800b18b11aae1828ca0862732d465986ab19460c4c65246ab869231cc21a8463082f0c1464f4349882e1aac1f68c3f06920fbc61446ab98aa0fb461c8c2f1862314c6238adb18890fb61a48c2518460de41b2c31518150d2618a83e318210c561f686ab0d5e0d241b286a906291abe1b78bdc8d571a4c5f646a98d522a245d5859917591aa65d5805917590b5e6b282d71acd1a9e6cf82d51b41159e5498dad05de36ba1e7c567151239ac1e78e6c8acf39ac2b38e6c8d4b2a4c35386a515323b345178ece8d4f2a2c76684971d9d1a9676684931d9d1a8e54d8ef709d23bd2350cf1705f63c621fbcf1f00123c821f7c3e3182a0fdc349836917e10f8e1f786a106de0f8a350c69317dd1a5e54b8d91112a364a34ac6c10f551a4e5f3809717d11a466ee8df11be61a3e6f18de51bae2c2c6e74665858a0b4415f464b8afa1cba323c4e909b5190e00182e70c8118c647386308c830aac152463b943e2d4450c46398f622a3a31ac6c10f6118c647682c48c5f28ac50e462b846a17fa314c6090af615d2301c161012e1f6410946018c0e182415e434386862a4a2ffc8b1116e0e6a2feceb108b23aca0d0ca8d0eaa08bc0d082c483df2a240e581ef0ce917ee48c8a948bf31ea4547422f951a16dc11787548bef0d1419e82be89d313a42f88a988beb26bc4d882bc8be71ca4545423587662a4a10fca8d043e08d43a945f194a62a3a2f7ca890cee07142f6c6830589176e06583c907391766065852b0739175e04f82be8b8f11ec2408aa48b83056c109459b915e22d415e40598b36016454640f388a2114c15f40b7816e02ec15d40f185aa03cc07882dc8b7f2a5448f8b4d124107165448677038a19ca2dec91b152916ee4e98a988b7325744b082c48927124c54945b78ea22a3209fca9908a604fc20e45b5850216ce0bd850a8993132c264824e8b63112c57184448b5f172c32a45ad8eb22c8c3ab45ab92ae2544162402d805a2a4a2d4c939152d169e6688ce68b4b2c9433e45a3927e2cc449c410f821e2a222d0c9231529167e49f8b331279076e54681e115c6076a2cecee105b63b8a2c2c1c303a219fa2c1caf104a10446544827b0221160613c85428ae70444544410b95122b240854347873a2c341cc4097812e0d1c54445719c0e38722b7ce7705b239e22b4cf010ad115b64cd8a968ad72c3c26c45518aa23c2a2b4c5511e11159e4d08a968acb183432b456390a6218c2a145618cf22c8c33d455f95161ca411a87268abb181c2e1455b912224f22acca3b1435155e3b08765154d155675884551d65154e4718b2711c1154678282e91e0d153e58883a08a9b1534544454b9512165c2a5454d8ce62cd433a454b9512214c30586728a93224c15e4547952e264449e4543840a093a0f0c1e1151915060ee823b058914fe3a88b430ea514f632a8b350ca514e641a8a8e8a6f07bc162453595161c9c5a187248a5b224c46c451b9a3a088c68f44eb89d62a5228ac2e505be0aea289ca8d02ba12940eb44a7894a129c3a84511926a0a6449d450f82ba1102286c7770efa133a285c25915ea094a0edc1db1519142627f84d0899f250c2674501930225f455344f587660e6c276c35706b20aea275c4bd123e133e4a382c4899b13fc04a8212898f) (ReplayFast.packedGroup 6 0x1eb420b856908c5242e2268aa492131fb4162490182c2110247fc39f160e0e6a479ccfb1a2123c64768b4f11df163c51d88de91db163c51d88dc91ab17342e14511952e2a242f586e10a2214dc33948cf8d7619ea465c44d093e1122462ca8913362312463ca97099e0b144488746918b2a242f5859708b522fe2e485c2917b093c5748254916f2a2434085e10ce522ae2f385c291531a0c2a048a78baa20d432a48a584be09bc12a48a394aa13bc54a48a18cf6074c31c489f91e623bc55342b785720adc54a489d9526120c01d830891370af43808312913328dc0044897840a21ca0dfc8270dde20920dcca8b03722b740df47058bbe1a0433f47018e0a1c0415e488b830a0aea444ca8d146a1d943aa488791b2237414b81a08def1bec37b82bc90fb05e43a0487b86162bf4187429f8e5a0a7c2dd48798d7e1dda43bc8270dfa209243aca950ba61df40f9874290e702fc2f848718dfa28ac511486f8416082415d415782ae1d020f4c1e503d20afa436c4e709b917c613c826102f6096a277c5f109de2a62435c61b0b8521a6449877485730ae454947b39d263a8a23ace871cc611d23d1ce3d1c9d1e767088e268f3737a46ff47979b7e374a34bcdbf1bb111a623486968f2b348c69b47939a4634f2368c6651a191b2667b8d0c8d4f33dc68944398872339a182c30519851a966548cc28acf0c1465e441f995232f21efc2d70d9237aa16bc2d70d4e375216bc56707be107c16b8d888acf159c6e043df8d4a0f7c3d18d4e8d4b1a8c3ce8d388d471a843cd8d248d4319943cb8d0e8ccb19943ca8cf88ccb10e43c98ce88873106c21c8cd288370c1420d8cbe860b10041828caa8057003c00682c7009e145401543d38f1a0f4a19ec34511d623d419e86648a671db40fd86d087af29cc44543d587ae0f5204ec3d7013901761eb805c89e714cc279426d8a6609b2116c53304590c5618a87b286eb0c5461a83750d4a3132200c31508021a8461b459d8b3a1a8a3d4c7a90d451ebe2ce87ae90cf1ea43d748659d5e3afa431cead1d7d217e7578ebc90bb3ab475e48579d1a3a7a424ce8d1d39211672d847c906738cc72548319c6a39223face331c911fce7038e1e8fcf382470e47e59bbe37d23f1cde11be91f866f08df68fbf10fc6e5438f9a860e3a3eecd45071d1f6668d8d2e8fa7346c69847c199de340a005c00b19bd1ede0058cdc8f6730d420043158f660c5460647b3981230821fbcf0f07ed118e78683f6886b3c3c78944179e1a3c4a05ac0b5198d0f7605a8cc4801702d40058cc886930f7465640b58f66105c2318435016a0d2463a47b387ba32c23d8c3dd195d0fde78883f68aa33c0c2a846a39de61a8a3d7cef10d451b9677786e48f5b3bb4372459d9d9616723d4cec90b391aa676386a88d273b14354456f9d861a4a23ece6908f911e67338478879f39942b783cf1ce115be2b78e7c8d933744353c5671b7910fe6c7843e887b363421e44319b1610c234bcd87083d159e16b85670d4e361434b8d948d4f1a9c6d145678ace36c21c7cd55071d10266a9840887cf35441f344699a9a0f7a16bc7a308d20b5c6a586c91ab50b5e16b8d688f4734d43cecd210f37342c3cbccf50f2b33943c9cccf087332ec20dc305194d10066258374860b1a941828439083631b46248400860b0c1464c46a598661a866048c1c86df2e741b7448797360dba1fbc48707ee1a8478e43f787ee3c92243c4870d4a1a8478d46a587ee3c8a2cec59d1dbe1a9476a459d8b3a3ba2354c6a91dba1a9476946a98b3a3b9a349c6931db61a9476846938b3a3b9223ec47d079e39d223ec56f1d0111e623c83cf1ce511e62b78e7e88eb11d41e78e6e88eb15bc73d443f887e11d434b8d9c88eb1a9c6d5443f8ace36e221ec43d087e1a5c6cd443f8d4e36a221ec5671b6d10c6218843d0d2e366221ec6a71b4d10c62b38db4883f107c21886971b2d10c63538da4883f159c6d9438f871e107c3648d62883f0b5c6b8440988fa10243648d6088130b5c6b743e788f20f9c3648d5e87cf0b5c6b643df88ea0f7c3648d5c87bf0b5c6b543dd87ba10fc05a8c7108610f761828c9c86eb0dd421e841f081231ba1bac30519350dbe1f3869306de0f7c1ba83dd0d511b163628a8e8f1b267454b462987c6166c15e85930c5104d6165813b0269192e54587630c951d4616386288c83000c3204051809a2a340288a3b0ea1195e165818f02b204d22d7c6110b5d1576164855c878b0f1454546058cae2cac32e44db84a22bac12a4099951e1ecc59687b080c7018c04b809889b3174c16887fd12be181226aca9b09b22c4426a410f9536136c57a84d48217042c08745118a222a5a3aac75515191d6e3ad8a8c8f0b136454d44d189a22a6a3c0c4db15351df63d78a8e8eef1eb454747578eae2a323acc75915191cbe3978a8a8eeb000c43e476f93aa2a62174c2e914c914ee16a88aa85f70bec29d476785a218123a9c92115291d2e49e8a968e9324dc54b4747927e2a5a3a2c91d15290a9600182a48e87247c54a42d985b226b220cc41915311d06165813487c30b641f046eb85a61baa39ac2c900f50c261848a928e670b1c0154307860e2a4a210c4211531107620e8a98898b0b6c26241d983b22a320dfc1bf151506e60dc8a8a80df0b3403741bb83762a2a0dec1bd1515))) (q (q (ReplayFast.packedGroup 6 0x1cca58ec5950de31bc458dc57b0625117622e8aa496331bc43a846c39a3a2ad468f414182821b0c5454b139c8a3ae472b8ea915aa2c365678e989613056c4d54b078ba20b12582c4a508912c0e2678a96827b2a3c09d813d1516209c33d46c595321b1433b42b7856e2a4a024c04902152c0635d82c495ff20a45474afd9052175432a4af98c420b3415f4af7859a0b12564c2310ead277610c8ac9042914ee4ee853a95e30a240eb4aeb951606ec0a0c1410d8a2a62531cdcf1bde36ec3cb49cd951a212c4e641ff999633340fd81ff057d17b634085ec92d72a241f68b2f08ad045e08b81191549243e54586c114561c9a0dfc853037d134e54d84e709a5211616982c4890f2a54511874488f3121c755886514fe243a1c0c48714c63a0c6ee87e10ae21fd4422884912d63a6474584791cae39147178e190d2238121a4c38119722a345458ca503da0d246608cd495d3121c4b54adf890e243a3d4c4870f511ec6531884488eb3a0c53184748adf121c2b743cf94c60f3a351c3810f6111a649d8468886324ec218436f87020dbc3518d3c887b24ec21e47df92761f7a1eec38107b92b761c08348860b0dbc1c08304816b0e0405a42d7870224ec1b782d68da30e041b786d08d430e041b786a087bf0dbc1c0893b07be37fa2b3c36f0702159a56dc36f07021a8c69b443987020dbc21c441b87020dbc20d440187020dbc20040f587020dbc07a466587020dbc3328d128f83002c3e04867890e219a2cec4870b391ebe24387ae8d53121c3544693890e1a4a56cce8310ad2b5e741884895ab298c23c447d94c6397423e4ad19d063a22567ce831d15147e308861505790a2e28284a1079a0a2c28f83649597056c3a04aaf90522aba563c18f03260aea562c15d0431096612b8ad704b12afe0cd819d05752aee3638cf119f52ae65128a29154d2ade54481330b1617ba554ca8b0c9615f43b18aa8956b1ffc3fd82c495672a3c3c38ab18fda03aa557c8530e0e2092556ca8901660432555ca8b0e5e2aa659e85f29547378c19e8de4946b260c51a4aa1952600c443d4a9f85ce0bb415d4a9d951a28ec49f88ee8ffb2a3c2e987fd0bf12a460c18378950f311c3448c44950b30143078c0695070654540c27904ad29fe75d8ea11d4929f644282c494f72a2c2bd88350e4d29e675886211d6529de13d80b104a929d61b783810836169c21c86e719710cce1998335154926964c8897a8b0f269454b45798b0e15e41894a73807612440e0477f999607b43bf8a8a94cb15443d6856914bd296e44185ba8f6f1e344c8834680170e043db8a65196e244452d800a94cb0f74005491183da328a1c0cc69122231a46358a6507022a3a532c1411515244654c86c518d5121e76c891114050dbe532836f0afe121a532ca8b1526121c01f836e927724ec5494a639cc20ef472f4a5f9e2a0fda52dc349016929560c48a53894611da4f5c4a308810a760c3802e852f0a5c150874a852b0a7414a874a8c4327ac4f482c4896712cc2528a1a83470af417f86210b220c4a0afc1a302be0af2017c02f0e6529160af814908b5290e339816b08b529063428687154d0ae654a82b9146b17542de4a2396561682507c2a105361d1243cca01165221e2506ca89058a16342f74a09951a28ec2cb82ff110d281e54486810bbe19ca021c02d00861cca502c4a508ed15762f2855c940728ec5464879951e1fac43c4a01951e1fac35f863893ff124c54c42ad855a262a4fcca3b0b2e23624fbc83d106a094c0bd8a8a847719ec11d877c919f2a3c41a88ce93170b0c15243bd93160ef4549498b93162a524faca890b1a27824f8c0330e65279e0cf81750ca5278654485eb0a9914fe29f8a8c8db708c436d44dd89be1372345c68d0d162a9a0f7c1c303dd2756546875f0d9a0f2a4e9c4ff09b90246079807d812201f24e8c1c312660c5249bc279126d24ce0e381dd08151d1e3af82c4839719f4499874703960b124e6c7610ea9272613d80970425271e2aa8eb893870bb41738202838707440e1840a93833a9475a41f7999607dc66649bd8dce32e420f4375951e1fb42e98315951e1ddc59d877c81eb0c5407a837492bf09844af8a8e9377370c6eb49b799961dec66649ad9d6227ac75941ed999607b466645a38b462a5a4d5c445160211224d4ca8b0d761dec39449a7951a165c54b899b110e26964a385e10dc1245e74a8ea48e57245c39549a3882e118a4d0cccb0ee633324ceccf319f516e62ca82bc83e738dc2dc8e3883a707cc0e9874292ff12cc54642038402080c15d497391ba2d3c46f496f8d6a0af24b6cccb0eda33324b5cea10aaa21747548eb9121d24c64988a969217113c485496384ca097c552494d8fd225324b0c597151107be0f7874292bf1b04545495d8d5a0af24acc283095e0d924a9c4e309be232c5524951895e2a924a7c2bd058e0daa4a6c7ef154d252e7178e4480fb01f439a49499c8a395a49fc133025e05bc0d0493b9b020adc6c14939850224de0ca824e926b02fc1d9839b05da0b9c1b54933952e22443a382a111c524c648f84cf0dc124be13d85429247036455249219122238a48fca971666178c463491d875e0e6a48dc72702e61ca248cca27145a2a9a48bcb3b0be5245674c89139d523ae219fc33f057d244676b84b31db1243e43386930aa2) (ReplayFast.packedGroup 6 0x30261e480b30739301e15e89050ee930162cd897298070d6c1cc4937819624da542c0cd151230bc543841a88031004066cc05180e2a140668a88980333f46888bd497ff23dc54b4bfd95a2376a5fdc855154d2fe640e8d3297ef1e3c3c882bc8803100407a8a8718612d4e50f8b531439066619e8552832306440cc84ec87570f041d5839c830b06340c284ec97eb0114014830c9643196c32c8b21007e20f40db4b8d87522e325f9cde30bee37925f8cdf10d22378c6f28bd71b8623ac3618bef87ce349c69d4bed9bc611746f2407380e60afa5f5c059064a23625d4c6d91751237e02c804f11bd2b3e0ad813487cf2b3c1f34469959e11a2204cacf08111f7656787dc871f2b3c1c742d7959e0b5a1efcacf07bd2d763068b5c8927124c5494be995260d341d685fe97cf09e41274be5819201343994be38196183c4624a83932e221a48ac52515051f9e6e18ddd0d221f8470287e71c321fd47178b731c8a21745ca891515bd2f8635a8aea97bf182c4148824825304b40948a8d0b2e2e9a356c9b10d59267669586c70dae267222fc45f08c20afa5bfca8d0b1e2dfa566cab5151d2a0e5418acd126d2f76665878319992f6e54b88911286167a5ecca8d0b2e214c1174bd79bc623d46f24bd59a5233c43644bd39d1e3a5257cc46115f129fe48d8a7f0e5123164628859151112162428a9297a3163c47a88da918f10640a0c141151d161e2c388c6979f163c3b18754845308a410c4bcd91860682583cb0715292efe3af8a950ec62efc3a34bcb85aa0b125e4c7470d820dea57cc45f15f101a613d821700d2084a036ca99062e11fc03684209743025c10a46279642194c3138ba0978f179c22d4ba1907a0952583cb0709d520be41e867a82232a544a18ba080cf2a24049827b0222019c10b41b1828220bc3b081b0978b25fc2874573812615ca5e1c6bb0fd61d7c3754bc1927e23c224bc4b10a1d124e2498497153228ac5454acf9a9220f46a340b5959e02d45778cc0816b02d466c4aef9996333465c8aef196d24761a6891c977f17442754bbd9126164c15e450f89fe143a5ddc61b0c3e0af20f5c1eb03ce2a922e5c5cb0b852ee655387ef14921df25dbca970cfa2d543a44bb58f1a26441d1497592ea2cf41cd472389fe056c22247218e421c8c33d4bb386d61d025d8cca50d4a2a2c66a8cd703da32dc20f4baf817e09841294583951a09fc13d89610ea9094e2c18252975b1d0c1da8a9293c30b844f04bab8dba2ea611d82c4974f2a3417f85b6974b213c305867295572a2c2be8aaa97472a2c3af86bd0e51225644a8a968fa71f4c1894ba1910a121a555c16d15551d460938750973f166c58e4b8d87622a924f0c3ad07451f66544899b13c11d461f187508fa700fc54946b78fb21f4c68e8d1f1a2a1ada5c4c20514ed2b665288a8e92771ec449d4ad788fa24ea218c47d15ad0f9e1f3843087bb0f7466c4acf816a336a49dcacf15b110fe5678e9a879f0f3c71e8e54887b10f449d843f1b992d8e21e8dc895a310f46e343cf879e2b4256ace5915a928f60678b88836315fc0d8460f819a183c544497f947a25fa313c0cd0c4e2a2241ec83d151d1896066862515112d0e2fa8b8c963304ac5b14af582522d0a557c60b155d21d643a8a8e956f0984133895f0e51288e0988ab690f321e454749f7905227da49acaf51269225e23f849109262a2c37e863a90d7149c44b48458f22173443546b389fe1aca278c8a309e117f62c88b1888bb23ac2fb88f510890a767588eb30bfa117205dc0bb0539283e14d8a950542288c507487b90f62a4a1edc2b707b51dfe3bf8ccc8d4b1a8c352410d9512024c0864b9d917622e415e4b9b8f1a266c4c88a8901960e7a5ccc0db15492e5e35a867a8b3f167c54b4b959cae2b525c9c5970b6d2e460c98b8f80a61cca5c6c2bd05fe1b3c3c486ac971716544434b8981a20aea5c3c57f06112e16545857b121d1ab635c86ac97070ccc1884b81951a27e44498a0896ff1d8c3ab4b7d84f6086a5bdca4f0e312de613f88bc93a708144e94b77951e2cfc33d4b45968a2a625bac57706252dce3d88ad696e336ec6e1434396160d0c5524b6f883610e42d381ed196d0df61be8a970da62a525b3ce8f1c2e38c47228e5716cd2b064c18a948ae72a240868ac10ae52db67208b6b95a22da672983ce96cf2b545678e9914be2d9656883cf16ca394a590c6591642196a3a3c7630e8d29fe12182c486fb38dc1be8e38823f311c622811f150e2a2252fce8f1d2a3aac43288670aa2297c2b487ad14fe1a4a525ca4b0e312526717894915a92d967208e211c550d0e6f183431bc92d8e2fa88830ee92c2e6f28de306822a4a3d1cde31616379223ac7a308e9241e4838a9696c3265c46ec59711b924864c8892096bf2a244cb845a96bb265c5adc98312f5228e4518a8e96af114c0aa89aa96a31e2c2f488be86a7184c2e4878b06a52d2e0c1818705752d163608a2b0b752d0e25f88d4967f2d2c2fc4b3d85de2a4a59dcd111a4d2cce3498915959e2452597c991152d28d651a8a94889311040508448965b2a3c41a86d496572a343af86cd0eb12ca65198a390c592416481890505790d4e48285e90b850aa61a982a905be262a593c19d001a0bc401880b69647095c566824e8ac315845444b1f818e1cca05bc2bb016e)) (q (ReplayFast.packedGroup 6 0x1e12638cb8d154a03041ce4c6f81b62a6c236846f08d62c846148c6d89422a92614c0c107462b3c27644a989520cca590ca9b09be13e43c24ae988d601b4103846f04ae09fc0658a890c1e266c45b8ae8963b137c2718aa495d309fc0658a8912fe09e45468ae9151a09fc544846508da11bc2358a1514a6266c2cb8b81034e1532574cae908ca11b4237846b14a52ba64cd85970b6e221c2a681fd034e166a36fc8a314a2106201fc46b08ca01b4547820708da11bc4bf8c291426299c53589830baa2a4c54d889d184e25e4615894515d2260c54985d51642032c1c48a890612290401f88a70caa20f412b81bd03921b7c2c14ae9917a09440828079107a2c7457486549853260c235846500da2a3c2ea8207153611b42378c2911ee260c30780cb151230e64ca88b112f530a645e8251020a01e441e8b6f17a72a244974b6f913a2a4c54d860d0a7a2c74574cc1901b60c241c38b8d09be19d23f3ca93113a19542a08c19075a0c221a8c35118721f9a23ccc39087e11e45748bd2819b30a40668b6e96cf30e45b34a5f9872297a635cc3908f10e061a88c39070129d661480cd14e931a661c8ae895bf30e456f479b86a21e6a1b7c0cd18520dba3f9c3510fe515c61a88570860b033418246d1819a30a436846a1819a30a43504567819a159a56dc0cd18522b6a21cc0cd185210e220dc0cd083503d606680f48b4f30a42d346659852033433247c198521f02005cc29001633bc6824551987215422b4cc390ad1319e1a88e0298cb30a46764c63985233aa630c3511c0931760b0875898ab2d745444c15952612840798b8d00a901b624c806c97d70c441de8b1d9526227460a830c934b22c44d24af38baa20a452481710ca9292654988290dda292430249c98b4a19ca036c46b153601b454b88c7840a1422265c99b0b2623621c1c0eb118d06ee4f384cf058a0a6c3a94163884210a43c0414d80821cca08eca9b0f022bcc33a406d93922a5c08e8a9b08ca11b4237846b152622746298a8f029a01b444884a1040a2a6c27f8a8f0baa20a41a68a93159e1304276823b0cf600cc62081ba80db2a6c08e8a93151e20a40b1814d0baa0d5c1a6846d113a1194237897f163a132c10484ed00660c2418683bd070a27c402c8beb12e6266c4f38a890b5e2f945288a8d00da1c1c1c14b1d953604745498a8f1052058c0a68a93151e175454d834d08ca11b4237846b094a128427f8acf151a13042768c4d0cf600cc0dd45af847613aa1f7ca8f0baa29440888c3283772a241848c55077a273c2de416388da2274549846508d60fbc1918a8d061a0c443838033007e0ef427685af059631720a6c46508da11bc235897f040e1e443c78bf70656147c62e82c709da30b409d8741151a05840a68c2102c6165458e833d0fa61d5c3b681ba98bf12f46194ad387362b4c1d14c5d87de0c8c0b18a8c8a8312f42a04c5b8792032c1cc4c5388d631624e4c9c9152d2e0e5c68b829393284408e846508da11bc23584a509422a3454788b510522fdc5578c5b14221294546846b151e047445a8bf7155e2a2454985d510522a6c27f84a108ca11b42378ad90cf6050435c89c902b610b4102827b0d5e108c228825d09be13b45c68c52939322d45fb8aaf1512147c2cd85cb16a208144e44c5b98b22a2454785d51536081462a4c599536315e102845098ab2a6c1ab8a93151e13fc56784c10f0a13b437a867b09be27c4019814100820c2420e80f3171a10b4049822104ea0872629c033061124263f58908805700cc0154c418baa20a4549860b0bda19743768a499832237e1de8308823b1194236846f08d6281408e48c78efa026445188c6913f00cc5f2411d952e047209fc1410cf504764578a8d1126128c6268465024e2c6409f84a1153611b4237846b12fe081408e4383951e2a34549803313e20c3402c88df17d631044cc823b045e29245278843113d047654480031536114427f878509be2b3c27686f515122a4c01989f106120c3446f8383171a17dc13a811d0219314655a8c4f828217e2626c99b13f1312e0a68740934b260c53786191349312653786191049310e544860b133622dc5064c41867a237c37a873282c70af428f859502c6226a491c41d1246299620c80ed0839227654983b311390f7e54c8a9b09be1e04070842085af30a41a880cd05ae1e6c61d83de8c4330e43d78a6488bf117c16886208d8b05043b78b590d8930fe2cb81c5110d30f6546859714761d523c9c79307cd2a0e03b82be90ef213c3c38876829f07145414137829e04dc3a04c3b8f46373a61ccefd0a0e3bfa1a8cdf906a237e454b88fd1bf50d4654a83511bf530de68b86c6986b058428389aa8a831e94376865502e215020c0c70b03022a324b7c57b12dd30ce33d85410ef9058e0b1814915261f4c248830c985b04ec0ab4c2b952a23dc4c18742985333841038ce29577342468a8aba984f2a6c2738c25869a19d2611c0bf07660e6a610c1250b2a301260fc31b0621222e37a8a888a032c3475443178a02168215aca99056a0c5a0c6c18d111530763798b528f2b1e542344c1795320ad460b4c198afe00fc5454c1789ce108260ac03f0ca9304e30b88b3163924de2958936982334741128d1e981f089c6788d1f19f62cea606c27b019622f2605c27b03120984058852504b5) (ReplayFast.packedGroup 6 0x22c41b08a8f0baa294441a86c1121e17e448d8729170e08f40e9436194261bcc546893718a9074e0e9835d86ba0d8408e4b19934a2a5a503c7f516e5182630c860d17a517a60b0821282e305c432c412987860ea41ce40d5899e1d2a01fca9b18a62a5c1ad85e90252035401f8a9908de11ac304803f153217a454b81290c2a184459b85f516de281c58c4609925e094c5478a89107a175452886070c1219ec2fa86b90b36072415e4b6f8bd22cdc3088129007e2a642cd8b19951e2ba62ea80e994a203a250aca890ac6165c3ec4a078c2a147c25f81c88bd304a454d80d5007e2a64237846b0bd22a3c2ea8a5118a60d341ad8a9702221604497854304a62a34544827f107a15b42cb823b0bdd273e1de898307351b3e38186cf0d5922761b584d08fcf260c32a45e982522a6c01f8a9908ca11b4237846b18a60d6c54785d514a220a41c1867b152605043f383bd061200cc276820d16a9129e2cd8256836717a42e54129825206cc5b782071536035401f8a9908de11ac4e7835b152e2a3c0d388bd04fe24bc2518a8d151215b42cb854d0bc22e0450a859b03fa129a0d3c1b30c2a1e3c2fa8bf70b360722094cb6f040e0354235897f09462a5c094846d007e2a645478a9b16de2a342ea89cf069a0d6c44e8a9714a211944bf870710522c6418483bd175a2bcc2de84cf11061afc5fb81a70bf104a645e827f025209ea0d3c595034d273e1038ae8915723dc49848a9877a260c1ce486984de096a12bc883135e21a20e4c88310d1035606a80cb151103f63fa81c916e6217206acc5301fa183c01f8a9908ca11b4237846b15360d5c1a6835b152e2a3c2ea8a511156044406a883d1052032c0688a3d06d60b2c12b827f140a294c47740d5951e29442ea860f070619ec45481410d8203544e740d7844e0afa06ac0d701a9269647b89a4836f281c50640d581aa06da0e4cdcf1b8a1a446eb8c6114c638640e44ac982222c1a0d3c23d159104a654481a703fa04a207ec03f153203f456c4c6f9512214c62149cf939e2a4a07eca9b08d603f41ad8bea985305140a185ed0a8a2c945034beb840e114207ec0fd173317545474b758bda288c2c588df96621512462c99512f5116e2c4832b16ea0af207ec03f15322dbc07e8b6f17322a3a07eca8d151e032c54480d1017e2a6c103860f08ca11b4237846b094603f41658451069a2a5c08888c509fe2d540ad8141034e09fc12b8219107a06ac2fc88df0d062ad20e4ce2f18ce391470a81c8834f2a244cd8a8d0b2e116c0d388ef8b3623ba5ccca8d040e183c01f8a9908ca11b42358b1908a20e141844b6f88ca11b4237846b14092d7668e8d2681fb034454d80fc96331c1c3c787910b362a5c0368bf711262c6232dcb5d0cb605a40b9875496bb05ac0bb875496ab2a6c2288acb09d9299616882c4924729944918b8d07860e7236dc8b116b9087e10f85f9047a1b6a539c23d0bf1273e3028c1911bd23be5468597133607145c048df91be196226ec31b0739074e25e81d30589053627c84dc805b00b40a647d382d6194a0dec14103791576528887889bf16542db427184ba09c412b44a98f16157221dc8a3098210a4210442391d60b120e6ca9b09be13dc3c040e1952600cc3998321061903763f687eb129a23a4162403f807e030654d82048107067c477406d8b2a1f4a01fc46b00da020c2378251107a00fc54785d508ca11b453986df0cf6038413188bd00f204145498c27018211ac613803f00da020c54785d508de094441e846508da29cc36f823b0cf6038413188bd00f204141bc8a9313062dbc54b8a8911ee13ac49c8a3513ce2a344e7892307520c4445884a911e103061d18311077a0ea449189cf0b7a17ec5aa8a96810700fc54d806d08da11bc23580cb01a22a24060825d04ae09c404180dd027603f651e84ed08750376546806d08de11ac12b827f08ca2a3c36f81bd0baa1bcc41a867b0e2630f2060c0fd01a2183c232846d08de11ac0608263094220f454785d517d6036c54980dd03562c845c6830881bb2a3c2ea8beb01b62a4c54d80e1171a2a9461440c181a22a6c060813b09da2ba2060c06d08de11ac12b810504fe03f40658a8901a211b4307803f15262a6c23280e1151e175406e8b8d0622108c27180c109520d6c2768a9705961d044cd88ab039a22dc4d1442388d6119421184290f09268e2cd8b8081fb01b4235846f01fa1eb612e825704dd07267158b951c822c345b58ea91d2a3ae475287af1d6a154435489a303831eb42b440fd9306183c5498a9b00da1194236846f08d625fc1ca80cb071219d42688a890622137c27180fd01b612a454788b1154a17541a0899716de2d84471883d151a225412b81c9054a070409d8a3c807f2a6c036846508da11bc2358207007e04ec5398a3d06ae10ee152843b09a12ba623584508183036c0604a73917a094408280790356098c59080d386120c340698b98807f00fc54b40dd8baa2a4c06e80db06222fac1de883d038329cc0de81c10afe229a01fc46b08ca081c070806d151e1b7c549846d08de00fc639846508d62a3c36f803f0baa081c549846d0c1e0344574883d04c609745f580db164231bc1c28b8d01fa1342639c8bd04a2041403c826307460c4424c8b8c8747036c63840c1971a2a9406083a281c32a6c26f842301c2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4e5a5871493f71c1c4fd4bcf9742349a509c17b14262f9a5e3c2bb04062b2a5dfca9f13e12ee60aa82be92db265c4fc448f8b4e0b5460781fe8243311c0908c4483f7332c666896d03f62a8a015c0c7005509a624784e304d10ede140825a84d30edc13482fa976b11a436189a115b52eae5dc8a8e97431b5c6844b9f969609425c1cd1d1a3e035e11280d696df306c6528a8b151230bc54380cc870705e41c14b59953608145aac52709a1298e019830c943f34246938bd514c61b0a113cd1d1a3e1b0c11382250d95244e50f891301b52d465378b359162036a587c43f1d512b7e12e825a957b166c06d44239bc637945eb842294c726842d3496b8b1a25aa0b8c1710ca91e8e63387a314c52a7605f83789437391470a8b951c562b5c5b68478942b34fc2044a13959e28f22d2c1b70bda1692503ca93007601e2070ccd518c5036e50d8b59142d01762fa82ff143d016e549897f01a20bb407080330e660c345fa805b01b6017425d84b6929f060c5674923967a01e2490cded18cd244e59e849300f123be56883e706a1233e50e8b4914411e666f887f518c22dcc70c885d1c5e1e6243ac5a719f921164298b928dcb169c36445df8926286a2b7c5df185115a62b786e50ad11ede6f68c671c291e665898ade8f1734ec1f347778b4e33f46884609952600e419b830c8aff1a4c310430f861e2a4a236ca9305c22e0a187c311157a0c3a235c85d161a117e4898ade88773ac422f8eb2885b2f3c546441991d624821efcbbb057a164c18941bd8efa1ddc41e81bc87070824616435d8d76026209dc8a30dbe19d409d84ec854b0af40dac5e7108906665448a8d11de165c4cd8bc682c71e5c3cd415f8e4e057c5bb40df8f121e2c15e407995260ecc184403f873a0d1c5d6402588ca11ac01f8a8b03322a6c29c8a8f0baa009430a8a9700f20d6c47c84bf17ee1ad4069867b1146058a03cca9b040a00fc54581990c1e11ac2378a9b0a7200942368a97094601e42528a8d0c221bf454785d508ca10ec0da8787109a2ddc1c1813f02821ad421687410a3e166c06f8893153a2eaa0dac03f151606642358a9b0a720094236860b15122a5c03c8a9908ca2a3c24c85d509fe2c8440d8383027e10b44ee8223044e30520d3c4cf10fe121a069ca8f14a21a52055cd1d044e347a03cca8f0baa294436081a70cf5009654b81990c1e11ac2378a9b0c12129454684a109322a3c2ea81990c1e11ac01f8a8b08de2a6c29c846508da00941ad81b511f2300c1cd80d301562a641ef81631146138c55280f9040e04fc33d842b0d6a0a944a7402595360814235846d08ca00fc0cc860f151611bc54d8539094a2a341ae8a990942126454785d5049e094421d8079004a28545bb81410832138c4918a92804b0664307846b08de093c13f846515362a3c236803f151614e42528a8d06ba10ec54c8c270de6128c2ea897f125e160c2c387630ebe27f401284ea81f3093c03c825081bf1fa43f78a8b0de617545ed87b7142626644c684bd1232293c3d3855706f5034e54586f3151e2a6c29c890f040a15fc12782510cea134413780f901be034a1aeca8b0de62a3c528890f0f320d745c34653877a307c454417782ee194a32fca8f106a233c43a82c481fb2a5c71086d301f9161e5468a890b2e2cd44cd85870c0e2e022c3c5e1081510a604982be883b09ec065824e853715f4341860483bb21742b88a0683a72a2c3798a2b1745071e54b899b0b0d066601f8a8b033214e209fc421083a228c09f4199833203020d8c123173d066654785d5153600fc545846508da11bc23584a3094a2a340d88389153210ec6138b7702821aec35a841d08a610b4214874109a213b41ad82c7152e197c5a883bd14260af42cd831103322a4a0d8c03f1516129454686f309462a3c54d846508da11ac27f84510f0a13041ad8b0f152e197c1de8311036224dc47a89fd11e106c601f8a8f094a2a3454586f308da11940e9846b08a22a6c27f84c106b61e145878a970cbe0ef45c387f7152601541848989130e1e6454c84a30baa11bc01289fd144e133c243829b058a0b44079841d028206c42fc87fd038e0774553865d133200c45aa85748333224c0cc4b5582b613b214dc891053631342a98a890f1a17623fbca8b0ebe1aec397402595260ef402a831106122a2c5c38a9b09fe1e1454c84e31642114454b8b0f06b613042528a8d094212641e285f30a6a133c0a08487083a2b2c5aa842d01e6284c01282d118e21d1c1108ba10529197e01f8a8b094a2a3437984a3151e1754232846d08de11ac25e8743177e25044a2865f15162a343798a8f078a1aec2fc872f04621fdc5c383cb12320e1413f8855049d197e275857d126e197c4fe819f11e11e6654586f30baa28ac5d18aa9121e133c5d68b8683671e640d94a13877a1e344cd8bb511522a2406484ec93f729bc426882487132a3c52883618d822dda0e9c03f151614e454b8a9b163211ac1028bff03a62a644588a8f07122a3401f8a8b06c2260c232846d08de309c50989fb12f626545448b37819624ba509c5d513062a2c49b83c509d6228c36f867502820e1c5094389840a260c01f8a8b08ca11b4237846b0b0224544538389170d284e5c38534926f2a2c3b1857d0be5074e2358a9b163208145ff8983007e2a2c232846d1456) (ReplayFast.packedGroup 6 0x329456e80b50016306c20086a5096232dc20f8c291a021adc09d8b6f19fa345c36387df152634cc50a8ad105c21e8475081fb1c9a12742568a970da63b042938a8b1dd60c841bbc4b102762a34191c8d5152d0c8668484ff08a2300426a834d06b21e2c7058e2116961eb4191830f07620ea414e8b1d179d0c6e54982e113c20eb463041fb95260b842938a8b08a20e1c191830e8277016c54b8a8b03f60b645a4897f02750b662938a8b181904ee40a84b11526207441180cb18f2060c09d8a8e83f7016c2938a8b14de30320eacdbb15263294545879b03f623aa0e7cddb1be21fcc3fa8a1a817702fc54983b30175016e545805b152e149c0e78a8f152600ec4bf81d5059206d45448271816609841028aad06ae11420eac4a71225073e545805b12fe149c0e780db03022eba0e7c0bf0c560d5c1ac8b4b175d02ee170830f06360c841d280bb06ed069627683a4822b18c416c405b92fe2a5c4128a8900b62a3c41485d5036a2194074ca8f0f1e03a2082ca89133625fc383854b18de025c5ec81d5039e084a02ec78717bd016e6dd8ca515ba02d460d84010d4a20945428c291a022dbc67e8d170d8e34cc50a8ad1151e33c43538a490f16370c348800b0d6e1f7c6ee87e10fe62a245438c2f152e1b4c76085271516016c6dd8ca515ba02d460d84010d4a20945428c291a022dbc67e8d170d8e34cc00586b70fbe2a247758a93152e3b042938a8b05c212b4258849d0f422a347508323065a1b6c18789e11c9a0ec41d484ff040a114426a8359070a38845a580f90ac60a7458e8e8f0229016e6e786db1bae09c454486db1c9a373c54785d514a233c46998eeb1b761b4c76088d51a1213fc10284510d9213541a6835706b2382c6388e211696318c3fa8e2f1c8a2e5449d8abd1c2a38ac7208b6b087e297c5678a1306ae0d645a582051512165c4cd897f147a13b426482510ac60b1c082883d043e153446f805b034a161c24988af00b909c65468cb9093e12bc1028ca519e22a2c0f686a11c9a36ec6e18dcf1bae1a445478d331dd603f4684845115b60d341ab87971c1638845098c0f11d6318c3fa8e8f16e62d9a07eca8b02f609c47268dbb1b86373c6eb86911a663bac54986d70f2a1e5c6078c6510622b8c3cd8de31bca2c2c5eb834509fe114421d84d5069a2c747058e8f1d4203f2571ce4d1c2e38c47228b9512762d947758478957b24846078bd70f2e1b0c3ca48d59512165c42c87d8904b2f4c54b8527104a2a2a432c4a7157920964d28a9312fe032c54788290baa2094546849f02f612bc57188d509fe081463484d513ba097413180ef154a04a459e886501b5235654785d5105206cc3c384a701d22af2412ca8f0baa20a4528870701b62fa445788b518e22fdc074823b0cf61df42cd851f036623545ba88250a82025c162827f108621544c4898709fe08141098b7d0b1e180c0ae88010eae1dc45534bd39516307a50dcdd718c624847178a1a8f673a3c3d9442b885604fa583c89f05761ee610587b88d3b0f0c55242d98d3a0b6257cca591131244e06d8913116a17d250fc9470e95219663e8a51094e0b243c88a9f17a619ea253c70d094e0caa3dcc2890999123e6848a1f091e2f5232dc0970a9518060a1812f160d15fe3dc87b4836718440d944a99d622be475943b5887e297c75485551d7221942bf41159b76382c3698115151e29444bf85d5076a16f44418a8d0d9e12a417f8b430c02164432d822f159131e6293802b079231ae27686aa876b2a4c1da8c611151137626e830e98c30c6c187498b9dd631ac5b28e948f430d5c4c54541952a1e842a0445b8c2a048c22d454f9306153a5d9c017176515be2b78a88964f083432b47dd8022003c593443d8fba10f21c7c38f08791f7e3ee87de8aa30e3c3ef44358aa210d220bc551082d1fce63087f298cb318470d4c6398c238621eec3dd18c902d605a8c64881335042044c2999ae318a32fc4bd0cbd06ee0dd8a94984302c464145a58b4a2a220dec3150379068e5ce81a2839323e40e441b1824a06c2605c20518152e960918c2095eb2e94544475182461d4241dc12315e9160e13c858284d720f41354517907631e2134c51704d11b3e3c486ce8953172425446c58d8a2a625e9c141159500ae0c3802a88d330a423444cb89960a92556c20517a523be5448117155904566848abb180234fc69d840911dd012654481150091320e1308bd299030d341d788fe98ff31cc44fc2ed113d03a60748a8e98fb08241058a9e98f72a244278c4282fb05f40bc82ba95b72b6c234489f82fa227a63cc98916f531de4268787104931d610980650431153e1da854f115131ce2768382979f3a3c1a84b758bba2352579cd270f2529265e78c008ca72a34544885303310fbe544813316e90d1e1a683d8827720a42ea852715260f2417088a9068e04ec376865b09220fbc54c413b949220a42ea852715260f240158653068e2bcc62f83ef153204ea638ca5102210dbe1b783e698d3081413d86ae8c27184c30b82bc98cf17843b348df951217b446f85ee8b4f169c3534c5585c2176a1bbc35906ae2d2c1bb4c5384f630b610288bc985333c456d49e1869a278260fc527182b081460643498692318a5d8cbb118c5303e6f78c6697eb2c3463448eb99e22a3c3cd82d71bc637945eb88eb0d85)) (q (ReplayFast.packedGroup 6 0x7e011801f03e12e5e379862e8b8b2a647488bf48b8717142e14b8f82e2317a323c20708c5140e281864695cb081c5b346bd8d7a0dea039c1df0c8201ca41fc83f0e31112e41e882d04a90686544854d0bc20682223c44b15ca111a19fce3906fa0cfa5baca890bda0b142f0845695eb06542958a0495cf2b9c54741f5951620d448741e783ce07d41bd4ae78b9e1b62320c1df006a075a0eccae703b10a86161864085330a6415088da945f0b0424b49ff95ea2a3a250ca2f13fd045e24c84a1022d2c2627f8b0896df20d43fb4b678a0613425a7cb4f057d2d96332878a90ab2a5c4c8859e831b063456748439086215431643178c5a0c5a28ac2bb0a2a2b1c5c74b1f951a05ec58f499d99f62aec68b899c86c32a3c41a83608cb317544c186588733183c1cc4a498b360f7a332c4010d4633040708cfd0cca292454745dd8d26177256dc5d30ef91a4635086908f37342456d4621879a0f0c0f545dd8f5e18840e08913076d170e2ee85c28b9b2a3c2e6838883ef2a5c4ca879a83e3332c66681ff15161b9c54681f703e12d7e3c688d8876b3a841da4a4b9302292a52ac48314a926fe44a84408f6726fc3d98eb696bb06342418476969f03cc160844a96771acc27f84030f09231647b88c4967315c43fa45119486144258fc1eb03bd2c160f481e295eb17340694aeb904e1b043944ae98e8e1d72571c2c1057d2b564b1825a958b2a3c35d8729047a026254ec6bb0a6d29ee44a844a94c717540694a5f94f60af250dca7f0e59102e22b8b390815284e0ae8b0494030654295847683e307c415f49c1814a27024fac8950e9527060468442829704e40a58bb2937f3a842aa89c0937b1e3c5cb42a5897e0a924c9c5d30e891de63bc862c87c30a244b0411982320f824c5c3c70739258627f815d0425257627f8ac492772cec3c549258d4a03844de8c288ae7213c1b441139512044c2b944cb99e233ec2658a8e922714a454d410d9512044c08644dd89ba2a3a356cd27081115fe52886b90afe1ab20eacad103a9123e09886bf091d207e40f8823142d03f619589b101fa17d2417c401105d03f6544884f01f923d66f887f291d7098c17d48658f2a1b5c547482f8d4a03820dcc1b915d620ba06ec8e701b920961e480cb0d550b9654982e514c51eb64df89cb14391e864498c4c8f3717ac3704105869604123b5c4cf0ee218b2004c99314b2216c00442f385e61e8221ac96116bd0fde21a83f68833106416247698c5a16a63708b4f0b511c0610384d08a97152c54746db84122b3a363c8a30239016e012805a8d231e4c5d0836e8ca7165c0e243ef82620fba318ce4115a90dde05883768bd328f42c0414f951a2a244298997029d161e5b18dda8a971754414823a8a771c044ae45378f0e242404c44dd8baa20a45bb44cb8d4e2922264c58f11ea25ca247c78712121ed2231c8a30ce9105e35f8536876f105c2314271891e2d7212bc7690ed62a9a07eca890bd6266c52283de8177174c2f1876680b703f405f8a8b01fa21ac54b827115122a2c2938a9301fa0ecc02d80bb14de0edc54781b504ae127654784798f1e20a457442579512194c2cd8257177510fe4d781c8876f2a4c17084dc84e309c4102437784c205ec1db435197822a32138ca8b0a4e03f4228835904e10c8607a841e817703f4545897f152e149c05d8bd3040a2a244cd8261017e2a7454888bd09b60b640c0827f151a18ac18dc597110e161c0e241d59bb6073e6f88c6281fb03f4102413b869a04161d68ad281fb329460d84010d4a36ec549805b152e1b4c4bf8ec10a4e2b7405a800b151604146e7813b15122dbc5428c291a0233f435b8d170d8e1f7c07e8d09180210245688a8f19e2175436481d514de182c41481b51c9a03a4329859b04ae132c15e8891058e116c3618793039d07560828dcf1b76329460d84010d4a04ec5428c2916de03f46848c011a661e2c6e18dd715ba02d46808cfd1a2e1b1c2048ad100161adc3ef8ddb0fc234445478bf10fe633c43648a97151230bc760852703a9073e6e18ea11dd6376c3f084ff09a238841a684ed18e6382c0bc81371d1e0d440e789ad154507566998a8f09fe2a1c6e78c1b1b761b4c5458eeb09a238841a6835706b21fd47058c711696318c55e8e2f1c2a39147158e4115aa2b5c0ea8a130b023a3c1ca8b0d1c9a262a0eaca8d196e07543ce83cf08f10b661ab8359147a2e7a07eca97020a04ec760852711aa2a3424f84af151e17545288a890bd6266c07e884f15ea20a43c389f517b630ca07ecca515ba02d460d84010d4a2a146148d0116de33f468b86c71516235454681ed15122a1c6178cb90cca2a3c524840919e21a8436b879316c636ec6e1869100161adc3ef8dcf1bb61f843f986d3194a2a2c0f686a102f603f422883950b0107ee276845082772a4c02d8527151607ec02d8a9705b229b453481b3151e29442ea88290f0e04ea0fdcad9151e175460f8a8f105211441ac8357069a2d2453784ff103a208c40a80cb04f62d2c3be867b0282150456583bd09da2a7c1ce8033163e03ec2f4805083ab33c45478dcf1b7632940ea8797176a1e5209dca0101d21df42cd87e904ae0af422d8ba9099e22444428925130e2eac06e853a820b0c84545852703f60c6c258813b151a2a5c1bb84ff15b2044408243219b76) (ReplayFast.packedGroup 6 0x2ba62cd852c9587227c6354299952e224414c88d90b3e0d6c3154abd951a0574578479995a21f946ed85710f3109c6138878a94e723dc5ad4a6599820382509c36f1b8515962f68564940b09bc13e8aa4931f284c223844502c225fc2d1452d933614b415245a1952a23dc2d048998bea2f3a286c2e30a19190634b8640912f049c5448859034626545c7488f911e2204603479394762cd232dcd151a5519163668bc28c8331e455e45cb95361696102873086d32a2442c83688a6f13cc278445780e62a5a126c123151e20a45fb85c90d7e19ea125c6ef15d1091e51d85a284832f7453241e597da24820a8c15103ca2b0a039c5a5049a091c12086250c8a2a6c398845112c22a541ad809700e6172c3c88a8e80e7091c12685a50e62015454c8a9b152a11441ad84ff0f0a228c08886450482258404b85370496189425380d10196174432d8a8918860b2c2f6899b102a166c289845680cb0574320895d12c20194039451382ba016438b851301b5191654680cb0a6e015454c824d048e1cc45448853152a142456c8111188516963128247049a015454c85370c8a034406588971512213c54a81b30b4a1e4c1658111153613b4231474f8e9e2a3244bc24d0c8a2a5447e824715362d9c0658a890bd61e4c4cd8c1c8eff20b43bf416f82de238a3c9c537019631ea3bfc6fd18911916123824d0e6118f6322863d0b7d169654485eb152a15cc2d2899b0b262ef44a18779897e1d2a3a7c4b103ad14de29b865b953613fc12682470482034406585d117c62a240ad899b0cb6084a29bca8d028e04c402a8a99049a091c120874f15361cc454a8aff15b22a3c29b85d512ba2b342fc474f80aa2a6435f8a8e8e632a6c27f82de8ba307ec54d43818ba20e0225ac4b506c91a1e5448687131e19ca38bc05912fe1d3c0eb46298d821cc2302ccf10d210e4660886cb0d85053e5468597029d015602a824d048e0e4422845a397262a32286c47f14a512ae23f8a0480ab015454a824d048e309a11bc47f095611da02ac24b048e090411b8a9b00aa1abc54444cb88fe009423b43818d02251c6334055849a091c0688a9b0496015436d81fa80ab02fc60d84010d4602d40058ca3124a340435b8a8b049a1894123850d1b7633c44ce87df00aa32e45468a2b1d22124c54380cb185e0334265840915a22a5c36985a31c9a18146e18af51d820e02302cc1b0802249454380cd09962a3c2ea8cf1145a289c416829b0d220dbc666877f1a121c5c43b87870c0a29b43438baa8703309c7058eeb1c420e0202ac24b049a091c54d80d1151e175402a813989fe114426084ed027a15aa02ac0bf151e1754312824b049a091c54d8a8b0a1a124c416829b04821e3c3c88055151e1e443c7859a80ab17f415e8003147a2a3c3c3813909fe2fac2b5815b09821e141c281410822086410985f900aa2b3403286ca8b47189453788f718710dbe0668cf10d92100449284cb151e1e4c1b780ab0d86145e16a81f08a1b02fc545882d0c4a2e641268a9b048e2a4c37e829b01a2032c5478a7305962a2c4168a8f0dfa0a6c613850d11461de444b450d951e2a2c37e882d0cea1e1454b835b0a0e266c0da81c70c522b1435d8893103a20341bd85a30a2e22642864a73990e228c2738779137a225e44b8a96937b26f45474897836a18a447c84cf090e0adc147887f1882310c40a88968ef32a3c54586bb14e60dea286c50d0ef1321e0688247049a2a6c27686749873260c61c4c4b82ba16623acc5570eb104e609c8c4a990b2a3c41389fe876b2a5c71086d31c5639147208b9516d62b5c1da4c83999a332c68e8d1f01561ffc2994c7998762482638c79518c302ac63045739512266c2b9446f88de111a436c34d10d9318636182cd18220afa05dc909099e02ec1624c5f8ba61d9a561ca8d03be2b0c0f04a65936e29940f8498b85c2262a4f1c26505f521c62fa887092b7061c5d742e994a21fbc4ad89e305d1307654b8891176d16a62d48a9698332a3451d842c8e572a2c37987470e550cfe38882cd067d054e04280ef01ee2a92039c07302a60afa600ca8b15321b045158bcf07c6286a42aca97099e224447b885497e32fc454d4bf58a0e0b7a5f8c60b0c322a245cf8a9289a72a6c1b584d2946328c451b894c96bb0bac5ae4a0185d628025efc2eb18452f5654d836b0ce92f4e54785cf15652f3e54c86c114560a7a5e6c27f10b208625e0c4ff16ad2ade5158ab6976b2b1c2c04bb38b120c4a5d6c03d10f52e3e2f58a44887f22bc21f488b8022003c02c8597111627c2376ca950c32260c41485d5171e1bb259dcc19152529d60bf8a04819b29d40668a8a86132eb415b830895db2a2430689950ac1292641e882904a10f761ee8ccb016a2b746528ca315da333218bc31715291e9e59d8a9a81fb26bc07e457f8f1215fa2a0c7a70a811a463488a8e86df10e41b746658656292221cc4390cc92d960aa89dd00ee26aa588c43916c92b165628a8a891f051c24748c191822f3229bc537151d0b6658882d888b7049c22d4b6f96de2a2a5d0ca3b1839052e007814a8ae715cc544405d909e0172300c1450c0112de4bf84b68ad7082456542df953615ac26842a185be0a82205c40b151106ce47d81b2836b23ec0da433f867e38da492c92517612e7e29182eb0275007600e801903e1))) (q (q (ReplayFast.packedGroup 6 0x6e6545849103712d5627f82ed09da31f45aa48e7956a1fe440088e7154d06c628f81b09953122c653c03710f52dae5b5833f867e3902650ca89185e2a1c2b34c9f81c224443d244478946111a50fca970bc2287a64eca9514a21d1264dc86f07c1326616a8ab4992f08242e04aeb95d62a2a13ac88f1575046617e80a70231088613a82210126085a64aca9b0a4a172a636ca9713362eda633c41f0dc9037606e890898cb2a3c2ea8a5106c124ee6dd8a93039e30945518dd7003e30446e188751275053e5448623029d1e963d280e118522bbc1904c63991a33046148b99194a0c82417ca8b19461b9c41747a38d4a21d465286e70f46328a29cc7c10a710e3e353888f0d6e2aec1c74305991a0c12612cdf318c52f8e6f98c648fe737cc3f94b639be231923f0cb630fc12ec65b18ddc95a32b443f04b9395a23772204cd2908111e2e694878a87bb0f7467f4b4187ba340259ac3dd00152b3e05a8cfe911f02d468046a7816a002a066c0cd0d4d1b2606686c88d4b033467e440188021a92351c4010d451e9607a86a48a27144c5464605911e0af2032c065151910e621c86048a831e942a04295852a2a5a51acb35153527ee5a58ace93f3149c636488b85da222a376c6ed151d1a4621c8690885f298c5474421811210bc21049c996822a32126c12b049921560a3885488b7049422d415982f205623b3c9c91511178e2f1876685e3031c178819d005920fe5168a67130a20fa0a5c18f029525ee0988c66829f053c5444949932a24144bd49259b7604e2432c97f0d651d4627f84c08a731adc29c438f942a0e3a29ccb93071d04e609c8a8b194a2b7405a8753151e1d442a88d330fbe04e41a4cca515ba02d4545878719e233fc4ce8349176203d46188c2f0b2e02c429c860b14761c1c55789fb1536244c5d5886b152e2f644cd8be3053217b23a9cd0912921f7c5478753194a2b7405a88648ea72aec68a83491a56320c0708cc1196e32423a8c1390527329456e80b5129104e609c8237816a0f7465b8add1946324209cc00b19e233fc35b85510fbe34cc4ce82371a6604e45474237846e2a6a148c8b50ea108de1c886fd0ada08dc2938d09040a345454787051a5603d468f801d186203841bb860b0dfa2abc0d887910f1e1e7c5fb86610b3626bc1498291051e2a6454b8c27189a28d45d54247848e2a321bbca8d19720ddc3a98cc0846f149c1758391152e08dc438c6fd0adb149c49242379a1208146058d15151e1c146518d2b01ea2b7400e8c3117320384305856d032a330465c8a3b155e06c43c8878f17ee166c449887113f208dc54c4925840a2a3c49287048723149c617820501ea1c1209cc913017e323c07a8c2f0722323c07a8c2f12262074410882d19220304612813915310e465cc8add194609841c88011801a00445568a9a87232e6456e8ca3151a323c07a8c2f04f630c44898815104207ec17389c318420e441238a9b02c213fc26341fb84c2244c05f81fb030629bc27a8a9a83f731a454d41399926244c0608a9b0272063c0fd41399926244c0608c27152a20742ea8a9b0271324e018819317cb0bb45f24c2595361b044878a630c9e2a541a78c24992321ac54d4c8f92261c140604c8d81ea1a8a492c0f500ba30c21c8c6fd151a2e6435180f5186201741c88a9a8ea3164c3a8475399462b72382c6a3124a2e644398ca2872329bc05f83b31226208c51d884d186230bc2cb8c55152e266c5f1870505321a0c16286cd04950076055801d17ba0e4214aca95052a250c3a94c8b8fda0e025e2c2b10d6125be4878a989293002c35b886599e233fa3e9c97f094a16da0acc15902691e6e350879a8b8b2a3c41a85d5114e25bc33d455b9d2220c45b989490b8912d62ad8a9687a305a43e941cb87660bac1ce416f82de072a146c28d07a212d23cdc8650f35141617584f480832a2415f84c30082042a1b2c50506c9044e54480b104f6044a501cbc5140531ee5468279040a065463d41d9951a12c40ae85e50512015c0ec4ac1807a00ec393489d913a2a6a0b7c16f11b11d9e2e987ed128e1d9a483ca8f0ba60e223d1c1ed151901863d18920808b0114030810a87b322c4483834d158225ea1a5c013001a0d2c1ec4c3b8bea303e5fb8c848f2f24846078c3b0f2d187625683648bcb2a3402b84b115790b0e1618496886b2a2430e85e508690da6544899506d1145615d80330a2932265fb8a9b183d2ece175852308ed15de2bb8bb2990f186457e4acf84062b3c15d4b41885a2d045bf4c7b951a12940504c79907a209c12a4c6d8792032c1a683a48a5f0edc29783f698d7311c622811f0d322fb2633c147159918d654788350c6931064bf84a501b530e65458a2b06f530260ec81d68b8313fc2e04bc3952a2f0c01245399812329429c4c09924a03d46178a9b0a722a2c5478829183d2fae33287a18b361e825f1c59710b22bfa33fc5970cfd2f0e15b85bc97570ecc1708c0892db22c44b64b99951a32dc3738a649727267450a4151951a05ec0a84233848608cc3ab4b8f958e2f9a5adc40f082601e2422c8451519151e04b8546966b21bc228427384e62b7a3f1c49918d9028654686b30a1e028403247e18fc21f8c61d8dda883f100420f4aff8bd619fe4cd867e8e9f05743a7448f90521754528848e95eb12fc5ed4af1836a) (ReplayFast.packedGroup 6 0x1eac0b482bd151608a40a08a890b2a098c2b58ac307861e6200ac15d09fe20a413c8073040a1e5c10c8039134a17540398829002e0d1c54c82e714a210fc217808b0f562a2c0a086b90ad605a400a8a888073084c04b883b134a175463a80591532142426087ab0a961df40a082250ad61cbc2f8849102d60fe42678ab5057e07a43a2803903c22f8443f85b88e5f057427f820504f208641128c7515161bf40ab8ab5098e174416a8a9f0e5d1eee54a85a48f3307ac0ed4797840a1de627f818f032613b4268408b802e2a64414817b032e2b1c5458b851556022c1648a2b0d822ad42fa829e8e67266448c4031953e2efc3998a8b167600c4453474d9516328c4db8cb08c831e5432046c798fe2774545866f8ff61aec2fc466d94a209e40ae84ff0baa016410c8c75085e2a2c0bd85f103c61df40b58c9903d1199e63984d08c6b169c65645ff8f2e38522eec205055913de68484f68aff194415c433795260b8419b8ca68a27323413a814d03da2a2c65186a516050ed613a838f142a1e6217ac817103a285a156c27900e6096a0eac14d0dae1ab20b3c14d15a22ff42b887f516e621740338bf30bb9053643a823c820b2a6c29185d080b7203402d40af8ae202ba00ac15d160e227c00a4017869a139c4e94015802e005454f8104823b0bd4156405b80b62a6a057c1d50ab5016e29380af152e20a40a6805b023a2a542ea8a51036610fc195857f0b360af42c4881501b6234c0758ba90f7a1eec60e411d9526047402d884f02cb2a2409d82ed05ce0d3451a408b8c6a2a2a02dc815023a05345498a970e9a09fc02c85130bfe2a542ea8a51087e0574604808b101e059437e805a811709fc54b80af029a144c02c874d02ba30244bf8b6b1b9e17fc54a843f0da6175470581ed19722cd43378c8d1982327c5a086b71b7609d43ef8d09023a39347608e211052036c0b388c31bca1f942b887f51dd610bc652832110ea08f45fe81cf1c5e0ed470a89211bae370c102881300e617c4678849d183605ac37282a502c5016e386832b097e0a9445f805b1512025c15b889f07c2326c65f8c7d01162b4a2ffc27f029a144c549874d00b20eb41a6815d0bfe3022289c8291516172c37b423d9a1234445098408823b047454b816d934a2a5208ec74d14de053413f88b1023a05ec4088512823b29bc30c804b023a139c102816c823b1b1c4148a8b0dfa28ac3608aab170a0dec08e834f0c6a22842e4823d11320b120a6ca99029a2a54255c4e7069a0472215cbef003a32b20b6ca6f0c32012c33a414d82da05ec0b6842b151605342ea84aa829b05b40bd814d1512199c336816d151610ac54b81b50baa20a4363869d8b1a164c54b854b137a133c5de8778829b05b40a6842b86b20d5c563414d953220a42ea87d509fe05744658a97134a2a4c13f820500e6274c4ae814d0d56138c11183cd0d390226321808908551f5e6e18b2e8e8334246dd8bfd127630944db8cad1b8505b64148a990baa05b43a0884f15122a4c44f87bf18e61f56363877c8e8305b43a6827f00b22a4c54c8a9703b61d0463982ed00e627c23a0c15d09fe2a6454984910baa09fc41486c70cf605041fc81e9040a31d2397c043057d05b63a6882915161bf40b6884110a22a2c2ea8a9704fe01643ea87d709560d6c2d48945128224640f384cf1352076a255c7bf0d8e0c520b6c8151516175454b827f1052204c102816d09fe25842608097137a20ec2cd416d90522a4c2ea8a8b040a2a5c039874d18ae0d5c1ac86fd153209fc05084ff12ba12cc26087ab09261d0418a814105da010c1fc80d682d3164c152415782da05a42c6816b0e5e2a24649814102ae11ee5aa84f4815f148c05741e782da05a42f940af832a02ba087c605058902be54982eb015e2a2c2418a74815f31ac54a834d09562a4c54b874d04fe016436086fd145601cc25281db18f6079c4278a8905d60eb45d983a508f612041e183cd154a02bc0874c6b952631ac545848305d629d2635c4ab172720a42174afd877a2bf2255ca9315320bac25544f790ea13da52fc8750b4d1bde2178a9488a72a2c37b8a5e82d705ac229466f986219bc61747418576056c09e874096d705742588c088bff204422b85ff18812cbe5d88c249607342468886ad08120074509ccf10dc917760e785dc88a705a432e43d988ae34ca0b1cc310f4a33c467d8d11151e2a241b78af30242089a085cc311b762a4c0e78c2518d6284a034c45302aa13fc222405f840a01a2025cb2f07b100d601a805f021500a6014804b021502ae0b18c1101562fca2a3cb030a8d2c4e5b58e948bbb38bc58985dc89ef344465640af89f613dc5524041951202bc020410f89c2043a27ccdc3172500fe601803e845313e41144cc58a4e32ba661c795003a11a265fc3bd075a16f234bcdc50d2d32f655f84ca9977120c5d94bf397e62a4a3f9c8f50d1e1fca65aca93057e122c6534cb388022e646524ca78766329a658c3210dc9318e65b8c62985309043724c25839e3094347404995120f240244bc595260cc45e24251907a209c1284aef8a4a11da023c97f14762a34144815d008e302215ac1410d822a6427382b4957b1bbc0c58abc823302a408c4401880203846148aef083d32be0658281049d30266048a8c995b33c45478bef0f161b5c655cd090dc9)) (q (ReplayFast.packedGroup 6 0x125a09ec403080a1ac200ac527152602fc00a82e10766114c54c815d09fe26ac22782c31196262c47f83ab06b2081413c8ac715a9005605f8527152602bc6dd84531532199c7058925044613fc54b8625027a06d472685f111fa0d641ab80311d8205ac103878f09aa166c00a8ca307061244639817d16aa0b1c5df8a0700b21014432852c82d7209c111815d09fe18940b586bb01321fec10283b482d7114c54c85f106ae0d6454b862511fa209c111813d1336057427f88cb040a09e456384c11642086412d821318ea025c1c582cd0b1a312c079897f095e16c44b1889511b2236c59e819f0252102a057c86b1515005627f8a99040e33c454b81b50f1e166c77584c10dfa34246e78e2102ba1b4c56e8acf015e2a5c0da878f0b3613fc10384c1104e266c0ae87a5185e175400a8291051227741f0866f09562fdc2968097052e224c4bf8a1f15ee312a057cabb19f605ac6888bf904f2206c4ae821318ea025c20684070286008c5f686ad015d103654b82cd0b1a15e4625897f0a59101e4138a97133606d426784b50e960b1455a88951126174c2fc850f07be1c7425943b584f208621c5c4cf096a0b1455a8ada82d72b3c6848abb19f634440b542238a4e2a4c4358787152e04f44cd84ff0c4a2a2c2f8819111fa2f6c10284c106ea052c16240af8fca02ba0a5c84f0c16156a09ec52702ba13fc2298a9915120a2454983b30166052c2298a9915122a4c31285d509fe1e1c1028c930982174409e8b26829708242f88357040a324c5638c750f0a1744634814b164e03942088407081a01e418385b1071601142eb416b942a2a642aa8ea11b9e3a441da822302d519a651b862c8ccf13fc48e8c7d10d918962298a9915262a54273834d0a4e24d433a4305860a0382229c453192117c61d9839b18fa11422d2c571106107960f28e1488a72a5c54586c1145616942f8878f0f2210fc22945f18b4a2a2c5c945a595362a5429385a48b7322144f486768b33246c4508ac5058908964c8889311c905e602b828902f208260ae87b882f328bc2cc815d09fe12c40bc82090449166616182ba8b131d3c032805310dd156e2c6868315fd156610681588a3b184441d45178cce2a6a27ec983190d12ae4b988e1112a280a146c51d09fa0a32114ca9b0955058e11481628a231bec58d449788fe28021eecb350d6e33c41ee446b98521e5222bcbef0ace103e09082278452089a1edcc11154505fe0bf81ce82cf26dc5ee816687af103c26a431996c61a3c5f142df8b1e1d72114cc470d3e3112111c01900422e0c5f741f18e0e28ec06d41e78e0e15620c8c8270262051c54e416b8fc205a40b540178a4e005a0bfc6ad17f901866e28dd700c105ae2b8855a8047347c4bd8d1c8043008c0108bf2803705140a384228033006400d8bf282d336ec3eb4167979607c20b2cb9502af3bac23540d5828604bc388405b94de20ac5148a4a808712940bf8cba8063064416f4015840a00c400a8731152a2a5c0b24015952e0054414803100862f4c03985f10e622a542ea8a51091e05ac02ac2c502221422021c031002a1e1c4148a8b0dee1cc2018ca99040a2a4c27f80150f0e20a44368a950baa1304018860b15122a5c28484d118fe152c5bb877d15161ad43f787e90f8e1f2437e851f0b52224c4a084cf176e1ccc0f340319526010c54b801500b613fc4368a9500b217ac284803109fe015433880150bd613fc4368a95036613042ea878710521a7202aca8b01a900c602a84ff10da2a5426085d50f0e20a4268835906ae152c5bb877d158e05043e4856b0a2213b454f878d115200c2021c4ff15262a2402180d598fe1342021c4ff10da2a5400a805b00aa2a5c28484c10baa2a4c3c3882915161bf43bf84d106b20d5c2a5877d158e1f1c3e48157099e16a200ac015152e2a4c06a8a950086059621f849d0a3d010e54c8205002a182c54980d5152a175441486250c322a2427f84c10ef2206c27f84d509c62c840ae89dd0512133446587ab0efa0504111856b0ba22a7c021812912a2166206ac0150c32182c0b240158b4a1eec2ea80150f221e3c414820502ba13fc26084d1152e0d641ab835b01aa10fc253811117ee05a41638589170a2a24276817d13ba31442b540d5840a13fc268835706b22a4c02c8a9901aa0e0c639817d08ae2efa06ac829040a00543dd8a990452373c27f8cf10f822a5c36984d106b638842608b191c9a1694705878f0f22166c2ea8dbb15263bac0ae8a8b19461bf456e8acf0d6e1de416f8ec102ce16342cb8b25177a287c65c80d5185e1e94190827519f62c0c3ef8ad117fa15c42ad81cf06322fb20b3ca9315320b7c27f8cf10f82328c56e8acf0d6e155426884c11b7605745448c3105121b1c3d28c750e2e09d43ef8ec119462b7461887a504ea3a4454c8a970da613441ad8e21098239347058dbb15263bac3c78ea100b201cc17a8157099e1d141478bf713660b1c2ca89b509da32e41eb814b06420f6c28b8166863309e463a42df894a11fc5d940d586b62a5c33486c701a908a627f84d51526057425882e11356125c3d3840506320c3418886b116762bf2112cc751609022e54a82de80732f3c50d4015952e2a4c414820509fe057413c8213012e016403987bb0baa269441d879704b600543368a51087e10bc24e80eb095e) (ReplayFast.packedGroup 6 0x1acc22784ff11960a3416182890412269456382ad0bb6078c0438b8c84632a542ea8a8b105a28ac2f28a510d8208c437f81d3099e1eac5fb850902f109de1e48a9305c2306c35180931946100444784a515762a2c4168a950da62a6c27f8e0b1d422a3465b86e70dde107c0a6843d0ec609dc54c8e91151e15542ea8073040a153c26085090cb6180425e8743057212845168a270e8e210c1798dbb15a215c417e820504f60d2c4f98c5d09990bf676082fd0efe13f43808387170d0bf6726884118361004351888f157632dc20f814d0fae30f40b1427781262a2c54686ef07922a4c170882d15362a54039825d8a9e28ac54785e514a211e425f865a849b2a5456c8509159108c610380d282f3220c64e409395362a4c0bc8a9b15261d8c0498a6f07920b845348a6d03b21c1c54a80730056316c2a78c03151e0d641ab814913f62a620bcc89f02f105264148a950baa03a452885bf0b7a25144a088830a3e19540b88ac90b5e1afc12b880b191217e40a482310eb5024e3b18a9b09fe2a5454982e101262a64547802b040a253c260850909da316c38086ec81270f2454982e10ec62a6c27f8a95151e2944039802b04f608142a7861d01262a6c3b18a9303b21c1c1708a5507922a54039805b8a9e29442ea88290c3223dc32c805b185605c40888601058a1afc074824d0bf22e7413b85fc8127316c2ed8c0302520d641ab84ed07620ae45568b4b026e2c242e0825d0ad6024c17e81ad0c120afa3b1c527153517f659480da88d32e7440985fd021d0b5e493892b11b102ae6e7846901560b5a37fc8350ec5196e54a85d5078a24dc27543a985c20ea43dd434b957e1432184c0cf069509d61848744844f306c3518275044e04842d845e5951620d437f44c98bca2a3220ccb8706222dbc2648418860b124c5c342279a12306c35182750cb6089c18243e394560f8a470c57b114d16c62d887168aef15dc16248d585c6295241dc1ed1a6620ea3b1c7630afa18a2469c1950a1919c66e7867090ab2a3465c88548dff1bfc5c2483b907632b2229c99908a5230e528854a9153183c341489986fa2db23cdca8b151a07b465c8a89150e30bc6528d33183633c43cd451d9b86375c4908e150cde147244bc35314de0174096835314de186402e812712911b2660d8a89185e2a1c364469d8aaa1a720c6c0c5031a1bd211ecd091a221ab4641823c90db0dbc4d08438881f306c2008cfb1a221ab4204840f0d91058e6188d091836107c67886e502c61a422f2cac70bc910ee00c8bd708751f9e2ea87e688af306c22b86349067342460d8401185e2a14111883290cf088c68848659836235454284f68d071a0c5444855860a21d46998cad1622328c41dc1ed107521460bd8cc48f2b1e5464184688e9f04bc0a2874e908338840b2483b99e2169a419cd1104e120ae5028adf15490176195805c902f388428748139512265445b480f86ae0d645638cc48ff729bc025416f8f1a0f240b747f3947a2e3a2b7c60b0add1a0e341896a8adf213c2b747d582ba09e427f8c748f83034451e84ed0541014e0bd82e100a603444f847bd959e12923ddc3c107391e6665b879915191ee660d8ca0883b2a6c228841d06b20d5c55f47af8fc62eca3d3cdcf142a2ff40b481cf17de008c55147999516328c3738c668f2f018470a4779951a28ec37989c88e9f2a241628b750bc2183c5bc854c8cff182c42985e10d0219fa16bcdbb05ad1cce5468c3f15111cbe75088628bb30f0c2ec438b8b2a0e2a38ec2eb068d1c5e3518cb28a432d0455d4015802a2a6a1b2c3c70a420d92338c5870ce10f8e1f1863a88d7318423546fb872639322c6cec10b191bde27189e28cef299c33b43a7874e0b122f8c5f108011b1e76086928ab71fd42ad46a7953226bc52d45d78d52175a34ece8f122d175e20685d6802b005413c82050d4a063c0c985270d391a962938b228d3b08142e841f7952e23dc553862d14ae07da337cea11c4205a44a58b9515ae3854715866e8d1f05d43954677930220dc5bd44b5952e250c25a444982ba13fc35984491505166654586c114a227fc2cc451d9c5614721aec7eb06b9166654583e31456166218ccb71063119c65b887f28cdf199c5b68e8f161e19b62aa866c8a3b2db428e455b96e605a442e894b0ab5199e7108a971d4238ac2888b950a02218c333858882af38544a58e2b086218c40ab466d90ba1632333cea11d723aec7588eb3135a3a942308b128a3b3a4428e462591ce23a455a445390a22be200ac453152e269400a4049951202cc02445f1922229922c4c45b0b11175e0e083b68b7338ac5eb87b68b631e94488830488a72a5454d84531532005a28ece950a3905963fa894b16e605922c6c45b1d7216262c483b68ab7116c5ca855b076d162634981c08ab72ccc0e0451d9d222a6428e89c70d2607041db859d0aaa156a2bccdbb15a10f3e72083ce8ab72c3442f451d961a3aaa288ce311c8d143e7178832896738bc72344a58d4e1ada24bcb350d6d116e7758866881b3bac3d741c19dd60702205c4b10b11012e30c804a880f1e4428e4225915a08921dac5b9153104960918125112d0e2e30a85108323064454740cd844603321a2c13310a90b3645a845a852f14c44ba422388021a9200ac015153505f61a28a9282cf059c588416b894a))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc08a8919126e006454a81b302e62a3c41485d5137a166c1c582bd112612fc3c3877d09ba064438389a5109a032c51d8a930e421c4c38f808300322a5454d8a9300860bac01883cb0a9e1f0c0b74083919e020c1478cbf18a9020e4498a3b152a233c0f3828f10461d1432e8083099d04564a0898d130e04520bbca95151e17540d38ba882e72a6c0b98205152a14220b9ca9b040a2a3c54a8a9b0ea22a5400c84dd02822a3c3c388290baa1b642a58a8b00ce26944268707036628ec54d8a9302e62a3c00c80fb952a17543be87e9131203ea0b9c5af03760f4409a875d0eaa07e444f8b2702c73014276882482a72e34475413582e605da085ce2117fa073c4a58b9515ae147207dc7c50f8e1f242d484cf0ed60b7a033ca6d08a5011e0c48cba80632a5454785d50ef2197a00cca97151e2a6c2938019153608140188a9b0032081413d80cb181a2a2c2258b3703162a542ea84ff152628ec02388f7130622c42688393070e1304300865b057212f42498311170e106419287f70aca2d94033848a808f33c47268a9b0032081420e8ec11c42342460d8c0d1946100467d8d111a661a8c5678abb142a0e3c13d80cb1516112c59b818b152a1b4c27f8e0b0a121304268880f0f321e2c3f085710fea011c55481111b761b0c6e186410cdd011e70580191a66306c3518a9b040a30346518401071e1f842b8841d1d822a543698ea115323a442aa855a80632a34016c80f08a1006654b8a8f1536081454a85d510520064528843f010e2a6c27f802d0512257454a8961012e101c00c843f065629440ae8c750baa20a45498043113e03a42cd82bd059a00c42948046810f2a2c2f286c100db2fdc3d5404781b6310402384488063057454a85090ba2044443e8acd189d006654a89a515362a64748806d0032149c0168c1b0d4632e42f88cf119f62a6c27f84d509c60a244ae80ef0a420f742aa8e4d1c4208240438dcf152a1b4c7058ea1152611440188c7f06ae3b04651841f160610f42bc857102ca2b1c05085dd095e02141a180d7839e36ec5fe40199536149c60d86a31532021c54a89a5153600b4144895d12c2025c203806d19e22b3c37388290baa13fc26a88a3137a166c1c582bd11263134618822700061ef40ae88cb0aaa3a447268e2118ea08246e786d31a12382c7508a9308a200c463f8ec11946103c21e85790ae205946dd8bfd039e2b1c1568b0b0032054c224810112b101b65498a8b005a2a6454d8c7f09fe2d62016ca9b040a1d8c0438a95134a39345468a8f18361c5c65b852107ba1b4c7058ea1005a2a2c65186e7083e053421e85790ae203ec3c7879100da166c1c58bf7000610fc54c8e910aaa38840b1816902ca3b04549847f05d62a6c27f84d509c613441ac8b21157e132c158841101ad03ee705808718361c5c65b852107ba2a340168a8b0dce328c20f814d087a15e42b88763152a26947268a8f0baa20a43698a9b09fe3a8454980d315323a442aa84d11642130426a8e2106b20d5c33d89bd09c60504036816302d20594760847f07f2035e17584ff00e62afc0948bb30ad61c543f18105010a08841788bb913b901b654681b510a619fc4cd89a2805b2a3c54a85d50ec601b454d84ff098203ec5498a9909222a6c547882909fe13441ac83570cf61df40a083f900e627ec5a582ed005a035c4ee8b7d02aa10a207dca9b09fe1d8c54a8087151e01b454c84c10a123a444d28e4d151a28ec38386d31c162a4c3c787910e02166c1ab8e21021606c44498c4d186203ec1758185031a132c36d82b9020a153c4458b5e81f72a343738a8f19e22a6c27f870106ae0d642aa8c1b0e2e32dc7508a931d8203ec5fc880d13f62d2c0f3888b0e361d52085c06d15322a6c0438a95134a13fc54784d509c61d8c710870106ae0d6459087910f1e13042848a9309223a445468a3b0baa329408582eb030a2d740c6812909961b6c5e187e3056e04141de82210e8a00cc445830b128e1174602410b9c16306c38b8cb70a420f745468a8f19e233ec20f823d087a15e42b88d0915362a544d284ff0e020d5c1ac878f0f22166c2aa8e4d14761c1c6e786d31d422a4c7608165101a27ec5a58351058e222c6dd852d17fa042a07dcd0919f634442908c1b0d460e3c50a84570af219c42ad406d8ec62a5454d845106ae0d645478a510a120444036843f151a28ec38385d5105213fc54980e901d6230c33d851f028215044c4898700e609ec5a5856b0ba22a7c16389f11116153c15e80fb117e170c301821b058a1d5c2db87f910021dc45fd406d80da021c5478a95087e1d8c5468a3b0e0e17544148a9b09fe1e3c3c88c890b360b345d2859503e229b4534880b174e08bc0b084cf13ba189454a8a510a1232743d685f880db1d8c54a8a9b0a122a4c241808705d62a3c21f8a51151a28ec2ea882904622a54284843f14a22a3451d87070baa13fc3c787910e02322428f859b030a0b1c166859500da11dc08282751786056c09a856b121a133c11986c4846311440c28477004a2f0c15b83bd193a03a4461867b0a3e133c0a082cd0ad60af42e888bf006624a44968bd1061506c63c781b1191102260448a9881272a2c54a8a2b14a2196a043ca9b04ee082416184c91536081454d809315260b8413b815d151612c402b8abd152a1d8c54782311532) (q (ReplayFast.packedGroup 6 0xa3e6e28bb0851b3b042b442779d82116a118cec10f5108a62b8850e844f23d43fa4223844630da112c875186d08062cc8a8e83cf102c54641bd8b62144a0dcc52511a906a61ae8a8e801329ac00441658402253a0abca2d0ced01460018c2f15122a1c60d8a9b151e1b5c2938a9700a233c40668bef1a66172c544820509fe1e1c0a588290bd6266c2938a950baa142426084b51751014654b8a9b02ae2a3c2938ec100a2306c3518003185e2a2454385b1111e32e42b387a3186e2a3c36b8cf1019a1ab4252818d0ce22a5c4cd8a9b02ae149c7268ec11d422a4c039814b0c1615bc42787870ae6164c0d4834d068e0b9c1768bd51146139c54c8e8f14f221e462187111c4205940d7c1691c1a127457a41a980062a6c2938e4d1d823a8454a8e0b03521b4c0b481ae80a306e40de81b9153639341028e2118361a8c0018c2f15122a1c2d8888f1972159c3d18c370dae33c406686ad094a06343388191102e2a6c1a6899b0a4e2a34750867509ce3a3c0288e0d0da631940b281cd95163ac475989ad02f627a42f680bb11522f9a028ca9b069a149c33a84e71d1e306c3518003185e2a2454385b1111e32e42b387a3186e033435684a5031a19c46e78a931b7601420deca99045106e660d86a3000630bc5448a870b62223c65c85670f4630dc36b8cf1019a1ab4252818d0ce22a6c2938e4d1d422a5470586d302d206bc60d86a3000630bc5448a870b62223c65c85670f4630dc36b8cf1019a1ab4252818d0ce205a44188a9b0a4e39346e78c650f36018433741af95323a442aa8840819b16c465c85670f46033454641a99512182c2b985930bd6213c3438067152a06d43c3814b00e6069e41485d5133610fc528848f054a017462184cf0d7229a4448888502221ed42fd835b01ba28c41de829711c506466e78c1b0d4630bc5448a870b62223c65c85670f4630dc6998a150b0e05a418c8e0d00c231943cd418d887a15e20bbca150a7215e20abca9b040a04543b18a99184e000c544860d022a2a646178a87183632e42b38a970ec6265c7108555151e3a4434186a30b62223c3d18c37151a3b042528ea1152a382c4d286d3068a34cc4848a15070210f42bc82c50ae21fd40ab85d500062a6c3cd88350d762ddc3a8415782ae20ec42a89b71515055e6e7816900c2055a08ac11502e3172c3b1416f852217d41f140cd8b4e2444066411580062a2430689970d062a544c18115027f081c5478a510aba2a5c47b8ac8822b2a6c001810b951218344588a950a4e260c5468a8f0baa29446328a8b02f62a5c44b88f71856044400c8089907a2a02004ca39001101463eb810b01aa0142041c46316ed000e3b180030b9501466e18dd702162dcc1be81e50ccd00c61e784750a023a8474b8ea51d761ecc2eb402d952a133c52881110c7a02ea001ca9b0a4e000c54b401993062a3c2ea8b770cb205c420b400395362a544638a9b040a00c40bb802d152a26945468a9b00322a3c41a85d500061b5435d8b77101e191a001ca95005a26940188a8d01960a041278a9b003205dc0cb800300a2228c407867480a32a544d28983151e20d42ea8b77185620fc27586b50afa0f4409a89e702e217cc3138613144e1a6c334822480072a341408019151e0d4c54a89831536319454c88350baa2a4c24888510b6a05ec10381af0352076c026836b00060aac36f8b770b8a1ad4309402d953608140188a8d153600b454a8a9b151e1d440188a8d02ee2a5400c8a9b01062a3c3c388350baa13743be81410fde1fa459386fd00ce2a341408a930f7e1f143e387c90ba201442d4819317ca25040ed8b3b1232157a041c031151a2a4c44f8a95003205dc6328a9909222a6c54788350baa032c140817b0ab2020c56181cd0f1a0f341e18115040e022208aca950196319454c8a8f106a175445e86af04e619d45b3878700ce064413181a9163a228c498890b037a0b6c36c8115027e25344c482b881130dac0b782ab0c860224271813f08662c7a0bbca9b02ee2a544d28a8b00622a34428820482ef2a6c1028031151a2a3c54a80cb050227dc54585d500322a6c54988bd0f0e06cc0bb8185953203a4461843f14a22acc08884a70a3e166c2bb82bc82ef2a2c140817b0d5e098c13984910ab2020c56181cd0cea0f341e1862111462c7448581b9093e1314180830315a500c654a86d318361a8c6788acf0032382c54d8ea1006234cc0bb8c650dce2a647488555030a328c417899d0a7228540c688f71c9a38842bc8571034e05a40b28ec1040a10720d3ccf119f608140d3418d9536081454d8a95151e1d440188d3318361a8c6788acf030a20bc4ce8a150a7233ec6518a9b152a00640bb8c651532155474886e7151e20d40658a3b0baa382c5498b770d761ad40c68835152a17544c183531826180427582bd0376163c112418d834e1f842b8818d1d8224e4175877909d6133c4e7848706ae0d6415b8cbc834f34cc678863508a2107c4078cb6831b2a543698e0b1d423934710855a830b2a6c0188c1482ef00c40b9c0cb15362a2c629410b9c421f5c4188ea1021610ec0b240319536081454a8a9b00622a3c3a8416f9532124444f808306d61e0421086428107227c2ac84ec80632a5400c81730322019c54788290f0e1c1c0d985d50db21df44de87ef0fd2166c1c584bf057a) (ReplayFast.packedGroup 6 0x20aa0d5c6a30b62223c55d8d090836219c0a68c830d5904de293820505c213fc45e80d10ba211440ad8183026e2b2c1c28c7504b2122c0d681ab061505464cf8aa681432a2c51586f3179102265458a2b011101ce54b8a9b0a4e01ca045c0511a12000c5448a87185e306c5458ca319861e5a039c1511532022c546815900a22a6c27f815d1196000c549820504f21f540398b59164208644b08785098e0d5c03184e3158e026c2ee80a104da0214257826b171a0e0c2488517153e00cc1d1830a82b3014454d815d09fe000c10282790faa2d6410c89610f0a131c1ab806309c62b1c3f9809b04b20564136808504d5054654b823100a22a3454d80031512081413c8961012e2a3c4148171152a101c2ea8a5102a20aa65a4881d102a1eac35c899b087e166c1ef8a4505490546546823101162a6c2938a8f02e22a543698e0b152601cc028820504f225847108c1b0d46000c5448a87185e16c44478abb094a32e43dc81bd087a36ec5688b39012e101c7268ea103ce05ec0f685dd093a098c0b78ca508721f5c4a58b9515ae0c945b68e2b02a20a366e7843f0b3626ec1958c410f6e008403241e7952a0814546827912c2025c203816f15150546546817b040a057427f82790432149c3ea84b1058603c616f83a902a2079c58f848b13820b04078423182e22a6c0288205151a09e44b0815d09fe086429387d50006315c1ac835700c62b1c2f4809b04b2195c2798785082a03bc07b84f081172a5c54d85271536081454684ff046226940454231840a315c08ac35906ae0e545c7408995161d1c35e82c4810708c414683b680a3000c5448a9b152601443b1808905c6045446a8a8b06d20aa438e89e106120d3454b80d10f1a0d2c54785eb06d62a6415a85e501050da63b1805101122a6c5498399153214340cd819d079500b6545857d0af620d454a86cf03a612fc01641158112045464a4295951e2a2430683690b222a2c42c8353106a1b3c2fa81d305e104560018a89022a21643068a970bd61a1c3b1805101122a6c54988d515160a541ccc76300a2022454988d508150a5654c8a8f0a1a0a540ce82a106d6114208ac0890ec601445498a8d11a62a6408a42ad9d6a0ab2044c17100060224191436599e2267214aca9b152a0d6c0018a8906ae0d6441a86f30bd6175442c8a93130626545768009072a055c14a868503ee17b45198a27040a2cac1e281590a290c0e2aa8ea11c9a2dcc710830285372ce45b9830281131d8c0018a8915362a3414d860b0c1e02241ac8357176902260018a89152a022454785d515322a5c2f583cf05362a4c02882e10c1e1d8c1b28979106a322c54683990542273c3c6853d167615f45c8889d17aa141c4518c1d16022dda14dc00315122a540448a8f0baa2a6454b85eb079e20d46458a8d15360a6c20e835b0762081c36a842105890ec60018a89152a022454c8a8f152e2a6c54685d50bd60f3c20e835b106a0a6c645876300a2266c14884b507620b1459680df0f9a224c5db43b1906a2a242f585d5133612d41d881b70a0e1aec2608b768843266c25a441d952601441708a950ec60a8420e88a317aa03445c889cf0841107654a8003151220d414d8a9300a20b842ea876315362ddc0a086bb0d6a2c9c3e089cf11c21072210cb3b114d107625f84ea879f2a6c54c8a8d0ec601445498a8b079d022654a8089083331945454417839e0c0a044c365000632e43dc8a8d1c162a543b18a9300a20ce460d86a315122a1c61785b1111e129475081ed044a2a5c36980891c9a38845478cf118ca1b5c64580cd194a1ab46dd8691087a2b443eb8b3912962e5456b8417152a2a5c001836500a20bce53682f2882f1e6c34b87b71c560bf45b68e8f161e0f8e2aa88630b190bce544860b0bd6213c34381b30ece0ec42b9868514ae233446b8ab901fa233a044ca9300a2000c5448a950ec62a6c306898314de25c40bd8053151e175452882b9185612f4179801980320dac044436580062a241f18a8b151e0d94206cd330c1621da1b2c36500062a241f18a8b081a2a647108a95151e36ec36b85551d22306c3518a87185e16c44478ca304462a5c3698e4d1972382c3b18ea1142a059c5b9885d04ee0edc0e082970a02103e5ca894b0fae2fbc67880cc881b0f8c205ca8b18ca2a520b7c43f02dd0f8e0288a8d0ec62a6c54983e3000632e43dc8c1b15122a1c61785b10d46223c54681ed044a2a541b28a970da639347058a9300a20ce42528ea11c422a3c6788c650dae033465286ad1b761a4421e87d715a216944a58b9515ae0c945b683f99c561edc34b879b036610fc02e43e395320f3e0298559079713b41508a3487632a242f587d911a231b21b2ca951306000c1aeca890c1a2a5c45888c482cf1a8c2d8888f094a088c3ef8a1515a22ce41148e371c720df43eb895702cd0c96587831990c609dc1fb81c1052e1a74158405195360c6402885230b95020e54588351532020c2318bf50b9e17242fa8b4518020a14143867c8633000c1918051151a2a5454d8a9300862a2c0b58c6515310146001805106450c0e42e894b04ee2e541db850106030a5c0e042fd9c5614445ca85010e5e09dc1db81c1052e0ac42548899122d0bc61f7846915110b7e256827d06c90ac675d86c6855b3aec35442ab9d72103214bceb90d8d))) (q (q (ReplayFast.packedGroup 6 0x93217ecd09196e30bc1908a1285d3070c49985f885cb14941a5415989fe2d5c654815885c71a2c1d3428f9356111c0aa8ae284df2a3442c87db0a7d0966102827b0c0612d2126ca951306192c5644249981e0af2120c3bf091a146437b41f794562e8421a85f482af26444554151951a216400481570de628ec2cb8c3d13920d140a889cd11121d1c05d868d03ed08c66848cb71516328c09b83210855087e13d8205152a294447b8015151a002405881570de62e2463c8ab7120e1d943b08747110a0c5c52b82e883e72a5454c8e8f172e2944280886304ee0edc0e082971d6626b453c89b9099e264a08ec2e308fe04720eac27f18f106b6546859714762a6451586f304fe160c60c8247045e071c0b08c3513d60ed444a8a1f0e8d05fe01e827482d71de45468a3b152a055c00486f3068a264447b816b04fe31e40b88931058a141c3e684c10db905c642386f303520f143e587cd144e1da20b5ca95068a264447b8a8d165624c4162850714ae174c26084eb06ea25f43e88758823b2a6c292811d14a5059670587d71376382c54a894b096616e40f9415996ae2d3a0a9ca89132e194a0a8ca8d10b22752021ce911532108c2aa841680631edc0188042823b2a6c0ce819b09360474269413798c632dc5468a8b19461b9c19087768067373c21589bb0065007e4798dcf01de007c00e8aa302fd03be4798dcf0dca07545fe8169039e0f6c57940ab8fca2b44010801b0482053204dca9509fe13043a2403380661edc010801b08d501ce5a0849680ab05e454a4051876e29c41fb40478b5a2a32021c6970bfd00ce6e78796804b2a545288111004900c6010801b18e1000e0188c950005009654586f3152a2a2441a86c1014207d40498c390bc21a041c08989130e18dc124876509b205442b04003953600c402882050a4a11441ac8357157e2a5c54982eb09fe1e14451835b18f6000c54485971336009446a834b14a62a642428111151e0154545402580622a6c292805118f62a4c175820508a20d641ab8abf1476000c5448a971336165c27f878511462a541ad807315362a540188051040a1494228835b152e13fc3c288a30222000c544899b18f6165c21f80ab00622a6c292805118f62a4c10284511476000c5448a971336165c27f878511462a541ad80470086026c012854d056e17842f38487141209ac496803281572a2c5478a2b00a901ce54c8a8f02d6132c2ea82b70822121c5658a3d0ac629242a6821f0bce24b4267826b127e236a02ac6f3106a1bfc0fa83c5012618dc5ba40339182236a018ca9700e62a6c02884ff1a12306c0018a89150e30bc2d886a315262a3c02a8a991d22165c4cd8a3b00621bcc38387090e061c2c5458ca51a661b6c24881ab106608142938017071e1f841268a951c1633c436985d5097e130436484d102b2026c2e882d91c4232dc1768033107a2ce43ca8275043e0a3c4a1842311be073c306830280632a6c2938a9b00a201cc0018a89040a015454c84ff09a20d5c1ac8a93006212445478017152a142426085d51476266c2cb8165013627ec54f854d0066025c13a82b5128624b411788df034231bc30688db02ca124427f82df0f820b0445e83a904f209bc123816113561134227890b163a054a018c0311536000c544805100e6015454c8017152a1b4c60d86a3150e30bc2d8888f15761294651841b15161b9c0a6843d1b762b4470584ff040a388459c8d0919e21b2426884d510ce2a4c17082df01de1f5c432886d15e634cc1ec8cb70a361fec1d4815d12a500c602a8a9900062a245458291151e20d454d84ff00e6081400b8a950982175451d85970062022e0da89bd15d100c66e78a9b00062a240288073151e015454c8017152a1b4c60d86a3150e30bc2d8888f15761294651841b15161b9c0a6843d1b762b4470584ff040a388459c8d0919e21b2426888670aaa3a447508d3302b221943a08cb7011603bc4a580ab1c560e4c218879d0c62393442e803081df2a3c54588351536015454c807300062a2410284ff09aa228c00b8a950da615547488ea109a21424710894b0862217413b83b703820a5c2808b951c9a18344c187e7070e196c15c830480ab01cc028800315122a6c2cb899b046205c454a843f00aa0bfc2f382050a4e026c2a640559536000c5448073151e149c02a8051040a05c454a8a510baa08c451d899b0b2e13fc04d854d012e17842f382b5110e091c2cd82cb0d7207f43d5883d10520b64268409b89fe2a2413f88530582034426a84510ba2056c0b28183192e2f3463a825900c603bc1318537013501560018a8900e6165c4cd8a93153601441188a8f02e204dc2a685e1012e0ce41028dbb152a29443698e0b14762a1c6178ea118360ad465b822f0f72015409989a107de10b4307860d194a0ea47268e21035a3a3c1618d090da21a8c2d8888f157612943ef8a1515a213dc27c81690f2a089c4a586970bfe2e5456b82fc858731bc6994055952a015209bc27f10a604da160c27f10a622f215ac20504db09e44b0426b8e061e8417f424d82861d3a118ca9b0a4e2a2c0398a8f0d821bcc41a8a2b1536000c5448205174614d437f899b0b2e13fc2e5823116ea18dc1264231952a294408888fd16b106b616f84ff07ae1344590816509aa0d641ab85d109c6104c5a582e5066a) (ReplayFast.packedGroup 6 0x2fc00a803f1846040425b84bb097202741ea822d00c60f4c10a8107021201dc1154033952e02fc0138a8b1536081412884ff002a2a342e58a950a1200dc59e88b1116a22bc11a8a0b073a2a4c3c6803318d224bc2ec826504be015454c8b2108fe1eba019c037152636ec09c8b3d046a02fc458839d0f1a39344fe8a0b142222bc45a8a9b09fe08143c28a97002a2a340138a8b04a2172c54a86d30982382c7108ca315ba2e6465b85211a123a846e78a89185e158c2cb8321026e02ac59c8033152600545468a8b0de61b045608b5b05d200e2019ca991d2215545b98cf110ba007c4a58b950a020aac29781c1055a245c5b68e2b006634cc5fb8aae80ab2fdc54586c10402321412c853a806f2a5c01b805505d62a4a02ac27b004e2a6c05f892f040a11441ab835909fe1e1402f8a93002a2a3405f8a9b004e2a2c10282510b962a543798a2b0d82246c267890f007a10fc28484ff098228ec0288b5b013613fc1028a8d17ee2034163859509da221c46c815b00aa26fa04dc201190a22445e788d90b2a17d202fca9916422a4c0138a9b18d2097c132828b04f602fc4978205002a2a3454585cb152a142427f84c10766014423f8bb30932045c3f18129078629bc04d83c3076609ec54a8015151a1bcc05f878f0f22206c4068c19099e017c47783970a8e016444984ab11360d045d6409b81360e5c02c84ab06822a843588411178d026e31181be80bf2a342cb8b810b0a05fc5f5403795362a5c1028015151a02fc0138a8b04a2172c54a850909fe130451d86f31512158c2cb899b189a237412389a7110e0b5c44a8a9302c20b440e1898f07660bac220809b08ca0adc13a8037007a03cc4b740518f1a26440e54027802a2a3454586f3147601444e48a9b017e017c0138b3d116222d445782350c560e7406f835b0f1a24c45ed8507058a08142608374804f2a2c0828a9b00a2017c0b28015151a1bcc51d89c9152e388465b8ca315ba2e645a080bf004e393405d8a991d220d9462b835b02ae071e5448c310642155470584cf0e221b5c75080730dce081427f827b098233c463c8a5f0d5a10f42bc8b3916e6217413b83b703820a5c2808b95129605a45f78d330f0e1374573838b090e06cc35a82c510fe0af20abca97002a2a343798a3b139202fc42c85971336071c12388870532222452c8a570fa2178c1718837149e1b7208dca8d0b2e09bc0e340bb95160144632805e804f00545468a8b14762a5c37989c9017e05441a28a890176046c0ab8357071a05ac11c836b004e0e5a0bbc8f714a2020c06d4165802a2a343798a3b13920d340ab8c651532309c49a8a9282af2a5c0ab834515ca140c16281d10175017e54a85ca80a300545458ca315ba2e6465b852100e62a34373805f18620c8454b80bf020a2a6c2e58a950da6382c1028a8904f631e4750850902ca2a64748855519e205dc75081051a122a6c1028a971c42017c6188a89017e2a2c13d8c79002a328c56e8b99196e148454686e7064205342e58a9500e610f42bc86d31c162ce42848165153233c42aa8e91026e2a4c6dd80ef129610c442e827700a2070414b85010c6238ac01989a51a6505de72681ee82cb005409eca8d15161bcc48786510125020e54a84cf12ce13ac2d085d314f9017e54b8a9b09fe08140828ea1002a2a3451d8a8b19462b745cc86f3017e32dc2cb899b027a39342e58a950982017c54d84ff040a005454680bf1516172c54a8a97027a28ac360808301ff2cf411a862b073a0d6c0128a9713362a3454586f304f603fc63c8b7d0426246c0b084cf048e19ac33184b5058a2ad462f4083951628ac54d84ff040a005454681050b962a542608597152e28ec3798c4d12e6036c284889102ca071c16282b30ba613ac15382a3010620f44138a77004a2a5a041ca8b0d8228ac00a8a8d0de61ca43fe855680bf2a64748855516b22c843c2850906b20d5c2718069167a22d44578235073a2a4c6dd8139010609ec09483cd01fe325c02f8213057605845508845067a229446d890b074629ea041ca97152a1b4c7058e21002a2a2c6518add173232dc2908dcf185e020c1908bf70156077401840699a1233c44798555152e2a543698e0b0b2e38842908ea114762d04626889500d2022c699817716722dcc42e8277076e070414b8501172a252c5498dbb0f4d022e2ea88350522022a0f7cd091c42053421e857916722dcc42e8277076e070414b8501172a252c5498dbb01dd075654b8015004a2a320b2c12f0d1d04f654d84ff040a00545468a3b116225b45b084d1112a172c3c28393070e2a4c09e8015151a2a2c54b86f3049904f654c8069067a2a84276813d0e45020e54b8a950da6382c4cd8015151a165c7108a8b19462b745cc8cb70a4228ec6e786f3185e0c840558b3916e62174018823f104e214c4228af10c06306435a84b506060b12018c0151516328c56e8b99196e148454686e7185e0c840a68a97152a1b4c7058e211b9e34cc11889bb02ca2e54280829701063ad4018891682fb30640ea891a806f2a4c01b817d060d04160cd819d020900c65b68e2b05fa00c2082ca9b040a04120e8c7ed03a20c520a9ca890b2e054c4b481ee80ab2a540a285d3114201542fc880d17ee2ad42ca821902c21f4a181c93303861ed2126ca9511ee294454586c1106a)) (q (ReplayFast.packedGroup 6 0x74c1e287f715323a442498a27145a00f4398855516b22a547058a971c420d6c1ac835719e22c843c286d311e61ab401380331336011c01f8161080a31d41bf89230bee237201fca97151a28ec61e899b008e212c43081610c0618b42ba40339b762a4c09c8ad11672008c0a18c310e9a2bcc4dd87d7129610c442e8277076e070414b8501172a18c47268e2b071a1edc0868bec804f2a4c12083b3040a0b4c05f82eb157e028c03c854315de00b42088bd90fc62f1c54483c3021a010200fca8b0d760054546875f0de60dea00bc027002e2a5401f801f15262a6c1708a8b040a00ca01fc017152a009c54d801f008601145498a8905c22a2c05f820509fe2f04089827b0062130465a8c790f0e0b5401f85d51751011600a8a8b151a2a5c00b86f3049a2a62021ca97002e2a54013801502a22a2a018ca93048202fc16f88a5006d005e00f80bf00862a6c00b8a93004e2a2c1d7801f05c22a6c4fc8a89002a2a3454b8859024a00c40fb8a988087320454d40319526007c54b802700862a545458a9b05ee005454686f3017e00c410284ff18ae2ffc260835906ae2afc172825114a62a6424286cf0d821a9c48d815f0106173463b8b43043e0492021c01f152e009c54d83b305ee005454680bf190227e408e8295153100fe099812f15260b841d98015151a2f141988493007e21ea013c027167a007c16f801515162a3437980bf15260ecc54d820509fe010c1208037114a22c42ed804480872a6c54983b3004e2cf454b801f002a2a3405f8a99004a22c401340259902308c2ed835b004900fe01e872a804f2a6c27f8205004e007c16f801515162a3437980bf15260ecc17085cb152a010c1208037114a01245498bc105c20ecc27f8a6f00a208840ac803f1969014654b8029151101265d58045873a00d45444043953613fc2e58a93003e0b841d98027002a2a2c6518cb7017e010c2e58a991536081454b8027002a02fc54586c114562a5454686f3147605f40bb40439c9a2eac47f839d185e0d6c1908043151a2a24379803480873a3c7058e21152e2a543698dbb152604e400a8a8b19462b745cc8cb70a422a34373814d15a22ce45b984ff1d421bcc69984f714760cb419487d70882252c0b08b9516fe07ca01fc97f0bbe2f1201bc4ff09aa2c8454982e107660ccc55085d116121134201840508d900d65468a3b065a0ca4480884480532654014403189fe081405f82f70756128c16f8015151a2a2c3798a9303962f7c26a835906ae0b9455f8a9904a22ecc0168a2b0d82171c56080ed088e2c2419380b6805b097c43440298c1a29ca013c01f017e2a6c0148a9b0b962a5427f820509822a5c4c8801f09460bdc16f8015151a2a2c37980bf15260ecc0168a930766081417b80bf0a1a0cdc0cd819d004e0692016ca9914561b04228835906ae0e3455f825108ee246c24084cf005a081454b850909fe2a3451d85970ac606b429f81610c0627d44f5402d95120124089827b0d5e2d94147825f02320afa014ca9309fe128c0e5832f06521f74220815b0a09009e28680bf071a0ca4150846f01220d2a00fca9b006a007c106820f153e2a4a00fc027002a02fc54d801f0b962a340148a8b147600d459e8a99006239347488a951c422a5c37989c9196e328c56e8b99168214241b2811b038d009e05f80271516094400a8a8d0de6007c54b85cb005a243a01aca9b040a172c54a80151516007c54d80bf00622a4c019c015151a1bcc51d89c9152e133c05f83b318460e741ad878d17b6247c2cf86e112120b1444985070ba61304019831480532a6c2e5801f004e00a2019c7d10f9a137c06f4031952e05ac5454029952a2a5c00a8a8d15161bcc51d89c9017e081427f84c10a12046c544892f0f0e0dd41628bdb00a22a4a00fca93002a2a3405f8a9b0066172c54a8a97040a28ec00f8b3d0a1232dc27f84c1004e00c4497804304f6382c7508b550ad6056c64b89dd18ea025c035803705aa224425a82bf098631343c68029006a01140378059141e25ca01bcb3d19e22a5c3698a8b04a2328c56e8b99196e14845468a3b00e61bcc373803701b610fc40e8200806f2a64748855509a21bec0f7401f802a2a3465b8a97017e2a2c54d80330b962a5427f82050982009c018892f008633c4634825f04ca1b4c7058e2104a2328c56e8b990a4234247508dcf006e22c445a88af046a18ac726839d152636ec1ad878d079a0f0c492829d007e3a4400f80ab053500de5498a8b004e2a6c0198031002a2a3410280bf04a22a5c2e58a9509fe130449783b3006e2a642aa8e9119e21b4c7058ca315ba2e6465b85211d4201cc373816d1c9a01a4618832103dd010e51d8ca315160c846188597011500fe5458c3b00a900de5468a3b0de61b045cb80db16a210fc4d88815103a0e7412488a10f1a2e2a018c015151a2a2c01380bf15362a242b180330b962a5401b862b06b6328c56e8b99196e14843738c2f064205346e78dbb17fa22c472688af116a2a5c3698e211c1601cc21e85791672266c2cb84ff040a130475081d515323a442aa8b7310ba010c0188bf713a100de54b8015151a02fc2e58a950de62a242b18c19099e091c0b0899b0b2e13fc10284c104a228ec62688870a12225416881c302a624cc2208445152600dc5aa856b02820ba201bc0d9040a) (ReplayFast.packedGroup 6 0x324c05f891301822a6c38a80e3020e0d640d641079536041a13eca9b0d82243c531864f152a0d3c1a6821e84eb17d402241ef94de07ba137c0970d122bb20bfc09f13820c1a090c2e102fd047e08f81210d96010a059c3b3016509a61f482ba8407080c0ce426785c22a4a0c4c18904a501e615b807884cb0ef447f411984c6146424a811884bf18543088b4284b301c41cd84711476233a0a3ca9b069a0422068c0810e6901de03b8146819f0344067806e82b328ec60985f5172d04c64ef89e5154d04be097813102b10156157805484a320b45478bf70d82172433d424d8b920d82124c49309062d4a122ca99136207e43b7424190522f4a0dbc353065606da00bc07108ce005a11fca33144a2d4a045c08b151108e606780d1046701bc54d4231855e0c3a000c06f00022582116c6fd0de6062c5f38a8c811f0af44498c0680ff01fc047873484572a6c1b5821e84431fc41b380ea843f2a6c58b803c843b141c52e41eb85c207aa0eec1dd151506e63c381b884270d5410942178b920d3a0e2c1c51266201440c877c842b246c0034213810206b2108c15d05120872003c8a1000e0b12100c2610b6507fe3c68995073d07de5158a1883e728f41018be683df188c43b41eb876613b405941df80f60e6a0eeca99151e0e243608a510ba6010414f8a7e83ab294415c41d187f628f20e5c8091006285a0e3c32b16a106fe5cd88d881b705f406d41b9909a1c1c0dbc829189102ce0598100835b082c03441a990f206da0d2c2e10201067604a873482db05b466541579996055c666419b8d7e1baa0bfc34d02fd065642e845e82ff0eb41d0417d917622e45a141779536081429381368227044c7544171951a32e40f686a0809f0be4027416d8a6633320b5cd271bae34ec1f38dc2828f051c10a4165999633340ff82d102ad057e42e80b908bd056e546893f11d905660998a0c82af1db43b982c482a7080c439415194561bf450c414782c216da00bc4931431001e0038016826f2a6c09b41438d560e6c47f878d167a154a0a0c0b91d5104e645688b3057904de58a803c823b173c2fc411b89c213940f5411989ca0bea054c1970b0102362f58a42800b0234002805e814b02a4052805e822f14ac0ca825a816f0adc188409d88fa0272055c47d016d0276055809c822702ac74d40a784c2099c4af872681131c1c0444023801a008a04fc09f014e110a086c52909d200f2084ca9b0a4e00f2083c3f107e60aea04dca8f10721b0459f809a820b0f9454d410187920e92063c0c3018e0aea079c5f5007d03b63d880b681b33904056c0ad16d102f654784ef0c9218fc1a78b3e81772a4c1868afb061502e60558e98813b027442b40b7813a2122056c09d1d1102ae04e8e8a81472a3413c815d03bd02760388e84809f02c40c3804e8137099c4af867a813306540cb8a18812302c4048404f809e00ba00bc0170c71024613085b4809316ec00b80488117151459883ec81131bcc3858379151501ee05c80bd057501de10a8ae1042d01d6440888d0ee901c61ff8a9a80df0ff41fd82ba808b1bf402240238592004c24d802280d728fc4f74069859202b404a807a804f009c544406387ea2a6a02fc36d1529015616a82dc80a31c94545404993b62a62023c2eb05de28ec50b4045945618ea021cc45188e1a7c34c82c480832a644eb8b4d13b100fe50c8b47144100f626b8a9a806f2a5c4498287127900d61f28a98804f18cc31f86788047020403d40078dd2001a00bc6e3000d00161678004800301d4000401580e20002001ca8f00061d8c00b8261153631641ab8359169602fc102825b04fa00b4013801504d200da00ac015017e005c13080271536008c62c835906ae2ab427f8a9307662a340dc803305c20e745448a8d0e0e00d2019ca990e0e29bc3c94027802e2a6c013835706b22d2c1a68a95152e005454680230e0e28ec13080bf040a2ab401e8a89115e22d42cb884517ee2bc427f81f90baa1304018caaf10121eaa013c015017e18ac0118a97002e098454d802700662a54018803d951a1c1c51d820518d2096c544827f0b2e21144cd8c4d036a2e0439981c3112624cc40d8807177613fc0fc84c10f6900c600b81870306009c05f8a9b006100ce00a8023017e18ac1d78b9b0066005c00fc261153631a4546870714762a2400f8845189a2fc430f881f0c3608442a440339536005c0c18187017e00c623d8a92804f2a5c011816d004600545468707017e18ac51d814f1536005c1308c6914de2a343838a3b0312091406d8c271531008e54d8017017e08144ad8a910ba1007e5468a8910a61cca00bca97017e2a2c00b801f002a2a3437989d500462a543228a3b046616543f586bb004e081c41a8098804f216c13f8a8b0de631e41e281a9145a1e2425f817080472a2c00b8015151a007c32280231532115454d8a930de61aec3af8c1709260dea011c017002a2a2c54686f3028e050c0988088803f2a4c54d8205002e00545468a8b0de613fc01182e1004e1cc40188b59003e2a54413835b092613043fb803d0afe01e2013ca9b040a2a2c00b8015151a1d7c37980bf153228ac0e98aeb156e31e453b827f187a2a22011ca9b09fe3a8454983b3040a00545458ca315ba2e6465b85211a12005c35d8a8d0ebe008c16986f3017e373c51d858318f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2444cd820504f2258404b88f7096a2574515804080d301b41028915116201a2020ca5100da05ec54586c10326063c0cb84ff040a09e405f84ed09b631e409b80711236010455a8a7f0ba6038a005c2790a4e02fc00585810172064c27a4099817e0264545806d040209e204cc0990069026e7508e2102d2252c5ca809d1c2a38ac0c4409998ca0006057886b006a01b410282790302026451586c100da026c102827912ba13fc54a8529164602e4038819703260f94000849b09b631e408680a712362f3c55a864f01c502663528a2b11620264038409b8a4e02bc03680bf0b0200d40368193032e2a541a680bf1456026c0d6c20f00dd026e26d8077014e193c04d4181952a01b429380bf123a002e29382790172002a034c07107ca01a205cc18f041a2c8a048c527012102c671580b8812300d40368a89012202c41408181151606b42858b23107a081c21741ad80da2a240488a8b0302057c6328208831302b406c8e8f022619b205cc0d9017106060368a8903020814662418195122a54109815f832601ba056ce21152e3a847158511172a050443185891d423ae475d8eb11d6626b47528461015902e67488e95017104ae3fa894b01da057a05cce91153204ac4e3869303820edc2ce85550172217a095c0b91d55030e1fe8a9a801b00345df40b5818602d2059c12b016501b654d80351922018c5458071008a29bc29888270d822a5c54d83fb07fa0f940c08a51087e00e454985d303120b1c036418180c62a6c5458071008a29bc2988a95075e0d340c08a92802b01bc104400589fe0574437896100ca01bc00a8004834b2a4c1d6823082072cf408141958e0e31da0afcb951dd6057a0c4c3b309da001a0c0c3fb07fa001a0b6c0950422088439a4153977e01ba02ac33b06e20152003c00703bd00e654c8a8b0dfa28ac3608038823b1cb4566811d14fd04e610282790472096a090c3c90241048e00384f48233138401e41178b9e29fa07ac071030211cc50b40d1869a0eb40d240ad815a3a52060c241151d029613f884f049d02362218b1680f72a244ca8623109e023203bc8a3043d01a60fb8a98806f09fc429824e8017149c003ca9701a203d417684ed09fe31f400380a5026e2a641d982e700f629bc0868b49151e2a7c1648b3d087e0304034809506ce002c4a3803719362a3451d8259105203a415e859500ee1ffc07585f91032272c18986510bf5002e63e82ed09da2a7c060806906ce025427f8007026e2a64547800b04220f843c387f1105203aa005ca9f18fa0b9c03d82ed09da0b8407a8007014a29bc27f8137153210fc1d9839f0f1a0b2459e8815001628246184077843609fc03b4037951e1e1c41486dc801733c401b8e2118fa0bb42768a9f01ea1b4c17582e109fe001c0528137153210fc0688e0b07660b9c03d8a6f073e1e347478e4d1dd62d24547800b15163a8403e82c91d82373c59e8bed09521f942b887f501da065405c8b951c8a38bc0e7886b194a1e9467d8add159e26745458dcf151a32dc51d816d0642221c6dd85a70b2a2ff45a18cab0811030617082ed09da13fc63e8007014a0ecc173807b14de0e7c3c6810d006e2a2c54f82c9167a0302068c2ed09da0ecc173807b000e0294537839f0f1a13fc63e810d006e2a2c54f82c905c22cf410980d081eb00dc54f8a9504262a2c59e82e10592001c05284ff05da13b463e810d07660b9c03d8a6f073e1e34068ca97018321ac5448a8d10a6165c0608b80814b00dc00380f50e0e2a2c0684005814a001422140f5806e2a2c038804701a321ac5464037951e0bb427682e700f60bac00384ff18fa01c409b8a99008a2cf4116810314762a34515803d11462f3c4518a990d821cb4413881d10d60852003c4ff153e0b9c03d82ed09da31f41d98527152e2e6c07a8a8d02ba136c435827901522a3c41e8a8b026e08ac54c88a300e2257c4878a2b156e2d145e7891b0e5a0adc53f8007048600dc41e8a9912be1cb453f891b151e07742e98219156a038a01bca9501a2084c040809700be16ac01b811704322ad42e780e2822f1f3c52280de820704dc54c80710c5d03d61758b3d147603d40818c7d05ce01ec293808905c228ec17684ed07662a5c5cd8b3d02a6307c45e8a8904fe0c6a081ca8b00e22e5a07acc7d0a4e0bb427684ff026e2a62072c8a3007902b6056833e81c720f44af85f881c31e1c0db40c18386071205ac00d040502ce0918250811f04e4047407985c202ca00ec05904fe040c1f6401387720462005cdbb0015004613081888017002c5458ca515ba02d43a98a8f0022154469987df00160d22008c293001708dc0058cf119fe1adc2a887df1a6626740098d3300222a3a009ca9b07221bf42b680130a4e34241028d15151e1c1469580f5003a30c407083770dfa2abc3c8878f0cc201c2009c527017e0bac1c888711a12081413d8c0b1a2a2a3c3828ca31a5603d456e8d1f003a30c45cc80e1022e33040728cb9155e1e7c03883eb08ce01e45a24011922602fc64780f5185e004464780f5185e244c40e8821105a3244060827d01c62a62008cb9915ba328c130801117322b746518a8d191e03d46178c311226205441080bf076607ec59e82e7138630840098a6f187a2a6c38d84ed04b1038e649891301822a6c071818f09da041e27f813681c7) (ReplayFast.packedGroup 6 0x5454d8a93002605ec547805110522a5c3c380c1037208e45cf812117d209cc1a683ad03e2087c03b86ab1736208c2708879079a0f0c3108aa5093e02444498891058a23c40cf82cd02ea027c5a1409191b201640f1815c810f2a2c51586f3151e179441a86c118721cdc39f873b010e2a3c51d8a93152e03040dc824b047204844488be9069a0eb40df408784722fa412789390326063c50e849b135e17d410f80df042d014611c88bc809b021c54682810ec62a6c06580950196021c5478a8d05021d8c00a8a9b1526028c5498a9b002a1d8c5468a9705022a3c06589f717d2021c0268a8d1536032c04382810ec630b2026c353151617942fa8a2b0d82024c10380b1035a064c0268be503b62cec48780510df20242051c06905da0b9c1b58caf117a2b1c54585e5059228ac2fa8092812b08242a1815e81272a2c3608281019627dc1a6821f00ee32bc2738b77053e1cb40cb811681231e0c3bd810e810f2a6c00a8763151a08e45f48a93010e2a6c54980150ec60d345478239105202445478787153600541a68a8d047220a45498093113e13fc102816d00dd024e5478a9706a629bc54d8a8b0bca09d41fa409180d21aac17682e701820f341e1822b1146139c048822b09ca1384546836b047205ec08d8273154a127c05140919516179401c80b30be9021e104806300de01c444f82ed151604ec537815080b72614514871880af0b242fa820b020a01dc01c40438de628ac41a86cf06a6036c5ce80f30c2e15ec378873d0c51005654d8527152e2a6c54a801500ae306c3518cf1159e010c5468cb90be226743de8015151e1b5c67d8ca5083e2a2c0f685a70d5a10f454d8a9500b623dc1ad8e0b019615e42b88c531536081400a8a8f0f0e2a4c35583c91b9e0f0c1e68a9b1c420a044fb8a8b02f60fd47608e4d152a1b4c2ea8e0b1d42087c1f282730d5e228c07b8e8f053a152c36c812b0846035a02dc05b152a2a6c00a805680b72a6c1028043151a2a3c54a80cb050227dc54585d5002a2a6c45e878703660f940c24043952a005454d8057008605ca015ce210fae20c4750802b087604aa021ca9515360054021805798ca00d2021ca9b00860d6c02b88a3043e081202bca9b152a269400a8a8f0f0e2a4c021835b104a20a447c81b30baa1df401a8067147602e45a18a69059a03745d24043951e2a5454d8043008f294401a4043952a005426e8a8f0f0e20a42ea86d90a962a2c03389a5109a1c1c0d98a3b15362a4c0218a8f002a03ea021c5af03760f4409a875d0eaa07e444f83fd02c500ae7108bfd039e252c5ca809d014d005654b8a8f1536149c00a8a9b166e010c54d8015040a09ec0658c0d1516112c59b818b152a00ac47b8983012600d2015ca9b002a08140318ec11c4234246788c1b181a328c2008cfb1a2234cc3518acf157628541c7827b01962a2c2258b3703162a542ea86d309fe382c7508e4d00e20f9454c8e8f1b7629440e98aa90d822b445e786c3058a17e42b88bef0ffe05a44ee802b0255010e546820902bd00ae2138eb0802b2a5c5478a950baa20a400d8a51087e021c54d801504122a4c44f806e802b2a6c1028a95151a2a3c00a8a8b00561e3c3c8859b07162fdc21f801a805700545458a95151e17544148a9b01a600d200ac01500372a6c01a4015952a2a3454785d51052294421f8015194a1b040d887aa802b2a6c1fe8015152a0fec0388cb71836107c00d8063151e2a3451d87070baa20a407480eb005623ec25f8661058e0b345d28a6d14d20aec31280c48057382c54a8015151a32dc60d8717151e20a438389a50ec636ec0318ec1083e006c54d83fd15260fec678852107ba1f7c67d823d0af215c413d843f0baa03a428f8a510cf6230c07583e51d1e01c451d81110a82010c1de802b167a0bb40238a9f09da205404a8b9b02b60322015c3bd0a3e2a6c5498e210dea393454a86d31c163a8460d8ad30252153c1ac84ed079a2d2c55682c704e6098c15e82a5053a170c618812b02ae1a440b4401b80c63b0460d8717196e14841ee8015151e36ec3ef8a95087e29443b189a51c9a2a3451d85d51052373c3698a9b09fe382c750878f0f2232242cd82cd174a16540f88a6d14d2202c5fc8ba7142a05842bc8bfd13ba15c400d862500e20f944678e8f1c4204ac75989c50bf1005654d802b04120fec2648a9b002a2a4c17083c900562a2c2588057157a1d8c5478035152a1754545882d1456179452886c10dfe074c26787ab18562fdc048817880572a6c01a801515162a3437783c915260b844168a9b152a08e412e401595362a4c00a8a9b15261d8c02d8a6f07920b845348a6d03b21c1c54a82390056316c2a78c03151e0d641ab814904d22a6200ac89f002902460488c0280b72a6c01a8a9305c21d8c54d8a8f0056034454d8a9303b21c1c17083f507922a5411c805a81a3316c1ac806e81932b3410d40c5812a2df205cc82904be0652058c5cf156102be1be80d8814f370c6eb89211c2a026c05840218d9e17d4302401b839e1f5c010801b02ca13da04fc5c90cb9026641a869481230314064806e80db032c06840698a4e04ea000c0011535010604f81a4807b265c30681a880171464272803c80032a4c0368279040a1a94036800b032e05ec5458069006a0264036817b001614a45458001152e)) (q (ReplayFast.packedGroup 6 0x2a6c00c804b00422a5c54d8015001e00d40048a8e801f003c00d4009951217ac57686850c1a21643438009024a0d4c36780430bea0bc453381310c89003e00a805300422a3c54b8a8d152600ac54d801907f61d8c1d6807b040a31943608835069a003c2f283530bea2a240f78a2b132a18342f5821f00ee013427284e709c220fc6008bcf168a1cb41b38903056e0a1453f83fd00be19f43a58197147a25541b98a59014a03e4552867305b62902029c01515122a34010802b0ec605ec54781ef15262a6c1fd805300d90086549802b153600643b1802100970b841a3823880432a6c025803500321d8c54d8a8f152e0d4c00a8a890bd62bb4342860d10b21a1c004812507de0d344ca86cf168605f42fa8021120a17b448483e5040a1b3435f8077043e02f44a48a670262066c3b78257050a295c33e404b953600641a68a97002a2a4c545802b07f61d8c546817b00a608ac45184e71532012c036407b850613ec1e3861c80db0ff40f9404b951e0d4c544884f00961e1c03d80c1025a049c4d788b910f2043a007ca8f0b9e003c103804c803300541918019003501a65fe81cf129602ac42e8277076e070414b8141172a18c47268e2b14de1edc699816a80332a5420c8069002a32e43dc8a8d1c162a543b18a9300560ce460d86a315122a1c61785b1111e129475081ed044a2a5c36980191c9a38845478cf118ca1b5c64580cd194a1ab46dd8691087a2b443eb8b3912962e5404e806d152a2a5c00a806900560bca036c79b0d2e1edc715805b01b23a3c08983e280332a4c015801515122a543b18a9b0c1a260c537897102f6014c54785d514a230ac25e83fb0031017602e83b680d30054544806d15162a3c2068069002a2a240368a8b010e2a647108a95151e36ec36b85551d22306c3518a87185e16c44478ca304462a5c3698e4d1972382c3b18ea1142a059c076885d04ee0edc0e082970282103a043c06d081501fe4dd87b700b501b654d8035002a32e43dc8c1b15122a1c61785b10d46223c54681ed044a2a540348a970da639347058a9300560ce42528ea11c422a3c6788c650dae033465286ad1b761a4421e87d715a216944a58b95013a019c06c83f880d32a544c1801506b901764a58b9500b9019e0898318805700ac03140618bea3002015c01500560c8a02ec1410601016e7158511172a05043978277076e070414b82b1095202bc48b4005800a2a32010c17d0041015e1fe8152800f0ecc003404b81c22a5a01eca6700b5003e0588a8e8017002c54d400d801e0032015c015185e2a245438c1b15362a4c01e8a8f0dae149c54b802b19e203345f78af31a6620a411c860b0ade213c3c385730b2613fc102804b069a0d1c082814701862a7c54c80711146015c43c817118862f3c652404b809600d2015ca97153600f45478ec10056306c3518015185e2a2454385b1111e32e42b387a3186e2a3c36b8cf1019a1ab4252818d0ce22a5c4cd8a9b007a149c7268ec11d422a4c11c814b0c1615bc42787870ae6164c02e834d068e0b9c176822b1146139c54c8e8f14f221e462187111c4204ac0d7405d802a2a6c2938e4d1d823a8454a8e0b00961b4c0b4805c805700d40308a9b1c9a08147108c1b0d4600546178a89150e16c44478cb90ace1e8c61b86d719e2033435684a5031a19c40c8881715360d344cd8527151a3a8410f84e71d1e00ac70686d318ca04ac0e6402b95360d34293821f09ce3a3c60d86a3002a30bc5448a870b62223c65c85670f4630dc06686ad094a06343388dcf152636ec015406198361a8c00a8c2f15122a1c2d8888f1972159c3d18c370dae33c406686ad094a06343388a9b0a4e39347508a951c161b4c0b4805d18361a8c00a8c2f15122a1c2d8888f1972159c3d18c370dae33c406686ad094a0634338816910622a6c2938e4d1b9e31943cd80610135017654c8e910aaa3884095404b9512182c2b985930bd6213c3438067152a06d43c3814b0472069a01ec01b153608140348a9b069a005454d8a8f152e1d8c01e805d151601a41a985e50bea1b0441a8a2b043e01dc02684e7053e1cb42e78a7f0316012a02ec015151a2a3c54b876302f62a6c01e804b95362a345f380c303a100f61a988b1151229bc02e804b109e1e1c07e890300ea01dc01e4069802a2a2430689970d062a544c1813f15360054085402b8fae00ac06a8086802b2a6c00a8034809b01dc5bb4039843e01dc2738038802b1d8c00a8a9b18361a8c549804d147601a454d806d040901a668484ff04f60814031807107f60f941fe8ec1018e3a3c5f48b971516329462984010e0e2d440f882f50396223c55d8e4d00d2048440a8dbb094a0d340848a9f152e2a3c6788dcf0fbe01dc104807f099a02d467d8cb706a205840aa836706c60d7c20f85a317e608ec7068e37047a30c43f2811f0ae20dbc01540879b86375c01580ed06fa0794056406d809a28ec3b1801515362a4c547823917d2021c03682390ec62a6c6294087951617940438a9717d20d4c0ac83f4810f2e7c1a68b9700ee09342fa406d951e021c0268a3b0ec6005454d8a9310521c1c3c3884d03722e7c034834d075a01b40658b3d05da2a5c060807706a207c4033887914d20b14448814301ba03ac1b3819d00dd021e0268a3b0ec6005454d8281010e0a040268a3b0ec6) (ReplayFast.packedGroup 6 0x2cf445888b5115e08d4315839d01be0d6c3c68bdb058a011c1ba400f80022a3454580bf00c62a6c54a800e802b00045458ca315ba2e6465b85211a122a6c0318ea100e62a3437380bf152e388400a8c310642053421e8579001e2a5470586d3167200244588e4d152636ec00c8a9b017e0024315835b00022a2c5468015152e018c0078205151209ec63c801680332a64748855501da2174678827701de017200bc0010279005654d8035153613fc1028001151a02fc5458063001e2a5454b800d14561b0407f800995162a6c0008a8d00c628ec004400f94762fa4004400d9536018c0008a8d14762a2c458800880170fec544803b04c20eec5a58081004609bc073400980e20f945cb8a98800b2a6c1fa8a97153600d4002801515122a6c2cb899b0016003c54a843f00120bfc2f382050a4e005c2a64009953600545448005151e149c0068dcf0012081460d86a3150e30bc2d8888f157612940078dbb0fbe2a5452885d50da6382c0058a3b1336165c27f8d091d42005c2a680970bc2179c15a8cb7045e221c12387b9084622c42cd87e51c9a0b2c35c81fd01321eac652883d1052219c0d582d91a6609c409b816913763a3c2d287b701da388402d401795120b04067400d802a2a24002859713362a4c54d800900162a3c007800d0a9a178404b83391b762a5452885d50da6382c51d8a87185e3a8460d82b5196e08bc3dc8017026626841f7842d0c1a32947268e2107ca3a3c1618d090da21a8c2d8888f157612943ef8a1515a213dc27c81690f2a089c4a586970bfe2e5404e805a802f2a5416284cf0222221461588fd0bf60ff41fd8a3d04c9003e0058005001200545448a9b00322a6c0058005002a2a2454982e1001e2a4c17083ad15360d3400580151512266c002859709fe1c1c38487030e1608e400b82050a4e051c0098037074a014403884e10a9a0f0418f8a050bce122405b808e801f006c00b860d001d006e54d852715360d34002801515120814082800b1336165c27f821f01ca0ff427284e1001a15342f085e7012e2a4c54d801515120024002800d09fe081403883fb05c20eb41a68a3b0b2e28f415a834717d20e94117824704921e4c1e08329063e0cb416281610c0625c450280bb061e023403a8b3b056e116412281a280330064383870304d608e430382050a4e02a416081988033149c1fe83fb1512081451d899b0b2e28f45f48c4d11ba2244160854d0342025c136400b802a2a244cd80050b2e2a3c54d800909fe306c3518a87185e16c44478abb1a1212947508a931516328c51586e70de620d420d88671b761bfc5d18205029a1f7c3888ad10a4e006c54982e11516001454786c10de620d451587290eca2a6c0048015151208145d186ff0bca28ec4cd859709fe002c54a8a51099e00640508b750bda17841c084d90c0e153455a85f510c22f3450e83e5084e232439689ed0e9201ac530821c8037373c00d8a9b000a149c54586f3040a28ec27f834d0206002a00dca951c1600640508c6f0d862dd42f083811a66181c2a68ab50e8205bc5e685a507ca05542138e211d1e2a8c758806880332a545288a8b106a17940a2811111fa05dc47d88f900c1002e54d8005002a2a3c549800b002f08e42938346801f0fbc006c8530a4e081413f88bd019d002e54586c10de620d451587290eca00640e98a89132a18340388b5307ca28e439e8739011617bc5208a47179d001600d8a97001e00245468a9b002a2a24102827912c2025c5478829000a2a5420385d514a20aa4546800f001a2a6c2938a8f000a2a543698e0b152608e4004820504f225847108c1b0d4600545448a87185e16c44478abb094a32e43dc81bd087a36ec5688b39012e101c7268ea103ce05ec0f68139093a098c0b78ca508721f5c4a58b95013a019c06c8e2b051a2a340bd820502ba13fc13c82190a4e1f5425883fb01e100160078a8f10522a6c0048205151a09e44b080970a4e08e43ea80151512182c0ae84ff152601c41a683ad03fe051c0028815116e153401c805902f6075c0f084af086e10940f48055023500160068a9b0a4e2a4c0078239068e0bb4004820504660b2427f814709c20d340058c1b0d4600545448a87185e16c444784a515762a3465c87b9151e06f41d688ff031a0b9c59e83e51d1e01c413c8e211c9a05740228a8b194a05ec0f68439000a12740e4866506562cec620801702fe0192002c205151a057427f827904320114545817b027202146e78a89047207fc3058ea11c1a00140b484af188208a41a1881101da36ec45b807e801f2a3c54d8009040a2a3413c815d09fe0864293800f06b20d5c56385e907f9003654b800d00350066526803c801b2a6c2938a9b00120814546827912c2025c0ae84ff043200545448995151e2a4c4588019105208e453789a50ff62a540728071075a0114545817b00420bb400680590a9a2044620804100c900865468a6f040a26940388045151605ec3fd83fb151218344ca88b104f2258404b8233000a0b244bf8c41038e0bd4387870d1022240c4498775110225240978027186619ca00cc205022a003e00c8a9514a209e410284ff026e030c03883fb001d006613c820509fe0f94038834d07fa0fec072800f947a27dc45e80a9151607d451586c1179e15f408e400995360fd43b18a930056))) (q (q (ReplayFast.packedGroup 4 0x5605f8a930766001c17080090076175454481ff00022a3454d820501122a64528807100de01f400a8a9305a6122c187830b056e124c0244015847e23dc5448a51002a00a44bb8965144613aa00ac8f715122944535896712f2299c04184bd0e86162c4a282e30115003e54b8a9b000e00240008a8d152a02fc006cc8104c2094c629820500162a4a003c009153600341ab835916960d3454a8a9700022a3400387071476098405f8aad002e2a2445788b50b2e21145fb8af103f217540238030801b000405f862b000e2a5c00482611536003400a8a95001e005e546870714760814634825b151209fc2cb8845133631340da8b810e66070c44989331036201c5dd81f9008e1ed2007c009030e060c00680bf1536003a00ac001000e02fc31583af17360054004801e802b2a6c0048183030e02fc007c123152500360038001151a1c1c05f862b1476053c54d800904c231a45378a8d147603d2003ca9b00022a3400480bf18a608145d7895b1512022454884ed058218ac54b84ed15122a3451d899b0e6603d41fd8a9312f2001a004ca9b040a00045458009151a1d7c37980bf1476160c63c81d30069002654d83e515362a4c1d98009167a2a5c0078001151a02fc54c80250019003e0008a8d15161bcc51d801513922a6c05f800f0012) (ReplayFast.packedGroup 3 0x2c47f82348017002c54a8bff15360f9454b8a9900162a5454d800d14de003c0038009017e2a4c1d982e100f20fd41d28a89002a061c017831d00520c3c4b281d4801702fc0038a9b19020ebc0008a8d09fe0814133810105be2a5c0048a9300160fd401688b100122a6c54980130076001c05f8001151a00346408a6f00e2099c01f849301760464199400f80022a3454d8007001200344298a89009e0984634818303d62a4a006c0091536003413080bf040a2a4416c8106801b003c54b8a9b0012098405f820518a6256c0088a9104aa0b6413f8017017e00045468a9b00122a5c0068006802f02fc54d8a930246)) (q (ReplayFast.packedGroup 1 0x1c54d800d00160d6c1a6835906ae2d2c5568205152a2a4c1d98a8d07ea00cc170839d0f1a096c544860b00ae0c7400e830f0c9a0752005c007017e) (ReplayFast.packedGroup 0 0xca8f000a1d8c54d83e51532000405f800904c2))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1, ReplayFast.get4 done.1 0] = [0x4084000009000000000002000000000000084084000000890000000000000, 0x4084000009000000000002000000000000088084000000890000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4084000009000000000002000000000000084084000000890000000000000, 0x4084000009000000000002000000000000088084000000890000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 1
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000009000000000002000000000000084084000000890000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4084000009000000000002000000000000084084000000890000000000000 (by simp)
  refine peel_all [52, 55, 59, 86, 91, 98, 103, 157, 204, 207, 230, 235, 242] 0x4084000009000000000002000000000000084084000000890000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000009000000000002000000000000088084000000890000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4084000009000000000002000000000000088084000000890000000000000 (by simp)
  refine peel_all [52, 55, 59, 86, 91, 99, 103, 157, 204, 207, 230, 235, 242] 0x4084000009000000000002000000000000088084000000890000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])

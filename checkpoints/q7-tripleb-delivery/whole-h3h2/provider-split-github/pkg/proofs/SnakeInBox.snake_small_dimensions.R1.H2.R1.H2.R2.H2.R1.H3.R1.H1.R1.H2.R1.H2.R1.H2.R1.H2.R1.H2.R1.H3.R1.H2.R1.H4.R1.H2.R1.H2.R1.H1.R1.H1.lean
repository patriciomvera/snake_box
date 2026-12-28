import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe45c1380)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b817) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xf25dd256)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbc5712e0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x126e46274)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x106e06262)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xea5cd252)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb355f2bc)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x20220438841) (leaf 0x11f637270)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2dc4f897)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x111e1c436)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc3d802fe)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcf597242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c7250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xdcdb2362)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ba3344e88d)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1348b8)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5a034)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13c848)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2b45288d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c416)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee5d53a8)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10a175) (leaf 0x114e2226a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12f82e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xc758730c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3a473867)) (.fork (leaf 0x16625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe65c5250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c678c7)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13783e)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10de14426)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x128e4a276)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x108e0a264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12a8a4)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12163b272)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11f88e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x130e5a27a)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd159b244)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x14227c1081f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x105603262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x129822)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1388c0)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3345686d)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12689c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de33c5788f)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x73066)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11e88c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x12ce52278)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf05d9256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x125643274)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2ec568ab)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13683c)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xff5f725e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x120890)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3a4738a7)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15229c52889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x101dfc260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1288a0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da394668c5)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11862926c)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239454869)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdb5af24a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10d613424)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x13b8c6)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x10216d) (leaf 0x132834)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x17e2844f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xeb5cf252)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xb4561234)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x139842)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x1762744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x14227c4e89b)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1358ba)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc4d82302)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x12fe5827a)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122894)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x131832)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111f7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe7dc8250)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728e3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x104a07) (leaf 0x11c63126e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17e2bc4f88f)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619268)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf75e725a)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc157b2f4)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12b826)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13a8c4)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11562326a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfedf625e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xc8589310)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13625c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744681d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe6dc6250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c678cb)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x11a62d26e)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b1360)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615428)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbf57723a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x129e4c276)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a815) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10960b414)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1be2fc4f897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xed5d3254)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xb6565234)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12781e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da394568a5)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11462126a)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfc5f13e0)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13e84c)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105e04406)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe95cb252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba3544e895)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11161b434)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x79072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f23c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x12de54278)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd95ab248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10c611266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023f478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba56d236)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xffdf83ee)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xca58d240)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x16228448889) (leaf 0x134e6227c)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3a4738c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x128820)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1ba354668c5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12589a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x10416f) (leaf 0x10d613266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12c828)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13b846)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x123816)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x107607262)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xeadce252)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x11a804)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x20220430841) (leaf 0x11fe38270)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb836e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee35c5b897)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13583a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x12f65727a)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x16626c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122814)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722c454889) (leaf 0x153876))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e003fe)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe75c738c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x102a03) (leaf 0x11be3026e)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3345688d)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10fe18268)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13c8c8)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10a60d264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13a844)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c578a7)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x114e22442)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfe5f525e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xc7d8830e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c63867)) (.fork (leaf 0x1a625449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a453889) (leaf 0x152874))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5388)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1a233c668cb)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1378be)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdc5b124a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10e615266)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1422744c821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11d88a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x12964b276)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd55a3246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10960b264)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1121fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xecdd2254)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d81b) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba372)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc658523e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13165b27a)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd1d9c244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1298a2)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdedb624c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17a2d44e895)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf8dea25a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc2d7e23c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x12d653278)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x133836)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc78881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb9d6c236)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x125643484)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe3dc024e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2ec578ab)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1368bc)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a473867)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121892)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe5dc4250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdbdb024a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x10de14266)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbdd742e6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128649276)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc558a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1328b4)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x10f1fb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a824)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4d62234)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1398c2)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62744d88b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c4f89b)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x11361f26a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f80e)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd0d9a244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1422741081d)) (.fork (leaf 0x1d22e454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1318b2)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe7dc838e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x138840)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12681c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be33c4f88f)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e80c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12c651278)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12b8a6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x15226444809) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc568ab)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x115623444)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfedf63ea)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x120810)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c71867)) (.fork (leaf 0x16625c49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429843) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc638a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x11ae2e26e)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdcdb224a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x17a2b44e88d)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134838)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd5da4346)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xea1942a845)) (.fork (leaf 0x17a2b45588d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c264)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xeddd4254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12789e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3945a8a5)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x102175) (leaf 0x114621440)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf225c)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc758723e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd259d338)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x106605262)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe9dcc252)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x11ee36270)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3545a895)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x111e1c268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13d84a)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x13623445883) (leaf 0x126645274)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcad8e240)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a228c42f11a9103e0f1840e889f043c16e444d8afa160c113444b8bb61112224c6170c3a23a2223c6e313121b9a222c6f30dda0b3a221c8d3029204940b7442d87aa1bcc360441d892e232a209c37d0699089e3ad8412844b0894113829c882b09a439d84138ebe0b3a208c49b1195103e0ee829c881b15844b9855a881710bc21588cb017e102606c840781b60b22202c87f06a9100e1c0834c88031c3c38882b287ff0d341fec221043e0a72134c8d50e6e09a439d43fb9a7a35321bfc37f17610fe61bf8bae87ef0dfc5d643f586fe2eaa1f9c37f17510cfe19f8ace87e30cfc56643ef867e2b2a1edc33f15910f2619f8ac6868f0d1c56043c5868e2afa1e1c34715790f061a38aba877f0d1c55c435d86ba2a921dec35d15450eee1ae8aa087730d7454f43b786ba2a721dac00b15290ece1b58a3c87630dac51d43af86d628e21d6c36b146d0eae0778a1a86c70d8c50543a986c628221b3c36713f90e2e1b389fa868b27b41c5834513bd0e9e1c589da8223231c0884071918e01c21d2c799131a1e721d1c8cd00da0e8615580ca873f075c18a439d8ac225642af439989ee157a1cbc56509ce14ea1cac2f508461c5c20b4391819e23321c7cbc30cf62f121bfcba500022e9a1b4caa709de2aa21b0c5cb0b9a173c2e882cf0e0e1c24474435d95320bec54d4347956a140c55b434395a22b4c1a0c521119d0cfe56182ff1589028623580a111a5031e5428a8314ae245c52c40c594da0314537400b801629fc5368a6f064a002c1a4836b14fe031c5168a3d149e002c1b580ef14fe031c5408a6514ce295c52c8a4b14760e3c51543259482245452140c794de29b451189091449002e1c880c706d628fc1a48a3106d228841b18a1106820cfc1a1834706ba0c940058d4b1a922682005c00b135d0c9619289bc86bb0d744e34347868e27521a1c34313c90cfe19f89f486830d8450140c786d60d24077836306ce294c52a8a41148628f45168a2f1446289450e8a0b13fa031c1a2834113ba277c4ec89cd01ea272a063c9ed13ce27a4063837e87230dac1a480ef14d229ac52b8a59071a293c51e8a2f071f286c509890314290e3652c8a5714822444521438b8716272416a89ca87170d044e6437f894e23321b5ca3305fa28d21a4c0ef06d2287a077c36b06fe0d241a2834113de27c44f489dd13be27644e680ef13950dfe1b389fe86d70d8c506436986d20d9c1b08a0086d30d8c507436793ee000c4fc4363940a0bd45034361867e0d244f9433f86860cfc4f14343868e0d0c4e9434786ba0d1c4e2435d86ba0d846a48d47133d0d8600589ac86bb0c944dd4349867e0d144f0433f86860cfc4e84343868e0d0c4e14347868e0d246a38d4513390d2600589aa868f0c944dc4345867e0d044e7433f86860cfc4e0434386860d146a28d4313350d1600589a886870c944db4341867e26fc1a083431a8234fc4cb4343801626921a0c32513650cfe19f83411a8635044cc43418016269a19fc9b5064b231c4d8400b9186268a004c009129a002a191c0091296002a190c0091292002a182c009128e002a181c009128a002a003c0091256002a002c00511f2001a17fc00511ee001a17ec00511ea001a001c00511e6001a000c00111e2000a17dc00111de000a17ac00111da000a16ac00111d6000a167c8c9118a2392164c8c71186238a159c8c51192238214ec8c3118e237a14dc00b1182002214cc00b117e002214bc00b117a002214ac00b11760022149c8b700150a2e459800a85132274005427d9136002a13dc7d3001509be347800684db1a34003426b8d16001a134c687000d099e342800684af1a0c00342518d02001a122c67f000d090e33e800684831944001423f8c9e000a11dc64d000508e63258002846f18fc00542358a2e001a119c515000d08c62898006845f1444003422d8a1e001a115c50d000d08a628580068433142400342178a0e001a10ac505000d084e26c80028423135c001420f89aa000a106c4d30005082e22a800683f7114c00341e188a2001a0eac44f000d07462268006839f112c00341c78892001a0dec447000d06ee22280068373110c00341b5882a000a0d8c413000506b620880028357103c00141a98812000a0d3c4070005069620280028347100400341a187fe001a0c6c3fd000d057e1fd800682b30fe4003413d87ee001a09ac3f5000d04761f98006822f0fc4003411587de001a080c3c5000503fe1e1800281ef0f0400140f5877e000a077c3bd000503b600383bb000903ae00383b90009039e00383b70009030600383b5000902f600383b3000902e600383b1000902d600183af000102be00183a9000102b600183a70001028e00183a50001020600483a3001501fe00483a1001501f6004839f001501ee004839d001501e61cb800880ef0e440044075871e0022034c38d001101761c5800880b706b400040598356000202ac1a90001014e0d3800080a30694004404d83460022025c1150009012603d8004808b0154000403b80a6000201bc04d000900a60258004804f0124002402580520002011c027000100860128000803f008c000401d8042000200dc01f000100660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd741d883ab001603bc1a4836b152a2a0c54b8a41071a030c5218a41150a2a0c5098a150152120446540c3943628bc0628a4314822a145418a23144a030c24f88cc818b28f45158a3b14a229940628a7a87570eac52583b5018e29821d8c3b5018e0ec45328a7d00162a5a383c34315b91bfe56f8aee877b0d0c56d4363877a1bfc1d78a7d06c60ec453346ff95260ebc53b8a6d14de2a44542891915050ebe1b18a6314c20e341b3c345148d0d8e1a283ab14990d161d786ff0e0e0d8c1b386fd06891c1e3678a188dff1aac51446fd93ce0fb44f44007972e001c5cc46fb97a200145e946f997be1a845f046f78dee233464c82af192d1bde64b87cf19311b5636a88d719da214c67546d599d60c7c676436591ba34341b28d0a8da334b41918d2e876734d40048d3687630eac52883b30d560d2451643ab87621b4436783aa8da31aac51546cf9426234450a8450871f2f141c788d9039a2f0a35dc4ed0b491abe280862b0b891aae51184411449132e5418a8509a2132c16746a987ae1ec42a046a785fa0b22352c1c303ce06ba347c6650e7d1a361e8853c8d1713dc2ae425791ae095c12187ee8d13198436246878d7e1b141ea8243059d1a161b283568cff173c2e6844483b700040ed867e8d071bf447446818dbe1ba41f08677059e1be447446778dee19da33fc1b7035d19f62d588d08cf713b42d5430199ae0c0466c46778df60b3a335c55b042e068c1674659919a071c0fd84b28bbb177c2ee85068bc71cd446a45a38b46234210bc557042e156a2efc5df0bc6111232ac63509f6155a326cc6718d21dbc46a439f91b60cbc1cf436586ca193446b435386a62372328c1cb05b914de29b88ce8c9f085411585588c9b21f4468464b919a12d4320864989820b3a24cc4991195191e17582ed05911916046808f0539190e382870b059d190646684b5037612c231fc73711a918e63f888d68c63133426788e88c4b20c4416882b105e0b3c26384c911d1188e66b883319b11886113825b0b731db43b882ce8b171e7c4b487a0863f0c7c46d458591b60c4c49b831081332334035809901a1160646c81c105d61436172891b05bd12e63df87c711d1034e2c2858b11d101be34c82b28063140446c402f8eca1d8c167402d8446087422e84d880532c1c58d40218f921e8a00fc661059d007606988cc803701bc467802f005a232c01480310006007c010801b003a0b542c1850d098a12e427388d08973233c2c188cb0a1a16e42c088cf0b06232c28687b1119a035434a86bf088a12e421288d08973232c24881bb09711866469851d0c0d160646588cf0a1a1ec42c185b91196142c2c088d28c17236c19785b08c071cfc46a45fd90d216d22ebc67910ca126a2eac8db066216c22dcc8cb0f62232c34a845d0d7e125425f84448b031a5424b84690b0105c60b888d2860f0c1c47345b79046262441344e389c6136a2dac30f11b516c618788da8b1333ec1828cfc8b0f24940b8450b919a064406a44a3838e128a26cc6950f3d134e66b8cd9107220ec16740c9919a067406a406f919e007c010858300de233c01688cb005e00c400182d50a1a232c06488d089130b3c22ac6610e7d054631a86390721033e4668905019d03263d88425091101be010801f119e01bc28588da80df00b401888cf11961ec426c802d1196233c037861b11a101be00e801b003e00b40188029005e233c064845500de232c3d884d302a2000c16a84b889b3233426c861b11a1160e28588da888301bc22088cc89bf30e462744b99196124c2318639097223520a8c8d3119624140a888cd09be05c2282cca306063292241cd170905134e0168031092e233a25cc4c50a0a122c15984fb041e171a242c48b056503262c187cf01910c861908d2089070c8468f4241905a20ac47440c9919e007c01080c90a16236a064c5830c6a00c401688cb0b061104064858709060b54001802f090a090446581cf08ba1252120c48911a1084612082108913107c2694485890a12242c48955097105360a688d10b4317342e34487883e2342241c483090e12da2cfc8cf0a6e08ac29a422f845e233a2c4c485091212da29fc53f119d116622c8416845f08cc11785328b0f160c01688cb0062233c3d884d90c3623422c1c9071199160624a86bf039e11122bfc59509b5148644585208afb147431285670abd154e2b3856b11d1152e66b82ef19b1151e435830e8a871ba44ac86e68a831af44c586ba8643346c1908d1c88ab115446545138a26233229fc215042e14ca288c8cd07d61442290c5010b79145e27f88d88a2b1bc442586be8a2712c44b284b28a232334317845b0961136626c88ca89e7234c0a1816e88ab1ec4279861308a9143e3e4879a8a1b186c468450b90b20c420f0c1e1045a0b3a284c55712ee1562282c8cb092213140f0822d088a1412283c6ef0de223a2282c2cf0cc21aea279c8d3119605cc1c884df8c46136624989650921135e33d88d889ab07ec16744d3919e131427084e705660b3c34c86550d791316467853512ee14ca108c211056512ae33986de894709bc167449b8dc2262c36f44979196184c22a448f82e6234a20ac41511a905be0b788d2891b0b8449982e286a30d4446e448b8d2611ae32d86bc88ab232c3d88469092507660ec81d30539114e16784450cda) (ReplayFast.packedGroup 6 0x201e6698cde900b32dc66347ff996e33123fccc870d051fde6328c788feb318c63c47f398ca31da3f8cc6318ed1fbe61c8c508fd7304461347e99826309a3f3cc1318511f961fa8bfc86ff2dd41bf47e396ee0dfa3efcb4d16bd1f665a58b5e8faf2d345b047d596462cda005c00b16250fc653983b6868b0fc41a28a4887e3291452f43b39a4a0eca1e2cd2307650ef66928d288753348c6944325864a2bf2005c32500162bfa1b1c3a915d10c963ea83bd07e20f14192836315611f561d48aec8fa70ea457543b39a4e0eca190cd1906410d9668483648fa3341c1b247359a0a1cd22c4cce90b111bde67385888d1f33943474683992a1a0a1fccc9307f1141664885050dee3272282c50519511f3e62a87cb98821f0e61787b598321c2e60186fb871e2fba1facbc107e90fbe5df83ee87b72ef41ed46f997720f0a1c7c0070df21bec5db838f178d1bee37d8bd48df31be45f1437f970e0dfa1e0cb8507810ee65c183b887e72dfc1d640078f660fcc0038b7d0e162e32003c00717351ece5b387a996a61bf659e86d596521b4658c86cf960a0f2657983bf86862b8a1dbca89074d0d0e355834307920efc5558a87076d0d0e1a18ad48d5729c4352ca4514b50e2e4ec838a87f7275c1c543b387f60ecc3688d3287670ecc69d43fb87f61a943688d308d4b0ecc69c45898b1233e436a8cf08b131624680468f8d1e33dc36a8cee8d1f162467f46838d061bdc65046838a0a32b21fcc3f90dee327a1fcc50519550fde1fb86f719350fde2828ca687eb0fd41fb838f179d0fde37d8bdc87eb1be45f543ef87de0fd41c78bcc87eb1bec5ed43ef8df22fa21edc3db07de0e3c5e543ef8df62f621edc6f917cd0f0e1e183db071e2f221edc6fb17ad0f0e37c8be486ff0dfc1e1870b17290f0e0038ba287830fe41e0870b17250f060038ba087730fdc1dc870b17210ee60038b9e875b0fd41d6870b171d0eb60038b9c87530ea41f78325155e0f0a1d4c34315b10e9e1d383db07820ee455643a786862b5a1c5c3ad0d561b3c1d4838b074e1bf2278c4f111a11a06679833319e90abe3e782af119919de2e585cf0ba21734340866f059e0f8437186770d050ffe46e837b07fd042646e838107fd03e617d811b021203e2344cc6718d21934344465380021a7433a86528d1b23543b3868e8d171594345463391b20dec319463180021a92312c8cf0ad21a32271c2fb09c51166415882d0c6218920d7c001036e06ba08cc2fb0232042c07c441385ea11620a6c14302990e5e1cb88ce844723741118402861f104c46e4261861e236a12fc25f126609823d3c47d0b2e0e523cec263120e097224ac8cb092a257420845ad8f32259c3d045ab91a216b44af85aa86af0d5c46e40cf819e00721aac35511b91dfe1a688dc8ef70d5c46e42dd85ba23622d4c5a911a1169e2d388d08eef16b4468453d8a7a233a3bac0010ca50c16182886e8edf1fcc46b476590422362348c0050d211d8e40f88d88927124c46544918922232a3b0c495119517fe2ff88d288af0bf422b473d8e7a235239cc73911a90446281811080e311040384755800206ba39dc73b11a90b3616688d68e670bec07c451985fe146202bc2f500ad02de05b88ca8c0f0b5401542d385a6235a168c2d111ad0b9617288d885c70b8c46c42e185c22362027c003009d0c4e18988da86230c4446d44db85f6136a18ac31511b518163fb88d68a7314e446745338a66233a29dc53b119d14d629a88ce8c030c8c45845a58c0a234a25dc5a511a112de3f788d6819b033446640cb819623321a7c34f11b905d60ba88d282ef05dc469417382e6234a25ac4b71199105e17a8416896712ec46644b1896223321ecc4b311990eee30388d2873712d446642f78c02234a004c00907350bc617882f711cd0d9e1ec88ce864b0eec1928a8d151e2a1454180c70e660c9454680c715062a1454784c3119a29bc5398a5d06ce29040508a428e67232c07088cd14da29cc52e8367075f290423d8a42864b1ccc1d78a6f14da0c941d78a6d0ec21ccc3aa836714be29141d686ab0d9e0ea41c586fd074e275c47e89d88ec30ebc53687331196296452e875506cd0c9652b8a5d064a0d9a3aaca410116290a3a9c19102f100be633802f18d102760f381eb0539025e04e809705391d46465860f085610723a7cb010ada2c0a3a6c7c90d2a1b9a39fc0090735034606888cc878f0b5434b83e9078d0e662b28398842f103410b8569059d1cde18988da8dfb1bf44f543af875e29da1b2c3651a211cd61b28d0e8e670ebc53c46cf8d9e285a355c6ab144d1cc646884290e5f23442e785a8840f30541038c168e4b2d3c2e98b508e3723442e684e70b591c4e633876118d11c2e5c5819b17111c1e5ad8b4f12522d4237fcc150dea305a344c76911d118f630685fe8667219c19988d88c67072c172449f821e0b8a240c331061d10be2228689059d0ed604f8178861f0c4c49a830e87631d743ac88e887571c4c05fc41311b902ee215842f119602fc47d80ba871b0f3c35e419b8c66234c0cd863d11990dae0a5814905390d7621f84b0869314042ab42df85be23621a3c2d5078d0cfe46885ad12de16a2077c4e50b49035627c85cd0b81031638b87150565030e4668391120e0352054c79b13221e5a005c6ff0e0e0cfc1a383631566))) (q (ReplayFast.packedGroup 6 0x26ee3e488cc9373235c33186c504da12da0d3c1a701ea0aca4dbc09301221e624adc47108ea0aca4a3c94711a905063d58140896b12d408b84b09183232c26083d31182256c3b048e588662392460c8c1119512ce46684bf086612ca4dac42b0c7d26ce13582670e7126c646682cf07c2192a01cc8cd097e10cc25a401b803600e430349af86620c5a209c4390825214e46885cd09d619f218fc853063d26b6467885109da131218fc31f11ad26ae35f82670d7908b625d822d0b51238e468861b11c507160e28754935306840af8490934f19d415949a58aca13dc2ac435986e60d6c1ac493b837224ea4d1c195119926862b284f50ac1267e2b284f50739251622289448fef30d46268c5f0fed267622282cf0cc61b1249bc4f5126d25064a086c493370ccc37149998de621624cbc8cf0aca139c1cb89530a79264e18c88e6922b234c0c7891493171594167496b99a2204447c81cf99b633742a58cc9199906e60e781b907b10bb646c810705da12322eccb4f0bb22d4230bc8d10b9e10a41d345cb91a2185c2e585aa874f23442d3896b0b510d1621c85bc818f0d1406383a685870b0c17143fb925e23421c5c3fb06ce0e2a4c4cbf51811261e66b884519b12616633827918d1250e1c281cb04b2250c132497f997a33324bdc8cd00da032a480c3490a0224022dccb27165d082e63385b918d1074610581d10e7525e630181d50c7d25de0e482dc92eb196c3ba41418cd2231209fc13f02820a724b9c9490312123a4b7c6e3130e1b924b3c3e10dc521661ea88590d81257627082b2925b23442e6892c8ae72c042b98b02929b2364665854b100e333c66d88f88f77322c3dd8c8c92972ecc3348bb4929305f40bd88e6920304742af47f78fee1f0c3fc8c830ffe0fe4480491f8b96247a495c92b11b1251e33086c504d6180a4a2c2cf085e19844a0c9530d8524f61f588cc9277196439d49378aca15842ac83410a8d24c62758831096d22662e68898925f13b4467467b919e05fc33d88d0816f114421580b6925b23440bf867d09ce233a495c1c90a19248649088cc86770cec0044925859e089c336875692430654065491f8ba223a248dcc5f18e524666398c82922f234c0ca8915823e05ba488c32f0629242e0c884f29213111416789078cda1ba2482c53502b214ea481c96b0a6d24064038cb511f223f666088fb999e336a47cc6f70d1e0c8439a83a909060f1247bc3d5119d23d609a81a107b105360a188c912c60532479c5cf059d23c628d851f056523be5978b42904f209c46d46878de602e405e854307c61b8c4358315119e216434346c18d7e260c36048ed8846105a475c8db066222d2472c5cf0b851d062148740842b08542d548e389ce12ea470c8cd0f9a233421f83eb0961237e1ea86bf034614da464c4f50b9a1712463c667118b1af40af86c48913235420a822708521222460c3d30982126245fc227059e198439e48bd91aa199c43d863e916322c446d48bb87ae214435e48b991961ee41eb88b7919610ac30d8492916b236c08f85b09167234c0bd818702e522c608f83390b61053627a814c915f0b3c1368267096d21fe43f88d4915b235421487b6915712ec0e8867c9153183430c48a7831a14ca452c2b310fa0d1a44fc147028a1f3a44ec5c50b8613d42198444913713ac42284b6913313e42e248978c1a225628e860891270ccc19786de9123199425b40f181e603c447344bd886612fc25e488f90ca0d22442c3cd068d21f62948527056521c61528089050919ae320839b034220aa2dbc5b711b1091636f86e3048a19aa437c5250a460aca436c3cf068d21a646a842310f61eda3b7c8d710f6199c3b744e38a46138a3dbc8d50cce1eda431c8cb084e12fc20e45a189f21682430c2cf088a19bc374485f8fb61f74159465d8cba1dd2423c8d5085216a4105873a9083047c467860d06820eea41ec31d104d20ce21985cf105b171c4ba85c28ca7196c32948298fb620a2415c82f10620b3a414c65f0ca5209e1888921062920960e48754904723741c0877f1043051c0a2829c8a1b143446c481f80660484303481588de105a3ddc7bb11a91f3e0f681ef05391f2e33987748f8731d462d8c3d188d1ede46a87ab0c7d1ed6469851d0c1a16921bbc31d073d0ba646c82e906ee0b923d9c8d9070a043416e43f79962323c1fb47a998d631f2385cc4318b91bf66218c568df7306c6184007800e301237ccbf118091b565f88c0a87e70fcc37c46d196aa2da2367cb5516dd0efe1df8b3e8d572cac59f46a596562d1231ecae515f50d0e1a18af48b132b9457a457f87861f3c63643c387861f2c62c43c387861f0c62243c3875a1ed461943ad871e1c2c60e438f800e1bec6034007871e0eb41e1800717750e3e1c78bf2875b0fc41d687b317010fc61f887a916d50fc61e486fd16ad0f261df86d516810efe1df86d116590efe1df86cf16390efe1c983c916110e4e1a183bf15ed0d0e1db834315cd0e2608f88d3024618f4467402b801e003416a804303b200aa191c5270fba0bec27e84e50afd0ac630e83230f6e215c43c88b080e70ac40394061871201821b7c39306dd0d161a283f0874f0d1453983a70d562a2a1dbc345076e1a9453a43658b120d923e8c5890fa11bde37b87d090233354670480d99a63382404ccd519bd) (q (ReplayFast.packedGroup 6 0x1c4c62986fc900b233c2b284e90a751ffe0fd84908933126446547df8c6a0d2224cc427097e12620bbc8d302e2244c0bb47d78fbe1f5c5a78b51168e24a459d47f98ff22012341c68310090f6e34187fe87730ee41ed49eb864a2c42402c9eb100929ce4f58cc287eb14146358c8087df0fbc4a583f517fd28a61f78bfa93db0fbc5fc45058a0a27b21fccc8507f115d646a820b0af215d4344445f8116117c466447b811611ec466461f919e187c4684479811611e446648af91a2235c46784ed10aa22ac29d867d034608c4457446d8f9e11b20a6c5930299211e42388d089bb137446844758a3e11d20bfc17f07f614ea2f2c0bd0bc921ae435831492eb1a4c4ba4a0b9152234a40ac59708462052329c7150ca5207e0f1881e907b236c0ef883c893f23641be849e86db21fc1b643c7879e0f1a461c30b14151ce651488d288371ce446a421b8b22106c218841683b7086c0e481da90531c54414437786ee236a2f8c593068217c40b7405f88a2230c02f463d8fa618f2031c8cd00c6034238ec5910e3929c60cd8191139d29ae466801d12260332534c3d30d85299e27084ba94cb0cd44a4446d8d421eac3cf40938f3e162c247846d0126232a531c8db081e298618e831094bf320c1fc4a5d87d6155a3bbc5690ab9137626e85cd0eed28de4688a3709751c76211871c94b70a9c14240a1812a026c14e408b8116028446548bb8cce22ea47fc8cd01a223fc00e4a558ff21ffa529c62311b129463d688d4949f31bc526c9ed18fe1412069cb0101a62c0a525c8cb083a253c24c498b8ad2262a524c233059d260652287990f5a23522ffca45074a1eac46a42f785ee26042ff491998be24641fc4a478a96134c46c4939982a1bd460b47a9982a24e460b43f78f520fda522c71911a928fe05488d480df1a6c0374a3d91ba0d3c49f835494771f24371c3eb0dc5241e3e08906896323343e484b08b87170c4b885c090ff21fc46849a7934e11b452180c714de29b4261808714ae0eda4d3c8cb14b2022c52189a69473118c20f85910e3928de4be85a2946b2cec3928b4316b1275e46783d713ad24ce46c833105c224cc1714a33919629644d348fd8d1e27ac47e4a3199b61a3a517c7c9119926d64da88d48e37234430d871a945b159427a855e945723442e683a68e3b1c7421e84168c0f049c00681e30066181a178c0dd01be0bc420449938636264a383cb5d0e0e2cec5a14a2982ee243c0b74607853a1914303434787d2147c1e58346878f147c1e3476191961ec41eb8760860f1eb43cc430199ae3364180830689df13bc467405780d6015a513c083010a0a72505c2ef061223641648839141528966398cdb1906333c1fc8a2393d63302308c611109a1802171c8d906620b8a510c47f08fa0aca486c0cb121a033207ec8d101fa233c50fc60d097513c646b84f1096d287632f82b2943718b42de4a1989ce0b3a50bc60f11a12856307842b0925284e00182750591284608582dc941f1db41674a0d93e60072505c003059d175e3e085d6941311a43d88798940f1a6432e47b58f6a234a502c19b0b89280e28e853a892f232c1eb84968f6b18ac3da408b811611ec4664a018dfe307a4ffc6c5118a09ac16749fd919a036403280d093f723740a1840293f30aac4fbc06d04b1192625f864893eb1a543d8879a93e7037406f88e6820b041439949f1919e0c7446b84ed10aa14d24edc62f112d269e06383b7137a29b24b5c4730a4a0f9c436449b934e126a47cc7c908ee1e5a408c2ff059d1fde044809f119602841dd46818fee1a044b547f791ae1a04668881113b623e23ddc6810f7632bc6128c37183e1fda4a6c681129927be34088f88ff31eec3fc43f7995e1eec1fb45058f7614123e9c3690fa50fce4a583f287b7252c1ed43ef92960fba3f2c94b0fc90d8e1b48362864b0da4192438f86d2252c1c5838e800f0e2c1b4894b000d0efe1b4838b077d0f261b4838b07910f0e1c5894b06d20f0a1d6c38b06d2252c1d68c3086870e2c1b4834287e30da41c583f087270da41c58392876f0da41c583b6818f0da41c580c68fab002c3ea46f78d021bda1b2c68106c91f4634087d08d1f1a043474805995e20123ffccaf0ffd0fe63dd83f88d071eec644868293db32bc65949eb995e32d2334c66911a927a6086873293cf072412c49e58cb618fa4c1c125024e0a722f2c8cd01820f7c32545e18bca178416748678b9e0cfa1c8c8cd055603441c8806b00860a7226bc8670b6107360e684d692eb19d44ba47398e72260c39d49e3919a0224068496d919e14f44b6853693c3236c19c81210b6126d63d689b493bf0fac43286de88a3114446844c3950a130c54149dd91a6047c0c7817693b7336c66e8623199633324ecc8cf0796275e30d853493ab335c4228cd893a70e2c1b483930e9e00a23d1c7c10f4527461038c0917da2fd24e6c3210e6a120c4e649cf8b7e25f42de43458c5a166c1a249cb8d261a5c15945938b262342005c36915be272c0054369919e0da446846818d02236a4a5c94b11a91ef63de88ca939b34ac1d949cb86c60c9245fc8bf11a911c62388439082d2726197831688eb11d41f2886c938f1d3c57049c591b2072c4e1c32f05b9270646a84290ee2178a422c84510860b3a4dfc441087e097244dc89b11ad26f654280e11505) (ReplayFast.packedGroup 6 0xc2c1644b2987a61afa591c62b133d2c8610f8824963f164c30b48ff9892316c4898c3c903f019447f48158082021440f45df89ce18342cf853b079e08c426185aa8897177c225463189ce16aa019c631053900ae019802a851b0874146809105091bee036890c887721b4159420788762052003c007071e1bec1038bec84a31be437d424384a2090c3014b1d91a210a40e883a69637163c2c882b296331d7c20d4b178cca1fea471c90d11991aee468887b0d7501360b7804d02e1094e129877e831b063424844c18b2605ba24ac8d10c36238c42382ce87a30f44260849489b708741468870875b13ec26d421787320b3c1ef821685a30b4c168887f07592c56469809f122d100e10e84029627233c2b284e70a79178e33385e294ff166c53f4b1183361ce2584cb0911a129de10e8a76961f27cc0614b0990f62c1e2768a36960b233c2b483d10a6d2bfe234845d1216233257ec7c90f3d04f609e841c81df10ac43d80ee95f723741bd882515ef0dac3bf4a7f887a29fa3e5c65f0f95273621589cc84eb319c13a8c68936300e44d84a1398ce31a44c28a1304152bd600386fa805b1f240164af398ce09cc6344837822e124241ac835106e23a2577c3eb0ca92b3e23383cd09252b1e15984cd8cb61332553c3e90aad104e2c88412907320e41674a8b92020b3a39ac70d0f821e7a318c3fd0c61120e39a848286eb23741ad837506a928ce1ad835f11cd253622e87c50f3d022e0458a328d032b3c5398681129a2a9a1b4ca8b158e022c1b447bb95162b3c3dd49d3958e022c4e949ef959e25324f5cacf13dd1bee54586fa8fdf2a2c3f744df9516137a003c08b158e001a1dfc08b158e0efa1e4c08b158e0f221e1ca8b158e022c4f583c28687022c1a143f181162b1c1f8439381160e4a063c08b018d00a656380288fab2b1c3ea400b958e002c5918b3886432b3c1904483959e120a576ca8b18692bae5638b2095d32b1c58f4ae7951630da4e6c7b9117926a64d486e0859b0cfc16645dd91ba0d6c1b9877a84cf26a411382cf04ce1cf2225c5dd0896141a493c8dd0ef6249c1a7464988b6192424e48f384d207822d4c5cd11e50b362d485ab10fe0b321d6c4ef0975018e0c580e300c5040e081873280d3235c46e835b0ef601a4169438f958e2a2c045838f0df61ea41d6420f959e1f444e641a991aa235c333820f056603140d487b6841f083c109863895cb130c5054ae382d6024404388cd0f9223741bd877f11aa2ac445449db8986276a367c6cf07712b763e488a895b7235446d83130b620984004831f0d42264c46b88050f6e199c0ea8abc95b30aa40044ad788722b0a56ac2bf05cd2b4e3208ab495a3199c55e47a98f523002567cacf11b2344c4468d14959f344c1c38d148e0f2d243834951883a25442084acd879625720f0c4bb03c216a2565c8d50e1a1eb439d4ac991aa198455f4ac7962a164c58b4ac59446333a561c69d0d3e0aca368c6d107e5290e233869f068d29064c18310876f022c4668a6f137a0e4a1d7c08b076e28ca045ca4114860ebc04588cc958327b46064abf91aa1ee421585e28b2f2d942fa8b62898716542cb82b2876f0edc06384c314dd2af646a87ab0c052aee2c9834e88eb1a6c23a4a1191b60c7418a49f991b2072c50849f782360484112481184ea1db4408494b870a27da2bfc1cb070a27e2282c3b916b22db21c5c3ed00861b921b4c9eb0a0a0da44a5838b0afe32021dcc9eb07710fce4f583f2878327ac1e047e393d61f8a1bfc9eb06fd0e3e4f5838e800f27ac00343ad93d60eb2408c8110591266e197899a9573233404380e101a106fe0df8754956f0c7418b445f8122027c465845f11c1012e46c81cb0c66012c16e4ab58f9209121a8c3fd06a12ace31a85010866273a558c71911a92abe18f89ab155b0f5c4674aab91961ee41eb8492955307a4502c3390b6927763898c528b732d6c38387250b712456468867f0b55145e1bd85168d83233402380c28b0f123c2c38a048007261410580030c8d10be222842f07aa1b020eac1d50e561c9c4ff477787c61dda2f0c5e111a1243e46989dd121e2452553ccb919792a9628e88ce94932414524853a91c3238431a88cc8e5b1cb439584b695471a7c1f486de8ec723643b189950ec922a63d586950b151ed62c688d30c561ed44b488a89187335c66c883b11852a863438944953f256c159869b0f3d2a7629e89530a750b3616684ef89de234254dc7ab1521156e1f185690ab52a6600282ce952f21142784a9580960b92549c3e50fbd270e4e188d895231f0426c4643982a190c60b494f89ce17342b2851890c71ce44654499919612644a78862951f0a9412c44cd947a234443f89b4898f131c26684d2951b22042e885c093d72dec30f8b78864b27ac192892315f10c961928b0e92472c04581892315e12a2e6168c2b0e322352461ccd711863362442c46511092a2646b84ed0cce2a1e25b89950c71224646b887b0b9e17344158891059d29f6315863514fa234a540c18d059d12d621f84b488e70a14147828711cd113e46c837d089d11be2378473056529fe210841694fb027c4664a7b823e05e253cc36b0e65161e4698587091d0c1e062830694ef291418388d49217242c4694a75911a0dec3b147758cb603143ba492987d61f7a489cc6f18e2)))) (q (q (ReplayFast.packedGroup 6 0x2f3e23b8bce94cf16545334bd1863e0c5215ec2bd05c92f3e2c6862d10812eee0908bba8deb080c34a86f51281012e46c837b00952f064668047033a2f025e6cce30d1d2f2e08382e289d3235c27484b7046b08a411a85be979323641bd89c49323264438b80c500de0e3256cc37915b12f1e27484b6978b1eac037879e978718f43a78b0a86bb18b41ae435187020d424fcc8d906f627e242ac85506292f0646682ab0df52efe1a085b0977b0ce44f08bbb0b612ade0db8ab71777046c14e4bb985460a12352cb25165e1a9446849bf937e23425accb59078108664458218961b27b45864465981a11925d8c0bd09d60f12232cc5317610f364658465079926c6466862d1361273646587b913992e6634a858d17310cce19988da876f232c52c83b6931f263c55f4bb798461fba5dacc3d0df92ece368872511a10efe46883bf0e4a1b425d8cbed0dfe2fd461187ef0f750ee66008b3b17da0ee25d7c6670d791b1e33386c683cb07940e14bad85f603124e6c9cd01892eae60086ff04a12ea63bf81490296298a4b1c62b119a11dc1f5865512c62b4a5d3c9690b49136e0ef84da95cf2cbc51a4a2f83da0c4249ecb3b15cd12c649e84b08767021c517432186420eca5d2c3fd15f50196032801c94f707b4141836b14f52896469860f08d22b5a4f5c807188e27ac6308a2492d71eb44b5873497471eb457e4ba18b261dfa5c6c44517192e7e43f8926973b18ac2c688c896331a84188441b90f6106a442c3c107dd19661f48884883710a458c41b98cb206e420d4b9b92f227fc3014b998f9218b44198b96804311dc0104b97888a21841f08446972b31bc1fc4b9391fe0fe22ecc5d909952b4e466862f0f922b4a5c8ca2918192e3e63883f8971b0f8c37248c989ea1734464405787fa015a3a0c75f0e812426222890907c625ba5c5c32305650f96315852907ca0d225c4c85f140e0aca290c52110bd28be23d8a2e95fb117457e4b8790fe28f25c2c47b014228be517879e96e716342d485aa955f19e43e08323155d17be2f785aa937f10ac3078a368d4b1a944df4a0d90fa28341594aaf95460aca506c3e90c560d22041c8cd01062aba1b9c8cd01062d34035837314190f162c685a90b5d089e118822687530ea41e24b6f89ee1d9256bc8d30b1a18ac1dd4963919a2b5c258444b889619f2464c5c712c623222b8ca35165915be2b7857111d10f3646587b9079a285259ec2d70efd03be46885950c1e03ba58ec0c70b112c366068aff98462902574c21d15d12bae5b78c468d03303461187ef0fe21a02078ca8501e22a0a574c37b0efd1a066048a4116aa317c3404ae791a22c943928b3c94f32fb453c4acf98de333c5268a72957b1f044544aaf80d600722acc3ed0ab129fe6308c7294f31b5437f8b548c7f196c31f495f8f562af44af873c88c3118453f47e3802e29e23bac149023102d634c80b50ee9181e008800f0c0d0fbe3f183ee86ff0dfc1f747e58fc61f921dec37f0fc90c8619083bc87530c841d447ef95ce1fba554cae7189929065738c4a864b0c9457543c196e60f02446cb0d15d10e1e1c3888d11b11256134849484cf099c46a49e39482236a3e5cb1d11a900b63d8802c87a30f44465470f8e1e1f2a4e6cacf119525ae23d8afe9223244446d47b5863a2aba238caa911b5060630f818088271c5c2384085883e104a015c08500551a5e4e688d48b331ed4469448d891a236227fc69712d5138e2cc87dd09fe138a47fc8ff11a91e8e3d587a292a323344f989e28a43166c21e862b0a41086627f8950842b086410a4835906a336250dc8cb0f7228541e684c292a310fc50d445991961164415842712a12cae5958cd696ef222c3158b76970718ac5c0c58d0c111b3e5ac86ce80c7018c46646578cae1cf250aca1511952dfe2318467056510d621a845696fb1bcc1f186ea805300a43524b7b8f822a8a5bcc88b087e18d45bbc501139d04e609d813901852bb66108aec96eb234427584b7046a169a5b8c19b0b4927be51189ee96df2fd45ae49bf8e4a2d62289c4451475098e3ce8263137e0abc28940e9950a03a45414b6d85562d323d2c7a50f7e1e8231fc87f0c7d1bb620480d08d87198437686c296d721fc4794b69906622641674b67911a1a9a1dcc6ff07711a9e46e821d0efd0e8e1d188cc8613335c66c84d306160c24353490d921a233237dc6fb11992d8646e81430efd2436036819d12192d7e5398cce93bf187c51b44938cea277a09ec13d092528065008aec96bb30245aa40f3950a03cc5414b0f961e2332139cc6718d209cc13b88e68f77300437f87ba96af04e4578468198e6311c52f8c5b0d06293c340481196e20f0213cc2791021022e045858893cf0dec14e83fd13cd2c2e5858ae8969b08845a64471884611c25aacc1f15d90e8e0ce83a296a7162401444718b2211c25a6c06b04b12cae5958cd88a3313e441884eb0b9a14625a5c029166129763178a5c968b00a43554b4198ce31a44c28810967f2fdc60448118ee2204259ec6ab0da12ce660f8aed188d0ee66298b470b722dc41e089ed16862d643f48c0d16da308c1dc8ae717ea1fbc3ddcc090f75083e5118d03041d2cde62d8a4e965b2db41dc43f380522cc45a1420f999e336c347820e8387070c3aa43f187e20fca47dc807144623ec4f54b2b8612) (q (ReplayFast.packedGroup 6 0x23424eccb7511ad1af64ec88ce85271f6c149459f83d2167a32cc70d0d790d761ae88cc8a5314a432c49319262235a568cae911b9106e20d88d4945f28bc46d43b381220eca4f4cad111a91f8e00787e28e2305144f440cb8336032a230c71108c1081e3888206816b02bc05a4bbf9786233a12dc38504b527be46b8cbb13dd2ef60e0840892bf141c223448d92be235215cc2b9091923ce09e88f29757164c43f834e8d0b0e1c342485d90ba0c125c0c8db063a278a5b6c593070e1dfa489cbbb0ba90fe648983f896c30fac2844b53930616c248ec6a115110b8646c82e5123a0b82397c72f11a1275e46784e113ad1cbe212872e969311dc3e480a8830721444674181839206ba030c18100c2060a08dc8db02360982583c8db063a209a56cc75505392b5e46e821d16c12af648f858d105903be07788d0952b005c00883fd07020962544c31f06212a06585874f119d29a61a083108a271a542894a4b95e2233c56f874f16a5287604e860a85bb2a5416e49d98c362c4a4e1c333142117661df85d90da1037e46680df05420342164c8d90592191c5e544ab8f8212aa4b6cc71149921a64668a27053a010406144d5827a1352032c8cd01b20192381c62d139d1c0634a842e86af23741bd835686c31c0c38083608b732cbc5a485b8906b234430d8b06883b232c21587ad0839207e00f88ce8713336c34783888f7b233c28e899688cb300451484648f771bcc53440c181820f4c32447618d4a0f02360c8cd01b2207a32ec83519ad182662987ba895f233453789bd06850f1646d833106250e865f68baa87131f4424183a885ef29141bd877a85d7235438b886885230a443de42938cea197213dc8d108462c220a0c74f119d032e22084af019501761ea896c803f23741d081d711a207a424b801f0d421eac02e85ad0f32183415882eb0b3e11e42c687610cb6250428e827b178216344668047055e0f1422085010c5620b42de82930e0503765ec88d680bb0e8438b871510de1c64175801f11a2125c30681e703d60ce42c6876107120bdc0a0860906d60d3c466819b0efe21fc02e80870d822b6454480dd01be264c189476188ee270c23b88cd008e11f423c886f14420f1417d876093870aac46642eb91b20e840f488d1092e1eac350801f067223744e1859f0b5a0abc466804713b2012c31989f905d6027420480828e07247c381836093b323441d081d70f561a8430688d709da21ec42888c713722dca4e1c8d911a218341d0801f06721c3438a871710de27e41bd81cb013a2db4466892188ee05023d1c851175d1d86035809c8923232c3dc83d709211af634a87a28d771084555452d91b2127c1be82b506a9148e3868abc878b248429640c9888203221d0c51d11a21634468860d003e22c431585a4828318b45c0413189be1fc2097c421149503be21186ba80ab21bc482403b88520f1200fc8d10c1a0ce42c6805503ce125c00f831f06260d045e78a1d1199007e28e88dd00760bec02a81d70f561a84468858d0c1a25a429d88df13b228f443f8617003e264201dc0ef00aa075c3d586a11146228404e82f500761494291886f0282031432d859f04f61b1201dc8d10ec201540f5809d007623741fe81d7092e1eac0f386a10b1a18344b488a3114214ec46f8a81119a011c1558a2700d61af201dc8dd07fa0ce446c863303960dec1ff89c30ef6011401d82b506262f3c097813107422332540c8230f56163430688dd0c5a20cc1dd82cf06d60d3c330877f10fe1b141c389910e061c0428b891f0b89015646888dd00aa2a0424b476191a2183446e805511ae2c24276887b0856232c54086a103ae1eac42888c70ec12a062c6860d06722efc4f085b102362f3c1fe88cd0386287602382ab17a926464c88b9a93b3052456b46bd924227620a0c8d10b1a1834437865b118a1af40a086c493b30eec0cd88e29357262c2b1476193722dca2cfc6a10f56162a0f2c5690a7103be46e878d0efa1e444b481e906722efc5ed8bdd1196184c29b883d11ae07945de82f511a203bc276887b13b228744da41e5867207a42d889f700aa079229bc8cb15560f5c3b084270b3e14dc4d58a8097bb07a419c85b1177e2f7402382a717be2344306858d179e2f525efc9f700aa07925eec1e9067216c44668bcf11a1177e2ef88d091771ee445d4bdb863e0c525ecc87b15112f5e27780f88a772344273853b046216aa5d3c4e716e52dc621586ba80ab015446e4a8991ae214454440d793e6035a37ac7b907ae150234dc11f062d0e3634d838c8a5b2dc406540558a3a01520a0c52d0b562dcc381891e80ab1bd435081d70282234424b81eb00aa18342c68ba7119a011c1558bd503d601542c282c5147a0dac2cc4bd5919a29245dd819b00d6238a5d3c58d08ee2f3c31683bb06d616141628a3c82831eac468860d11ae21ec2768851137205045b94ab78e1a1d02421c7c9158602a237ac8d10cd21bd419c8bd711a11bd64218ba70b1a2334155804706722efc3068a4903361bd403588e3092d1bd6090866906722eec55b80530de92e9e19c85b48deb1eac37a4a49823e2e9c420484386722efc468860d11ae2f5442a887b09da18cc25b88430b1a185c5244bd7979e16d25eac8d710aa21ec5e9c4ed150d1c7623e871c844f16ac29d8905044d125e465842b092d) (ReplayFast.packedGroup 6 0x27b4629868106f625dc1ab8c6705ba0b94088807900ee0ad404d811282bb237446988db11b209842d88be511aa1eac23d8313063e0094350834d07fe2ac417d879f07661f2446681770c3e233c4658aab07ae0d1c210848481370dbc1b6408f96022c0c2bb857b11d100e646e808d11ae05ac23c878111b2023c048809f097e087446588cd0efe18bc2808039070e17941a2882b0b6e1f743ed8528811f1e0446c8751011a05ac23c88650cde023c36c809b010e233431786410a02207c467409b8da6236433a8a3d10fe235c465841f119d023e3a8878111b219d40b5808d11ae05b40b2847902ba1a5404788cb0136068420c84870c5614042cd8431037a105c1c38ab10efd068646585290646234204dc695011e232c3a8878111b219bc33a816b147a21fc04688d7035a026c1cd841108f205ac04688d70f0223643a886750cde232c04d839b059e0f8c22381a102be0f92243c22314a2024a20fc3470a6e138c15944118146234430784c3083e13ac25d43e59196285c243841087370e6c41885170a510e6e16783e3088a111a0d6c695011e232c3a8878111b219bc432867502d628f443f808d11ae05b423c88cd0a2218bc1f586e30c9619ac27b81ad0ac608ac118839b035606942d3439b87ca167c294408f8ea21e0446c866f10ca19d404688d702da05ac0b2847902ba023c04388cd0c5e0fac37184b1073619ac27b8517035a233437183eb0c5e158c11886050e4e0e1c1a2889d114a17d4356879a835b17e443e81ad0f2d207e28e89aa8f0305ac46e816d02ca0574571834d15a2232c46a87190f5a1a540494727947a21fc11180930f6e27a439388d48ec71eb424ec42b0939180645086008ebf0d3446e475182d623743a8816b11ba023446b88650c8a087449f86048ea32364568837b0c09191646e877f0a021d8a302c77f11aa1c64454459f8a2e20bc41889b08a6f184c46884c309da107c25d451791ba0bec3ee83fd0a2e1dfa25fc40311b90f861f08be688d71ec45484435897e233a09ac1350dd1109e16785a9086e17221f2c8d705aa009442f8a890c090f4e2138434860f0fac56942838f7211aa046c08d05060f92046c08d11a908461998312811b02341f286a102d611e43d58b490f32237451e88cd15621c5c468887f010e1dfc2c688cb079a28543a8842b137e0c1c30783d303c2084428b826f1591023646d83e5103e14dc2fa85ed11a2235446787ab0d4205b40b58497010e02341d988cd1562088c27f877f106603141c382fb11322ff42078581085d14de1f286a102da05ac29b859f0bea17e42f487810ee628f446d858510fe23540eb831f0a76211c4a388df059d167e46884790ebe233a29bc3e508f226041f286a102da11e42fc85e911b616140eb81e7063e233c46a87ab0b3e14dc0438645119a0bec23a80c493031a8451f42b991b6236408c83c50662042c15c481f91b223741f286a102d62b445718a3d069a207c43f88d1148a17d4479481f91ba05ac23c8ae306f6232c4c0877e820b0c744e440fb81f6041218bc31d06720c5a1f2c3e511a91d7e306851d1705143e34a850e87cb0f94467849711a112fe1eb8534886b12fc3af8434837f299c46841b3836606fa2efca6111b50f960b6816b011e0244043808d119a304456e88db119e16d41998a89119a1c6438a8717069e1dfc46e886f058a0e041bd88d10bbe23645cc881f00660f945d64c13839a0b82605c62f181530460b683109817154c2af410381f6040a17cc851096d0bce468860d01dd0bc617882f305f227ca603c44100da233431784770961272e56187c10dbd14a615989cb0a5130161a085b0873719041cd81a1059d25de4bb88d8875b23c41d64b6f89da2132502c195023e021c0be817892cb075c5024389999e20241c4476b919a1f341ae463392f2180c3b582ce8b8b23641978632853b0a741fe81c3836e070a1a6c37b069906f62e281bd0b7916fe2e38b6d0b7d11c646d811f08e1217646588b90c3610ac4b284908f470f3c3d14525919e0f5c4d6440d814601bc29243df87be15a4206470990762dba2bcc7090af22172588c7031622273a601c8db013a22c222bc42908ad2ffe21b875f0ead2ff65cc862d11312fee46d809d0b612b9e0a188d1164a2b9a5fcc593017d1bee0c886fa891f066c315848e8b030c7c199831280630e1c1bd8031139d0bb633f85c48593236419882ed119a16041648409007b00f40614bf390fe1dea5f8c6a10ba92fbe57083f097cb2f9446e4beb855a1cfa5f4c32b066e239a5f3c6f3088d2f960f681ef06d62b424b3c6f312cd2ebe3d58bae97c71f342a14be183360654447486d8a3e233a292c52510d927d62078b068a2f0e1c1bd85170b6d2786263865c8ec70e1c1bd876290eb11a445187c713e92136467886f0a69185646d81eb13c118063dc8875109a18543004bdf91b60cc41894bdd803e233a5ecc9f70ba923ce46a88cb08d21eb4307842b11e61d425eac8d903961eca5e5c145028e02725e1c3af1495274e4e988ce84b7072c12d445b88b6109c3dc84bf17830f5c309849c976311142234b8d864a2b7c1b149919322235229bc537119d14b629688dc8bbf177c4674a7b83de29ea40fc81f11b5030605e80c08a7714ec46748df91be233a5bac0bd17190d461a888dc96e703b45d84ae996e6))) (q (ReplayFast.packedGroup 6 0x7c42fa80690cd6236c40a88dd160e07741b5883d15be0d8c192800b164a2ccc3eb85e90bf217ec52286b7177e2cbc2dc8885146a03242bd84ef01f20ff2034c77f00d20e1c4f9882317fa04e2181c8d709da214421a86ad0a6a296435a83af177e2cbc2dc83ef110a1d840b68a3513a629bc1818a4509b6107a181c8d710a213b418788d9014e21fc1a740c98cd6236c08f88dd04c20cac40a8b0703ba0dac502819502f205ec19b8b2515be17ec41e8a450d6e2efc5978363064a002c59987d70b72221451a837511ce0c0c4f9831d17be236445088a3119e17d42f485f90bda04ec2b585450aa6247c44086b90192172235cc41f07fa2f5c35646b7818e0ebc5378a590f62107a183c30711991a0619982608cd719ac52c83af0fa60c9456f8bbf0b4e1adc2c686808d6f233453789bd13a6178c35288848d5b1ae435b85348d03233c3178477112d008634a87ab018a0082335c8cf08d2183c2c681648cab13b4415866710f61fea328c4250c91192e467860d16dd0dc63eb83708c832e345b285a7166a0dfc4088b250b711826408837e86e30dc41bf45e5818e1f4a2f1cb3516621c1a2f0c4130f5a03145618afc8b6f2cec39280588b4f002c59a87d68b3f007c467445586f60b221acc8db06b211521e4c3c91765166e46588d10c3610ac45b8acd0975162665d87f314aa24644f7457b953a233a2bbc8650eed14f628388e910b61ba229bc115106d14a628e88ce8a4f21942ad8399059d08c646888cf0c1a139c2d582310a79145e18f8aad0a8111565f4899306250e8e4328a0c84f3233402383a28033235417f8019059e09e422a4129823e04a417240818d42077c3cf407f90f6178a03ec7c50b1501ee03e808100f601fc04389831292050c3a9451186f61942285caf711b90bb62a1862b05d908fe3ed870f047e25d209ac1350dbd13de34a8908857b0af43aa44eb91a210a458444e58b1a18b441940cf91ba08743bd403786621cda013c027006e033a26cc8cd010e102428544bd88f611a40b743ad856613841d644b396a6236a258cb5515da1ea437c448791b6049c305448590362074374445f8cc61a443b688d488431114223886507c6218220fc7c909b110660eb811f062d105e28185011791104646584691429100e46b84e50edd0f962ad89710eed02be46780af014621441e7884c8783187c3068174877303b42f0438998ce1da4634419f94460e22004c19f00110e6e578874f03250dc62dc8810846708cc114855c83a309a40e8898a817f208405f436f855e1f24471435786ae023446b88d10c1e14921b6c87f14790d5e01c88cb010e1f24466434d97861aaa008c01700220ffa1a3c8d717b624bc05343458fce1fa43d48c0c85ef2c942dc42f187d62194293887d0f9219d456186de85cb219449442dd875e1622122c3eb0c6a12f412242b98c1e10ac43d8b7284bb173433f825c84c71a14472410785e224cc286810717790976594899c835b235406286968343234c5b28ae71659064e57c8b0a830b0314454416d90220f045738b62825f232c3d68463025d05ae0ee875482cf0ccc60241658c5622520aec719043a16b208cc51d119d04160c2819311cd029e54388d6814b2374410840280f32354386860280ef236419e89f880e7075c08240718f5a1cd202dc635087e273a02ccb4716b5014e27a894e808b300437f8b5c804b236446d88d3004a0494093816707fd009646c88db11a600941888a8900b20cbc19888d5008a23741bd88d5014a0244053809f043a2b4446588cd15f60d5c468859306d61ee41f5866900a60b1443f842b1182117c53e84b3157e27645078262808b31ec02d807311ba2e3400588d3134e2bc43e98af915022cd43eb88d50f561a541888a8916ca050c0a4804511a22c943928b2f0b7220441f7807111ba2e3459a87ab0d2a11ec46c88d319c6332c6818b6514c6152c1dc88cf197622e416382f7076501c646b80710de623dc3634071987a1bfc60088dd171a002c57887d315f22a0459a87d711a62c942dc8b6510220fbc3f584df15ce2cb446881430b2623546718ccb1a06235c65c887b00e2275430b88ce80e3300457887d315f22a0459285b9102228a4606860900e22fda039c8d50f56236434a88dd11a60d3410f8ab100e62e12038ca4b1279016e23d870d1535009646e88d311b2236c02c88d5004a05241a68ab111a611ec35088d50f560ecc03888d0804b11ec01286a106620ccc46e83ff06d6234400088cf0f5622e41e380870766233438b80c507d6016a039c8dd11a623640a48a3d10fe0d34558847b11aa1e7c1d987c9119623340bb861f11a210ac20e88cf04d21cec09e81fb059e139c51b407191aa22e4467405b91e2195202cc8d911b6234c2d8826106262f9402d88d50f5611ec46d831f0d42237446c873500b20524085811905720d3451e893311ae2ac443f8667118e25e454b405991b223741bd831f004a1a8446a83ff07fa050c022836b11a20d5c02c892b10fe01e415a807511ae0db433388c706e2226c039899d05fa270412e879d00e1016e46988d911b623742d88be5134e1f4c46a82610f5611ec63d8bed004a1a841898c3d19c62e340058d0316ca2bc457c8a81166a1f5c1de815d02860524022836b15ce2c945fd805b00b22cb42dc8c0117ea204437f87350fd6) (q (ReplayFast.packedGroup 6 0xf3c2a041298cd22f4a050c145119a028446d88dd102e206440987dd101e1f6c3e4895b11aa0dec1a38145119a23543ed87dd0252256c3e486a1034e29143d5879e834f1a8446e8813102e051446688d50fb61f744ad87c90142236c40c880f0ebe164c468839510be069c1f388d30dbe2f2c3814347980a0c542d888cf063e0d1c3af877b0b26234443f82c7072a13b442f80a705aa069c334882510461c0c4694347843e08844c18bbb14ba234a094c145119a028409488d5028a233405088db11ba2064409880f11a221ec3818347028a233440c881311a21c0c25f88da868f301418a85b114ba04844fb8927017e0b1c1a3412991a6236c5f281290b610d1e1a38669104912fe0f781ed11ba208425f45258c3614920a2c14510be0bac46843fb964212ca0a2c8dd06f6051446980a1102e206440987dd101e1f6c4ca82d50d3e069c3e083fb0b26052c0a1814906d6170446883fd03921e742e685cf11b619fc22f82cf07ba1b9404e8c03180a15dc46743fb85aa23741bd88db11a61dfc51e83ff148a235443f812506260c7c16389e90f6e0fec39641a78d3e0b5405188dd06f6236c0d388dd0b26050c2e088d10b9e173422283e90dd5069e3bf8ad1147a0ffc52288d510fe04941898261063e2ebc5e281a70f6d144616e8b44828b14440a288d511ba236c3af822106f60d5400880a11032203c16388d106261e9c2958bbb0afe217a288c1450ebe144446e837b06aa21fc56887db0fba28842ff86050ee61a544ca88cf11aa199c4288bc7132114460a280a11032203c130851111aa14ac2bf885f0f4e2342004c2ad001115fe1f4862b0aad144646d88dd00221d7c1308221177513de1e7864a861b199c3d586c4828b23440a287a711a9051640988190b261bcc03688dd11a205140a38817101e217c16a83fd061a1f6c03688171026203c3e08aaf0556250c3ab870d11a90c362bf823683071f743ed83a28143028446a86670f56060c186885f05d62342186c541079e233a11bc2d515460abc4f341af8f8213da050c70f0b260c3438482af05b20b5c46e8819102626543e087c9119a2d3405088db11ba291410f88d50df20b54467885f035e164c17941af91a6260c37d40a18ef6252c43f88d1151a16f42e0819b0c5608dc46988cf09da028446d8511035e260a050c0a10eaa19a425b8849109e12e2050c8dd11a6052446d86f91306028416a817310be187c13d88d48e1f236c1988819101e23543878aa50c56155c1f4885f0f4e2342387c8d3119e236c46e8b3d11aa1c2440c88130f92233400882211306234c46886e314e2218a186c70911b60b6c16b88dd1032204c18681dd03c61be43e48b3d06aa23341fe88d510fe1ccc27787351026206446e88db066207740f186f905b60c343848b3d07fa1ccc27788d50f92233440787db0c561c3c393885e8e6b234c0bb861f11a228dc538842b10c51c9e43e8aa68e1f23441b687a70846277c0bb46f98b2620841b586f88e13236c4078817065e2a8c42f88d105d51bee4688593028623b407785bd08f6187c24746f991a61bce31585bc8dc72344215887b10691b6635081d70f8204d235fc3d70f621afa369cb4316b10c1e4668477060d031e0638b0b111a248c58e46b98bca2be4446839b15c22c7235bc8d50cce21ec4c7869686e31f541b846098c6618f43eb85b70c1109762e7825c8d6b309452046ad984a2aa2355cc250fdd1a966118aa8868b28a41a246939452303a340c9ed068919ae4f68c0e8cab2e345994651971a2cd2005cb8d00150c961928b328c7b0c9459a4633864a002a308c9d30d55178e4e98b30875f0ebc31e45c9875e1f4a063c0c70c790a6e18f833306290a5e42886548247048c5244295852e0a5414d85070d2a250205fc0bf11b90eb658d83ac862f075c18b45a793ea236a2a2c8f311a10a7631988d483b3076414e452795ca234a28bca1d11b514465d488dc886b2dc44684421863a145a03fc07f11a9074e28888d8806f00dc46d41c383a6070a20fc19917d5103643b861087731c2446c43538df62332056c0ad081900c61c08030860702e45ba429391ba0e040a3822106a507c63498292819302f41dc40698a46235201cc8cf0b3201a404389bb007101a656f8363064a233c034839b0b4e0c0c0f88adf06c60c9446780690736169c33585e90bf217b453780c914b20ebc52585e30ec20fba181c0c71496178c352888481931f241f588db03ae1a543de88cf0f620f5c4f880c91222111443588d90dd619bc29341f18d2a19ac2f480690f7a233c56f83630736236c19285f90bda07c452580c7075e29bc52c83eb0f921ec41eb80c9156a108446c868102d2049c09283fe83e3169c2f1876107dd0326075865080d319ac46d85f511ba047c03488cd01922c1c41e831d12ca078c0ee8bdf04c20dac46c83330f9218141c3838117f9032603488cd0cd6236c08f88cf0bd217e446b84ed10a214d435186b30192236c0eb88b081931a0451d40698cd6236c56f8363064a002c46785e90bf217ec46e89bd164a2ccc3eb83030cd6236c40a88dd032a047c46785f50bd217e4583831d03ba2f7c1b588d902f201a4276885102fe241405780c9069e2354175887f10be22ac32a40698cd6236c40a88dd160e07741b58a05023e098419b832b06660c745ef88d912ca) (ReplayFast.packedGroup 6 0x1aaa03dc0ff07362b82037caf10d7101a657f86b500c31ea4604405f80be050c46e405f80c2017c46e4061919e018446885290c1a2e0a030c07b0a52009c46a822311a20d5c00485ed0bd217d446e89fb06ea0e04202821f0442233c2a2898300c201bc2c2831f0f561ef4423806911aa1eac45088a307be0b3c330894704d2123414e86a10f061a6421187670bfa2a7c27e8c0a80d3233403681910ea6037c034407b91aa007c467406f86321612034ca65020901860eb85de80bf046446a8223070223442028357001211dc2f585e70be627ec1ba88cd04f2151410f8221055601b40c8807b13060d4c06f850107da155c1998ada80a30ccc18a404980920144030805e80cf187c306817080c7066c317816e808701bc14182b2804f23741c08ad68013009c00488d903960cbc46e8143090e060a013c00911b2072c19781e703d604fc0c140238f622532004c8d9065e2f5446e800903d62f2c084400991b2234c00482ab119a18bc23b81cb0086027a004c8d90396027c0048647065e009c46c81cb013e234c23c806311a623640e5832f013e002432388dd17aa0e1401f806d04060814104802311ba025c067821d0579008e34a802300d22a52011ca2711962f6c0114063919a18bc021402780c62334013803f0405018e46c88d30c5e072c04f84770085008e35f88ce8013002401188d308ee23640e5809f065e2f5446e806303d62f2c084406391a618bc021c911119e234415a8a0b0b2628f2011c8d9065e072c04f8bd500460ad415b832f11ba0a4c04e83fa804723640e5832f062a079c0f5813f0305002646c832f17aa00240f5809d11ba051c1ff4009919a23641c2832f0012236419781cb05d2008c021827113260c52021c8d9065e0c540d38067119a0aac46c81cb070a099412d8023065e0ba404f8bd5138a0ad44c980e500c62334155847b01a200740a7804306a1018e03187ab11a9018e5228a9080472334155806301c6019c0c580cd004623641978bd503560ff446e41ab91aa11ec46c81cb013e0cbc5ea8315056e233c4128a27117223420d3c8d903d20e1419781cb013e0c5415a80ce820b05f44a4810505521cfa0c1c7b3021105de522875e8253236c3e785d4807b233406d803c820323643b283b9107103fe1d78b0b111a248c16e40f591a21c9428240a58a7622ac167882b162d028e56f80c681432b7c308409f91b20cbc17040178e02251414d83e4802b234417580a301fe027c05088db11ba205c40c87dd101e1f6c42f8ac305aa005400b801510be028c05087db11b6237448988eb0252233c46980f50b1a0dec110877b10fe029200bc3a307d2234c372836b0c8a0db41ff822111aa040409281ab170205dc467861f0a12147c2dd88ae802b217c07f80a10882237440b880f002e00545bd82368253209c475831f0c96234a051c8d50142236c46e87dd0fb6069c0f181dd01460dec28588d31442233c46988d10b1a234443d88d305e60292051c0a10146217c0d28a450251028e1f488dd11b6069c0f183fd0442077449a80a3013e1f743ed81830356234c1d181c591b60cc408d41ab8146236c46e836b130609845ef82db07461ccc0bb84ef0c3e28dc468842b119621b45f08738834f1a84080c7ab0202217c3d188ce830721ec46841298f5622f4468410185d6234207fc10111aa236c07f81d70f561a843d188ce8203217c17588d0808f011c2ab40ff91aa236c197809f0142237440b88190fba203c3ed8995180a233c07f88db065e16c40928127062a0c7c46788dd06f60ff409440ff91a6007c3158a2d0aae24041f683a3088210c4167837b0556072c31086650d221c1410140a591a613b4306886f077616cc33e409f919a029404f87db0fba256c469862f119e149c46840a5919a027c46980a30fb6069c468409f8fb61f7404f895b0142236c46e88171026203c4ca80a508720282052c85f05aa0d1c05286a1020203fc47587de814b0dec05288dd06f6236c1108a45043e0ff446a836b13062e1c1aa826106260c7c16389e90f6e199c5e284f103aa1cb425484ad0eea193a052c77f13f6142c3e4859311a225842198899014a079c5cb40a591d63014549409f91b6027c0528be511a5029646d809f03de07b40c180a511ba2b442c988d1043a07a435080a10882205c40c8813101e265418182ed0d5e0abc2d4867f08be097a0d3c8cf10a213da0c1c8db013e07b40f781e9102e203c1408b7b017e148204fc09f0142110446e818305ae0b6421e8439043a2a3c4664183919e237410e88dd10aa0c54050809f034a06ac17a837b019e069c468887f058e234c276852b07f5027e46d88dd0142110440b880f10be027c19782d705b22dec55182af043a096204fc8cf11b6237405087dd0fb616c404f88eb11a628841bd8ad1019e23442c9887f09da183442085b30cf9027e42f81f5119a0e5446d85b105aa02842208817101e060c092809f038a0a9c52d83cf052223741bd8afb019e1d2c33484be879f23741e789e6838b23745bd83cf046d060e0c188d282531dec28588d110fe0b1c09481c48a5719a405344bf90fe01e21e7c14b15a10e5610e88dc83eb217c46d8817101e0d1c42f8c0503ea234c46888cf09da217c30680ae868f0cbc3e48aa283eb203c4758a92834f1dec468887f09da287a0a2c66903ea))))) (q (q (q (ReplayFast.packedGroup 6 0x16343928b3b11ba340c65d811f18a63324671882706260774195833706d6281451e817915be30f41ad817b1292031c12a8b0f04e60a84597812d0d822d0c5808b2b16b22d14367818481a702a446d83b1023e0f141d888db11ae233c05480ef028a047c18983b111b6235c00f8ce319922c943ea872516761f6453785e5064a16dc5f687e518021bfc3f58c7b011a23340ca803d137a340c65d80d308d22b7c52c80c7019a028415e8b430d9e119459580d90271034e306858d02c902a646b80ef119e051446d801f18020ec41a88b2514de179419285b7011a23340ca803d0c1a237434a87d50e4a2cec3ec858d063a0c7c4cc8bed040a2b7c10582b10dfe1f9417e80eb0c2e173c06387eb16562ba443f887309c228f40548149029607843e387bf01a609541548ce317da2fd437f8c0115822edc63d819511ba340c65d8c5308ca096c664820906de17fc22085eb105909561db846902c90516020882701ef010446d88dd119a136c3d583b1043a177400f8351032a1a542c6808d023e2f9453d81ed03de23640ad817b02fa142c1a7837910fe185c222894106260d6432d832b01be2c3c220806b07da1e9c3e7844710de0bec3c3843a8083236c46e88cd09b61eac1d8821d0bba0a941a881950c1a1a542c6808d063e0c6c18c89990e0203ac30b8ae910fe138451e80cf02b605240a5837914f625444f98b0f10e2110412a886900821e9c56c8001028a0aca077c8cf092e235202ac0ef00aa03da13dcbed18021bfc586425d843a1c6456e42058f561c02056c60d04f6097427180ad018a0ee20aac15509de081214bc85110be10b414b43cf815a126a1e6cbf500890e161108a45070908b6450822c877729641df43b9815a07c415943b18b32233a1d7cadf05b90e266298388872b0b1c3bd43898f86018462f438398a61fd462f8c3d00d1018635280610d59067e3268389070506161a282f509be067a054c0a908fe06121c2c8a906df0abc1b7804113cd03a65428a8301d213445a043838ade15d21a8c60d017a03b45d342f598022e4417a4347968a1b4419fcbf71812280217cc6ff15e903265a880c9169d0bde05c80bd0c850bd637f8afe85b31b3c23240f790f6183427682f3115603da15cc41310520aca154c72516762d2c5a186cf164a2d12149c8cf0c1a13b44288292854f2fb453c86d50d59097646784ed0c1a214414940cb85d2032c06a409f813e2932116c7af0819078631e82f702d906b626f80690fe629544f5419d94be340c47d41178cf21b6207bc85f052d01f6386807c81c30c7c5ef4015802a0a5a042c4450d21008623480e111aa10ac01085550c1e236c04287b9022e0dec10e8ba1108217545ef8bf1063e2b4444f80f711b61ed4467871b037503de46b825d067d02162c6808481c3163401088d511b611a42aa860f010a048c2ea8bdf0d42038406e88ce81c311a418f860f11b61eb408b842b0f6a233c35486bf17821b340f0879e810b236c420825e804311a446c88d501ee03841f3819d035a235c3dc811709ca20ac17c82b9059e19bc0428020835b067407088d511b203dc2aa858d11b6210441e88cf0b1a1ee408b842b0c1e2f0411681ac833b236407b80e109ca0f9c46a87b9022e1784153869501ee038446a87b911b215542c688db1082045c215819d119e255c2c68bc1045a0bd2153c8d710560be2116c4a10b41038646a80e111b2037446740e191aa15542c688cd0c1e0fb446783d701c21864106c8cd032a0234061419d97ba236a07bc8dd11b223543dc811711b606742aa80f7041a0374467420d843a10ac307883d173e16341168841119e06b63dc83d708b619244a2866108422c620cec0f70aaa183c1f688cd05b216342a887f681ef235421585550c1e03dc1f38957005a06142ca838113f62fcc25d820d077503de0d688d50d2a1ee421588d90aaa183c1f688cd121a0674157879f0e2e1c5407b82a911ad03de34a825907020fb41538bf30b1a0eec25d80f7041a06120d6c3eb11aa1ee41c08695022e10ac46c85550c1e06b41a385931436101407289e4868f23340ce83ed054e15441dd41ad879a21d430788d70c0211640d682f991ae1f7420142a7811a27ec1538258810b1e340428b8885eb16340dd80eb0f6a084443042d9919a0a9416c41bb8b520b3c416842503762f02176c4b1188d0ba6445889885b323340ce897a857b2b7c2f142a987d22e2a132c2650da10a9e15787c912f50a763928b588527233c2a48a0283c31c840f0429196aa1ab20facb9103e901a65fa80688507052c2074279969600a208ac11d022a14ca138c37b0ef501a63498068834f1ee40d34265964a2d1212fc48111b5096e6818589187a01a212cca450f3e087446e40e18f5a11a430780e10821045e08b8115034d08de42886be841323741bd877a840b23442c685d30b55038607087628407131c52384cf0cb907d657f89d10d69067e62f87f318e6295452f819e83d70ec403c405d919e2144402898b00ba0b3a0eac5b7164e16e20d5cbf50cd5069e307849c808f0fb4023418b85f2235a0c1c87b11a9051e0a388ce829f147459141478c1a1ef209fc31f078903e60a58982801f003c41080f882332fdc36a410586d61ce2072c7190efd038e1c1841e819b26f40518b5916862b7c2f1409f98a623fa04bcbb700c2) (q (ReplayFast.packedGroup 6 0x8421f862d0b1a1f1418e883d04be23e446c88a3057a20b2069c86f0461022646788db00421f0446a870d01a6007c30680890cf2222c5ff871d02f61a543d586790f8205142228135128a04741ee8941068215ec32d895c81a72354010800f11ae20f429140898042235429188dd021e236c46c800f11ae233c19888cd0c1a16340448313062a048c13f819b01a5043e46a88d9001e235c4678695107a0c7c14088cf11aa1a5446d831f11b227dc08742818baa0a04087420f9976235c46c8ccb0a96083a15ec8a1042219da154ccbb041a1bf452a896d03090a6602b88c314610a5602b832083db06b40f6429398b60bdc59c427195be031a0c2ccbd030906763f8891b14aa067212ec1ad19b607b60f683a8839f06b452f81cf0751083e11f820e844f336c19081ed8d1e015a0e7c8fd00ad04d621789450b0204d20c2ccbb11ae089c0e7868f00ae0ea41b2880d047e152c66440bf997a089a02ac8db11b20cc40c288dd11b623640f681ef04ba015405f4185830a0c52131cc010dfe1faa12ec8d90662237444f852c830b236c46c833111ba127c0c282b5124d08c6467853b12a608c212dc3c318e20da212acc6f07e9092e5398808848f29cc668423f94462022113ca2319a108666308c74841b317c3fa420398be31d20fac6330fb1002e00587d883c31f543ec41c18c661f5a0ddc00b0fad06b668186f68347340c3e840579a06120a01dc0b9007500360068056815709c446e4049815601220c7c299052906165ec88da82f70d444684179868209820b2c1f505e9056e07f85e28273185c4a240cb9116032a087c58d06a202a63d580a904e103de0e682de801f003c46d40af89be1fca042cbed079901564fb83c4801f237446a8021001e08fc02a400f82ca233c46a80f70272008446c800f0a3a2f640424055919e13b430680af0986214402a4085919e214430684ed120a2364198844f039a21ec24f866700422fe4455853b044e056c4228084801f21ec46c8331093e0df408788510cce1a8444f81ef03da10b41d58179044a106c0078845058613c20bcc30f11b1059646a88cf0272059441e80dc82cb008446a88cf003e1f0442884ed0c1a03dc46c83310a3a113c29a8293039a1acc35186e682b72414455853b059d04b6198826081ef23542cf802111aa23742c6815b119a03dc149821902c903de46c802101ee235446e815b119a1f34316843f10f61634467860d09da0a4c1ec8851025a00ec0bc887b0b1a214a0bcc45317e2147408f85a482b723540bc88cf10a221ec010870d115a056c102417989b604e20b2c8cd0ed608fc237415b919e21ec306858d10a500ee075803a81ef008409c878501ee04e44678851004223743c6877d11aa21ec333874109b60d4438040f7852603da022cbf5008a311a03ec7ab00f905163e08695176104ee51088968273008429188d4825b233c1ea88a681ef233423b835c81df068c29940e38a0e25ba070c9e10992080a06fcccb11ae152c65d8d0317ea011446a8713035a30f2052c85f014902b6370898d0dc9008601088d5015a23642c6887b119e185c1a888db0762047c07088d50f56097c38040a5920a0292056c02111aa233c41484e3144202b206cc31906560c4a069c8d90d821152066c31d00db0c7c10240218762235c46e802113f6235412e83b111ba050c46d808d13f6088c46a8381080a1a54066811f031e05e40bd8a3d06be0dd4466806d01be2fa4071899306250336465854508d217d453b40a9885e21fc30b402191aa233c01088db0762235c46e811f003e0d4402083c5062623641998b9880830d44316858d063a0c7c102825d04c6185a010c8d50762236c46b80ef011a23340ca88dd023e008440a8b0704c20774195833706d6281451e835b02762c3a010c8d701de233c0548041076217b446d8351119a06542c688dd011a047c010837b027e081417e86170b9e0b2443f8405105a08240a484410709008646b80ef119e02a40208c7b19c6228445183b10bf617b446d8b2514de179419285b7119a065446e86950e4a2cec046811f019a0c4c195833701ee236c1d8811f11ba2364467801f01de235c34a80a90bda17ec671804118f603341088cc9164a1f543928b3b0fb229bc2f283250b6e2fb43f28c010dfe1fac3d588a1114602344668195007a26f46818cbb02b62b7c0638b2f03c22d0c06982af01261c5c09683ed0042083452c80d901422cac16c412d8c1a163422383cf09c2245207bca3d02f20d6c56f8949018e0a8459786d301a72cec1d888db11ae2c9453780c7165e2d0c66488d90faa1c943ec85e5064a16dc5f687e5003e300437f87eb0f560d4404688cd032a00f44de860d0b1a340c65d86c116561194367861114b20f5c3b186c30a2a2ae40dd8441099e2af2066ccc911b20ec446d88d7164a1f543928b3b0fb229bc2f283250b6e2fb43f2801f18021bfc3f587ab06a202344668195007a26f42c68d0319760c7c4cc820515be0c2407580c703762cbc52c8b43019a028416c4041808203dc41340a9876223340ca80ef11b6237446b808d023e02a40698815025a0cc41bd89af03ba0dac2858a3d07fe03ec0858775057e0b9c0e0824b048e1bb2096c0ef119a236c0698815007202a446b88cf028a31ec00f83b1164a29bc2f283250b6e02340ca803d0c1a) (ReplayFast.packedGroup 6 0x22cc2ee813481271f2446986a10f9e0f843d58c3d04f602c44a284e709f2173403e85cb0c3e187406a871908da024c1d9819b0b0e16844438881094e257a06ac7ab07c202c44a2807d0c3a034c62984e70b9603b4269841300da32ec63d80d516d2221c44086850a0e28ac24289410e563324634819c81ab01f430e861f09ce172c27c87ab033618ec4b0809301aa2a34342850714561c8c4a040b18b9e185c419887910e618a431d8507088e02c44a0406d90f6199c3d18617052d01560ce80d318a500de00788db11a600dc0eb88b0806f00b446a8037160e037201bc8d5007a003c46988db0f92300408f810b0e72061c0cb80551992043c671802d02462d9435081e303be24d463d80370e320ff45d18c3d0236296451e8211065604cc08e87330c7a18242db8b2510222cbc131857109be059409f88d7197628cc15f8af319ae0674629843f1116045a01bc8db03be31ec49a88d51802003c469811f02161ce40ca8a6d030e065c02a8cc9021e1c9459d8ce3005a048c01e8b65147a1dfc1308211070e0cac0958b571602064c31e86090b6e2044131812918a604b431180dd147a077c63d872516762d945198b250dc61bfc57980f3187a2cbc52c84df0ae20d0c56f816500da2bd401b412d91ae32ec5198b2515e630f459784df0ae21fc40b28a551236297c00f8a4f18b62b7c0968c46827f0b2c06e412d963a0d1a094c7c90e1a10fc08bc0a901a6045c49240378fe6311c3858a7f006d042e00788d311b6047c0a5814914c600b406e88d4820f1f1425a40df988e316c5ca801f04aa1bf412886d102822d12069c43f11160352058c4331066185c25280d28153222c083407786f60cf40e583ff0eea042c56a8354805b00b446c800f11a6236c475875f044202a403b809c8153236446d8331001e234c08f826117da2d94091810f16761c940fa83bd005a1ce40ca8a6d11aa1eac5688c7b187a23ac3508bdf063e0dec1aa84050ebe05dc6718ccb1802266437f83b30fd6019c26f8adf164a031c19285b9165e20442b880df058e199c45681851972275444d812d049a1432016c00f11a6052c0a488d911b6047c0948c7b0a2e2f7c18f8143164a048c19285b70e4a2cec0f08b6510220fbc02a8bed0d021a546718593007a2354016800f11a623640a4814b11b6047c28b8bdf00aa1a5446a899916ca050c5928123064a16dc4088bed18022b043928b3b03c20fbc34086ff176e04a463d831f19c6164c665803d09da22ec18681830cce2964378867f0dde245430b820513aa2b7c07f81a10152164c00788d311b2236c0c18055023e235434a8bdf063e0c3433f867b09da245437786f10f560dec01e839505761c640ae82e3076627a4281858704fa0a2c22440a9997212dc0968229087e02c42e0402d81be068456f80ff14b210ac016871b0151037e6008ac10dfe2edc46c88d70a9632ec66580de826b0c644c9829f08e5037e06f812c82472b7c1b1411d95be03fa08acc6904161c7c51540d589f203542c98b10821f234c0a1890e8163220c4448448815b1174235406d96760cfc3688141168900f601e800f119a234c0ca808711b6110c08f89170672052c5fd405591b6047c12f403d9802235453785e5001e233456f80c70c7a233c4698195010e26f45b28641164a16e4597881104c601b40a2817309e61ce430f8b3b0ae2164c0a4814b0e4a2e44087807d015a2fb404287ab17ea047434a8185026a314c1c4803d043a087c63d8869187a297c0588c4714b2316c30886d10742338c154403d91b6051400788cd119e01b446a80ad01ba338c4698195010e13cc0b9861f0e72164c03e87ab0296052434a813516ca29bc56f80c7164a2cbc2b8817d1166177401e87cf02be0cdc45a403d98f62fb40078b6514de031c2f2863d164a16e440888cd0c82098c6008b91021e0e0c46981950e72164c03e8695030a32ec0428bf507120f6c62986ff010e00f452f801f00aa02e45a08115166d01561028123027e0cdc6648054826b19e4445870d0f82041c09a418589d62144463899c82bf021c15287cf08e60c64195869a822b311c61e40d38e52115a056c00f119a234c0ca81450e72052405683fd102a236a056c8cd001e234c0ca81450e72052c0a48593010e05cc30f806d11aa233c46d8815081e135c5318a8911ae13b443d867b014e2244334811515b2073406980ac80ab01540964145801e234c08f88da825b2e445fa8383181229545aa88070712073a02ac0551199041e33c87c117fd01f62e6863080db236400788d3119a065404388db0886047c48b8173029605f4036834b00fa087c083886880db003c46988cd032a021c46d811f02e6187c48b859311b22354467820910fe1cc4496806c82470334189406d825a01b45ef411d8dfe1a92087c6ff176d03be16a850a81a7057c077408980ae0ea203ec2ad067501561808b2b05421b02020c6bf0e5e111201bca5f149e1fe45af880704b9007e65d8184801f2374467800f11ae235446d8089006e007c01082070f8a11dc386869500fa1eac27f865900aa19e41f0821d173e122445188a10c1a1c3402084e70c1a1d743ac853d089a176c2f7857a8083123432d84c301a500de00f80210f8a1c342c6862d179e1a5408787ab006e19e427282e9026900de5e788d9008200da087c695179e))) (q (ReplayFast.packedGroup 6 0x20441b888d90002034c46b837704c6137c600854b19762cbc4688af119c623546658adf05ba00a407a82f5041a295442e880701aa073a071c1db0bbe03e456840d39196235437188ce813f23544688497119d01c646588db11b2000446e825f023e234c46a809f08c2233c3098121038a0dec1fe877b11a21b8c43f842b11ae06fc41e8ac300e1027e46d88d90002097c08f88d30042234204ec6db0aad025e51b859b09c22dfa042c159031901865778ac30489010e25582b2808323542158397160a1052019cb7f005f0f2c45b401f96761c9457a40018002234446a8497119d006e181894480030004468817d0b26232c46988dd003e006c2e6814d0c6e189c46783d70c36139c0298b130cfa131414483410a9a153c48e80328037007c00088d11196006c4678a390085006e00f80b9005e000437f8c0116ca2fb452b85c911a605f446e8b25025a0ef43f588d102860c942db881115822edc56f80ff034202145fa80610fe6233c2c988cb0b9e186c0208cbb01d6132c00d8ce30e4a2cec46a83d314de184436883a1012e222c0cb409791b2332c0f6401b812e111446588d70036233a04bc17d11a2232c46b85930082186c4674041884a219a00fc17d11a2164c46588cf0c36007c03e88d4803f025c5f6800118022d94468817d11a623740a18a570b922c9419285b710222b0456f80ff034202145fa83890dfe04b41de87eb176e0e0c46588cf0c360f5c6298725167605240a58593008232ec1ed88d50f7210ac42e88b9092229bc46d8ce30d2a1b0c26586110da20e845c9801f013e31ec10e87cf0f1e1e543c3820f013a08243438b6a813b33240698c3c8083025c468817d1196233c30d859310a21a5435487ed0081025e46888cb02ba235a021ca430f821a5448484450d7e07841a085808067215c071401b8d2a08da000c8d511a2233c24b88dd11aa234446788cb0c3622e421587b902fa164c46981430296052438d801b0e1a048c23388db013a061c021832f063e160c46c8a6901f2222c000819716fe138431288be80372fb446e8a5715be03fc0be81a117ea172431e88d3028607540b6869303822d941de8681012e234439288d51196233c30d8593086a32ec59d8b250292052c45c842b0f720e0c091846711b6338c094809d0216061c02186d1065e0c7c2c18a79054e29a409380f9071200cc00083db187a19a45bf801b09c231ec31285ab0f261e3c2d4894104d61cf2080c1cd020107b62a58c4914fe0f6c40381ad0752015c3478cdb158a2e5461e870a83cf281c1d641b5833e082c1f181b483c3233c30d89970f821a5422281af0a862564339845305661384312415b82b62d0a0e5c45d134612f20dac50110ca158a0d8c1fb1431067601886a6832f10dc2e785c2828b222c280862b084d034e6238c5b19762e4c37e801f158a09544068c6718d226140d687710289010e46783d70086034c4eb417d91aa23440be88b9119d05f6468817d11a9061e46783d7180a2f444eb804282fb232c2318467085628f443f88cf0c3628dc27089cd158d006e629801a82bf0ca418c831482bb149446741459186089a09fc0931971043e41483a28037311c1c48c5b1992236465d88d714be2b14406810f003504a646d8339023e04a209acc5b0dfe2ce2099c25b187904b619281c082570fb42b04129813a16d2069c3d70a3e034a091c8cb08c61aea06cc0d90bbd046e3688118822f066c023410b95e2042a087cc6718d226140d6877105320ea2038c46900e1042e4678adf0e9e1442079c33f188d03c643285010a1103a643289a481bf04942d840d98442260a06aca6f119a295c465891b0406316c623833f01d20f22069c51b0085031e33388510de902c665f82468153300417c40938a96294a03dc1b1036a0e9203bc50110ca0fac31a850880db19a43dd40558b9201ea01eca43075900de105891a805b1c34054401b8fe6293c52a8cbd101a333466e81ec801f233c007812311b6043c59d872503ea2d9401b8bed077a234c08f801b005a235406e8adf0c2a0ce42da81e706d61ce40ca8a6d018e18f42db88110d02065c06c85850636061c139819b0d2a11c463d87ab19c600f451e8077187a2c9443f82c7056a332426f8b2f1976335c2b88069033a314c3e2870d087e034c24488f510b1006e34a800f11a6236c08f801b0e72066c016803711aa043c01e87c908261eac1f080550b1e01b438c821d09262a7a036c03d005a003c46d810f006e2354469811f00361ce40cb818701ba036451e819b0f920f8402a858f00da32ec4be87ab0dfe048c59d872503ea2d945f683bd18021fac61e84df06be09cc59283250b6e204413d87f306b603c443f819514da338c3af8cc90126006c00788d311b600f4016811f021e00dc46a873903361f241f0805516da2aca049c4d3128a139c0698c53123606741ed8c7b0122019c56f85a3018e10ac5978a590ae20e4c04280de80db1eac3d182b880ab1eac419894500fa2264033838701ca0eca00dc69511aa00dc00788db005a037401e8ce311a6047c08785930292052c5b28123164a0c942db88110dfe2cec39281f517da0ef460087eb15822edc04983110b6a0cdc07987ab082631ec2ea8cc90f920f8461e827b01aa1c641fe806d01620ecc00d8cbb09a625145a0805481e7234c08f8091043a) (q (ReplayFast.packedGroup 6 0xc2c0c38a13035a0ea2011c1f50da22d140858b1d14b2008c537409580de2bc44678adf0e9e2c741f940859186134c4fe80650ad2066c2ac400f801e2372038c0a301fe29bc5d18a588083256c4214029826201a40db40219062014a000c8dd1196235446d80010082047c010831711ae1b8c4674021812a01040ca88db023e232c46888d50856008401480010cf2233c30d86e311ae0c7410887ad0e1a1f0401686950dd2099c0bd807d0b262c5425e879e8083236c46588d111aa10ac01080290002233c30d87ad0e1a01c40eb85010dc6235c18e89c30bbe29a40428127008221fc0f640718042235438688cb0f5a2344467861b11b610ac01480010cf221943e081fb11161b8c46b80710b26052c0a4849514c621fc09380f907fa08240804071804223543898a570b922c94096832500aa16e446888cf0e9e2bc456f82dd04f20a7404f8c3d01b21c9459d810b0d9e0bd405788cb0856186c03887ad0052219433c87c103f600b42698a390dc632ec5bc8a6f0e1a31ec000813d0a3a0d044788b6504c2081c2ec82cf01e6139c53f8a3701a604bc202413d91aa233c465802910ca0084468842b0c361eb433c87c103f61c340208237080904be16b8cc881b3232c46a80710042236c000814301b21a840f1896b024a042206cc14301b221fc51e40d981b2235c00088db063a29a446588d111aa10ac467861b0f5a00a443280210cf21f040fd870d0081036646588d10d6e0082020c8d11196233c30d88d50856008456582690082078451b40718052008400088db03be232c46788d511161b8c46b85df024e049411280e301b205ac43f807081b308dc353409591a2233446a885d119d02061258088806f061c06c83a88043008446e403398022baa003cb25000e2342017cc5b0432297c3418a4f04962d7c0d1402191b60004468812f0042234c08f8227005e065404a80330292169a019c12f11a20084469802f032a236c08f8095044e233c46588db023e072c468861b000223543d6842b083a04f42d382fb006606c2017c8d1025e00844698227000200bc0a581490b4d00be468812f0042234c46782270002236c20c8695023e00a41188cbb16ca295c2e48b25064a232c4668a6d04e216e440880970f92117430d8c5311aa30f43d6842b07a2126401784d3006e232c46a87ad11b6000411180810bbd00de59d872511de141417a8159107a097c63d81c51992163c26e803701a508c646586e311a9089e46788d10052037446a41b79236034a097c8cf044e04bc038887f036e0e1c49f837b02d506de4678227025e01c446b887f0002236c468859902960524207877b043e03e42ef416b8002236c46b831d11a216640a58149081e29a401489c30b261404465861b11aa1eb42158085020203e42ef410191962344215800111b6235c18e80290a0206dc16982cd02d6173c08040718002236c46b88d10b32052c0a4840f138601c401485011196290c11840718b26234400088db11ae0c742cc814b0292103c53489c30052140446888cb0c3623543d6842b00e2021424a412f919e08dc46788cb11aa2344215840500e2186c51b84e1025e26d40148a43056608e44ba403391961eb438a8033018908de49f823710fe0d3a11bc8cb148600a4432850104632344465861b00522354097842b146e138406282b3136a08e433a8a74844f233c46586e311a9050620982f105c9001e0a08006827f04fc65d41bb823a06ea107c6510375047608e8650841b028c32840f584f203d2042c537010a1572103c8d50eb6195a0fdc53713510256469814b012a05ba0dfcc01167e06fa0fac11905d9070e10f81c2836328f443f8269146e06c439d4137826e27740b641ed83b628f2003cc5312da1bf43928006825f232c46a87ad08561c5c39d8269025d0786465861b09ce14c43ff82ce825f232c30d842b0b2204bc27385cd0b5d04be46587ad08c6135409741db8292052c0ec40f3980203ca0e7c63510662acc2c98b66839b1a2c4aa8398834706340d18294838b03145d141bf8dfe0a42090c6ff0241034e52f8683100e061c06983a8811306340d18088835b293c06cc05712fe06b2069cac5031a015a014c8d911ba236c01488cd0002232c46a87c908ba1eb40df80d311ae03640a5814914c6103c4c181c1843e060206cc1770ebe004404080d8837f232c46988d1154a28920d6ccdd1799068e66d81a2831b336c5e6418799c606b20becbb7041905b6355820c82b3137c1064145976e1fca09bc6ab0fe504ae5a58706825312c4356412389623122090cb551891041e0cd81370255001e00380a881bf16340a240d581be236a03ec07d11a1004e08388cc801b004c006409f87de098a04bc37104c5010e5618042805f00bc46540719196234430d87ad08561c6438a871701ca2fcc2c980968053235404f88d30002237406a871300e2233c3a78c3d16ca295c2e480550c7a2c942dc881106e2236406988d706ee098c26f8c010a9632ec59788d10e4a2bc446d8ce3199600940718c7b15be0b7401480f505ea1fcc52a8807035a0ea402b868f19b62b1452f8a7f188e0cfc368810b1676242c0a18125024e0ffa071c8db03be038a06ac0d5013e234c00088dd11b2034c46b88db03be038a06acc7b18a601c4467874f187a027c5b28a570b92015431e8b250b72) (ReplayFast.packedGroup 6 0x1e41c687b7015e011427a85cd0e8a1d0c11a85c1033616740b5404583ce1f8465c80d314fe1714022416b8be22012063c00f00ba1594004851911b6237466580bd01ce014c4228af101922cec005898710a21d3c5f68c7b18a6171460086ff0d2a053c5b28025077a1fac46a8c3d05d61eac5d7830d0f46031c52c8055023a07544088ac104f605f40a68cb901a6080c62d8b39131214141d783f2829b060c02984f50fc20eb405a86c90d9608cc284852f033617c4429405d829a017446e814300120db411188ac829b0534004415387aa07920a6c851040a235209ec8dd11b61dfc51e8221043e0b1c09e4013859e262c1ea8129010e11ec4668635002504f64c1858480bb0024428805d11aa0334102412990a213b44d685390682019a074c14b029203a2091c2cf0cc6095c25b884504da17142a140e982d22fea04ac0950a09033643d87ab0cce2ada02ec05d11a9029642f83ac80bb017434a800910a221ec27686670c721eac4638991042604e2038c59302710176004800f00ba0294004800f00e20172052c8cd137a29bc004800f11aa2fb457887251676002c59286550b6e1f9403788ef16b21a0442884ed0e9e31ec43d87ab0cce1b8c1c68a59069a1b3c0d580a50f562144333838d04160bac463885f0d320eb2052cb250126314c56f83f1023204a40b6891b14be1a0c066838f16ca165c2f485f905e60292066cc530246316c058cc53149e092c0c383a900ae063405883f7176901765f687251676002c59286550b6e1f9446a86e314b201544778b590d021eac61e81830126314c42884ed18f6042c367806902b2000c3688b650b2e17a445085f9114600ec2d5805d0af60d842e88553061a1e2434640039996236462988dd11b62fb40fa8c5b0406297c3418807030e0ea402b818d16be293c4b680030dfa17141d04071801e01da004c009119d008e31a899e80132fb4066800f11ae2354011807111b6051c5b28af115be0d8c1cd820f077a194438980bd01ce291c2b98cbb18f6237409788cd14da0024066800f07d618d40744009963a332c0958811187a2c9434080f500d202bc00480d3180229fc37f8aea825f051c043810080e3236c46780cd11aa003c2b280710bd217b42fa85f9025d01c601188d5197601c446b412f842a0e72080c1910286242c1e08341132d01c63d58bed187a24e434a8070819b233c46d88d50202148c46a8023019a235a096c7c10d2a1eac016867910ca2df44a241018202236a08fc3b3148a27ea066c6950f5623740a1838113f6088c2028221043e0ecc4c1816f1216066c46687c907d624ec066842f128a16142c089668203233c34a802311aa1eac00781010bd217d42fc88dd02860e044fd8223080a088410f88470272260c04b4101987a1a5437f802311aa1eac65d88d717da01c204bc42f0b020f92038cb65001e1d3c6298c7b15e223740a18381164a27ec11186550442087c1d9898312161ce456f88cd14da054c0388077163a27142dc80f51022025c08040e18f561a6432d8b9a8047008c46d40c188521eac31a8a93156620cc1c385931636039431f8a3c815b27fc2464089829a05c2036cc5301b22ce46648c5b0a96022201ec42b0c3601b2011cc3d17da003c57887251676002c56f8363119e1d3c0c9863d03aa1f9446a8cbb11ae31ec060870d0e26008c46a80c10e2630f45f6800f15e21c9459d800b15be0d8c467874f032618f40ea87e50f5632ec46b8c7b16f2233453789bd012a2c745ac868101c201a40578a55023e33242a5869510ca00b429187c10cf22df45b2894500a6200432980ad147200f2056ca59077e04641768a7f14be08fc0c383a900ae063405f8a4f0e162c941c7402391b2332c2a586950a462d944088681015a141403480af01a62c940118a7e815b2bc456f8363119e1d3c0c983f3012a0b7453780ad14b100a63408028823f2fb457887251676002c56f8363119e1d3c0c9863d03aa1f945bc8a6f012a2d643408713187a2c740708069015e32ec63d869510ca00b429187c10cf22df45b284d301a629fc13281f481c3233c3a7872516761b3c5928b44818330f45f6800f15e21c9459d800b15be0d8c467874f032618f40ea87e511aa1eac65d88d718f6314c59288ef16b21a0406088d7187a2b7c46788d50f5632ec0078af10a021a5403b8865119a29bc4de80e1199203fc5b2859712d205ec45085ed0bf215f42ad839d027215ac43f88730972096410440e197da1c9459d800b06c61d3c0c9863d03aa1f9459288ef16b21a046298b1d168a1b3c0348159035631ec06c81190da20fc45b28a5912d205ec45085290bda228c1eb81a7036a03840db40c18dfe1a5408085050d9e2d945a2810b0bd205ec58e8a5914de10ac22d80c11289040646c854b19962374034815901a6246c1018c5b1672262460085c505de014c00140ff91ae152c65d8c7b17da1c9459d800b06c61d3c0c9863d03aa1f9459288ef16b21a046298b1d168a1b3c034815914aa1b4408c82ed18b6080c52f823f030e0ea402b818d017e293c4b686fd071e2964215861b148601b42c98b1b02ee1332036cc6718d21dc434a87ab11ae1c6c001820b019a01b41684089949e08fc05f808881b3314c35a816d0147314c04f8c5b0dfe2ce204fca5518a6080c52f80d3158a335c66c880d1076)))) (q (q (ReplayFast.packedGroup 6 0x26f4157800318f61d3c15880331992152c00a862715be2c745a286d1167e03cc62d821914be1a0c04a88650c9a067c34480970a0e212c182807910160e2c303409790ca19340cf80190d12141c181884b10160c1200ac0c70006003c07883ed0c0e01e400783e30e9e2c9461e8b3b0e4a01745b28af1041a01bc0ea881105ea1794304834518a605646008b910dfe1eac0018c7b0f962b7c58e8b450da22cfc0798c5b0432297c341801900da005465d4033801e1d3c0638b25187a2cec3928a6f00ba2d94578820d00de075440882f50bca18241a28c5302b231ec04b862715be2c745a286d101e6314c62d82b10cba027c017800919761a244288032812f0ac4007850114de2374001831d01e20fb4032809710fe21cc51e85530292052c1ce840f14d1025e00780f107c61d3c0638b25187a2cec392805d16ca2bc4106806f03aa204417a85e50c120d1462981590f5631ec3e588c315be2c745a286d101e6002204acb2500da02c465d80a90dc6296203cc8dd06f621fc20280ab043e0daa00cc7cb18ce09d41058b41003224b45158035081500ce12085788013314c62d809f005e32ec010820a8007236c34a88dd0006050c01988d50f56002400782230f32179c2f585f70be6233c0a388d511ba050c11187ab070227ec202821f0442211c4c1842f012a2512001c6950006235c007803311aa00242918b49119a233c315858d11ba14744cf885100f1000e34a88d50006003c01987150e2e21f452288dd0b1a1eac04b88d50006003c01987150e2e21f431587ab111e0e8c1f1809d119d025e46c817706f605a45f988cf02f6185c04b409d8c1a05ec270894501d62ba2001c695001e002446a87ab006618ac2c587990bee000c46e8417011f1b7404e400397da003c57887251676002c00480331412296408e805503aa1f9446a87ab0b5a12bc53788cd137a02bc5ac86810f32179c2c58c3d180209ec37f87c10f4a1f1c6298159164a028436789891672000c37f8c3d17da3004392800f15e2002446a87ab0b5a00cc5048a59095e2cec02a8a6f119a26f4057858b0f822c9405086cf13122ce408e81d516b209ec6298c5b0432002c3f2868102b231ec52f868315821e642fb847d0bce18ac280807f111e21942af8cbb07c6029c036400391b2152c6658c5318b60864592858d0e4a2cec3d58c7b01a600bc65d864d045a21ec429808f030a2fbc00140a798ce31a4105876d04562ba2019c8dd11b6002446a803302860e0407287ab0efe087c11089830e72064446686950b5900ce46e803311b5029661e88d51236080c149820a812b16042ad403391aa1eac4678033014e0bac3338851012a0e3438a80a4814f2d940078af1119e2b7c1b1839b0ca207544088bed0e4a2cec07488d501ba2c9447785050356002c1de86810e9e30f463d8cbb00ee233453789bd01fe2c746648b450236036204ac8d50f560bac43d866710a20084070838d014900ce5f68b65001e2bc43928b3b00160ef44678adf06c60e6c32881d510221a043a780e918a623543d58c3d001200940198b2511de14140348159012a1b445a2810b163a2964537845d0a1d00ce6658bed15e21c9459d800b077a233c56f8363073619440ea88110d021d3c62988d50f5630f463d88d702ba21ec33384ed10a229641c682dd07e614140348159006603dc38a86950352231c4dc80a6812b23642a58ccb18a623543d58c3d17da31ec0fa800318b608640698cbb05d6199c42886950a820e340a6830c806732e446b8c53130e025406982030dfe00cc62d40f791aa235c43d866710a21eac34a8b9a81df233c1ea856912060322074c009018e2352064c153119d0116467874f119a29bc4de8044818f1f0434a87ab0e1a1e82057c15b138e0fca04bc0970271029e30b82ce801300244674089891e022204ac9311136171203fc323021d01e634a88d50cce1eac43d8b9b118a0c34522899d0cfe2704214807f038e00c43ce8a450b8e20b427d88d9018a07240774063801e14040748047066613945454047919a0d5c46d816101d20ccc19a8047161d01765b28094808b2cec5788adf02ba0eea014c437032e29c4260400980520114004805d10a213b446e8079025e2334031807901ba2352031c8d510f6199c44d84b70452148c46d800f004a237446c8143061e0044110824d13060b84031833316c101e6022800900f20172014c045001e01742b288db001221442768bed15e223740a188d5187a0bac43d87ab0cce01e465c80a7113612dc31c88d904520c3c00881770442260c34b86950766019c52c8055023a06ec01485ed0bf20e72014c8dd11b6050c46c830f044200444c18ccb18a6261c3a78c7b16ca242c1de8adf100a23345368b1d11e20fac3e48b25025603d411d88110052224c633823d05c101e646d88d50f5621ec17588dd0702050c42884ed001e04f43bf83550442087c16082c70d2a047c4c1830d00ce0c4c1998079114217d4451844a80f31eac34a811f02860e040728851121613cc40288cd033623c41f587c903e2142436f850301ed0116007805d0aca002428c8ccb017a039c029884515e2032459d800b130e236c428874f17da31ec46e80c7173a2d9401283bd15be05741b18a590736047416e81d507e60a74282868111aa30f4175887b0f56199c386871300d2) (q (ReplayFast.packedGroup 6 0x3ba003c0070012000c46e8143063a161409381250211002600788dd000e050c11187ab0766002400187c907d6233c46e814304460c741c089fb080a087c1108983121618d4033831303720ccc51d85130a121ac4359853e80132374003814304461eac1d988cd1216049c0928108800f000c0078007001a291400a81d7063a002446c8a6905c900560eb831d11ba01442ee81c3082e29a446682ab010e23742c2831501f2260c1948335147a01ac1af89f301a2045c041400d800e0034007800303ae0c7446e800911b201440e184170c6a1eac2c28a69024e049407c88cf0abe03040e6890107fa28f44c5850b10fe19841218387006212342518764801b000c00388cf0f56002c54d8003063a075c1bb831511b20ca419a81ff0402140418e88dd0b0a049409388cd010e00641fe81d915761774041835f13e5002646e8073024a049c1fe802e800f002446e8003001e001c00688cf0e2e1c5418e847500ee23c406288d905f62bbc00a8176801b1c343c58a4511ba000c4668087119e0f1c06282fb003a23640bb814b081e298c0c080f8800f2d9400780071746296431a83eb0f560ecc467807711b2332c0068c0115e22e8c52c811d00aa07544088725119e1d3c59d8adf05ba0fcc2828b910dfe172430487eb0e2630f417a814500ee23642a58ccb18f62c9408586d101e629fc0698cbb10f6106c4f487490e8e016c5f184f5088900363928b65001e015400188dd119e1d3c59d8af115be0b741f985050a9604740ea881118021bfc2e486090fd631ec6298b25187a042c17a86d102b203cc62d821914be034c3418cbb100e21ec42889e9030e22b41d48057031a2d7c5278c6715e609dc3b6800d134200b2020c45300671114019402d81de0b3a003c00f0f560ecc59d88dd0e4a29bc02e8b6515e2083403781d5102230f417a800315be2c74467874f18022e4437f85e50c121fac46689bd18f62c945a286d101e62cfc09b80070e2629fc52f8683005a2364665854b01a6201c65d81870d2e0ea452c8057015206343858ace800f300437f8b65001e29bc03785e50c121fac59d872500ba2bc410681d510222e4461e82f515be2c74467874f164a2d143688b3f026e03cc46689bd18f6314c62d821914be1a0c00e88d91996152c06988071976061c34b83a914b2015c0038040805b1f0446788650cf200b40d786e909ce159402986b10d6608bc29c861f06820222020cb5f031900760078b3b11ba1c94537805d187a2d94578800315be2c74467874f164a2d1436880f3041a01bc0ea881105ea314c62d821918021bfc2f286090fd62e4459f813718f6297c34188cd137a140400e8501187a1d3c60086ff00de179430487eb0e4a2cec63d8af1197604fc17588290042025447885770415007604f806d1992319c6348af30a9609dc11f81870752015c0c680bf000e29641eb800d0aee1af4105400d863a0d04534831303c60774196832706d625240b8400991ba1eac0048143044616b44db88cd1216049c09281088013000c006870d00121c5c38a8a45001e233c478801d001500be46e81c306f601cc093850a8017233415588dd0386075c18e8585142203e44c18329066a07f41008a3d06be0dca004c00f001a1c5c38a8a450006233c478801d187a003c00688cf16ca1c9459d800b164a19542db881106fe098c60088cd14de26f402e8b9105ea1c346298159001e2374392805d0e2e1c54478874f0dfe30045928a4516ca31ec5788adf163a2d143688b3f01e6316c10c802f18a6316c10c815914be1a0c3a7872511ba2bc42808577001233242a5837b0ebe02545f98593022900be46c8ccb0a960dec3af80d3005e2fcc2c98cbb022a13b442880c8803b0c7446e82e50082236417d8aef0ebe0056141886a8013028c09f8008801b003c3d589b70b5a1e84001831d002a075c534801d0b2623744668417038628f4047835f0336110c1c88739001a05d200ec7ab136e16b400a88cf0f421e6415787ab11ba000c20b8018801b260c024800c803323740e1831d03ae29a446685851422049c09280f913060ca419a83fd147a003403585dd10fe0d7c22889f3074e026400e81d1020d005661e8b65001e1eac2d68a6f00de179430489b716762374392805d15e208340ea8811068a23344de87a100060c7463d82f5018e1e946298159164a00542c98a3d119e2b7c1af874f163a2d1436880f30032003c59d872500ba2d940638b2515e22b7c58e88cf0e9e2d1436880f3041a01bc0ea881105ea314c62d82190bca18241a2815918f6297c3418c01167e0ac43d5807b172221943a787c70dfe1c9459d8c7b15e201342c78c5302b21bfc63d83e307d21b5c58d8b890ca632ec03680a3041633244008052809b03c40cd86270be219741f2868b0416025200cc8d91996152c008875f0442260c39c804d033200bc189832704e5005646782b1001e1d3c00a88d90a96332c0638b25187a1eac4db8b3b0e4a16b4537805d16ca2bc4106806f03aa204417a85e50c120d1462981590f421f1c466800318f62b7c58e8b450da203cc62d802f043219340698cbb09da214443d85cb0032141c019c3d50d8d005646780c7164a30f400787ab136e2cec39285ad14de01745b28af1041a01bc0ea881105ea1794304834518a605646008b910f421f1c3d286ff119a) (ReplayFast.packedGroup 6 0x324091400596be001200cc8cf132e00644cf401f800602444968088802f233c1f2858101dd00565788adf163a2d941b188cf0e9e064c59280f480271eac34a801680231eac34a80230f922a82006c3630326194459285b880131474466830708ee1a7c34e879113b5001e0af88da800b0204406813f006d000e46780030012001c46d81d711aa001402f800b01ba2362005c8dd11b6050c187832f0022088425940098006236c46e800d000a050c008830f0442260c13083330012002c27680070c1a003c28e88d510f600ec00a814f07ca00aa006c00911aa037446c400b91ae0026467800f000e236c00288d500061474306800911b2237446d837706fa050c187800d00260884603896313060644531810d02aa1c42004c00f000e1474315800511aa000c4328a2d069224041f686070b1a23740a1800f00be0e040848141080a04940818c070c2e2a6426c400591aa00142918006800b009400388cf0c1a2354002887b09da00ec2c687251676000c01c8c7b001e002c46788d500120012005cccb005a23741bd8c5311b62bc44678adf06c60e6c32880590a3a1d3c3158c3d11aa024c0058377001a2c940bd8435003e004c3218a5916b2156c4b187eb0216082c4de86cf0262059448d8a5f0d06201c0c383a900ae06345af8a4f18b603cc1f8851314dd00b646d88cf0c1a235443d84ed0076053c01588cf0a3a0f94482829b0b02078c092816907fd00ae46d88cf09da235443d860d0a3a237416786650d2a2144116857b0316048c2b58567107e12e2012c8cf000a236400488d4802b0c8c306851d0c56163446a802b105204ea004c00f000e1634179807e800b001c016802511b6000c46b831d00120e7c00388d5005a003c467871d0c560054002833304c204940b483fe800b003c003862b0a3a156c00188dd0e3a00540a7858d06f6003403c850b06d6185c127824904420ff4167898305f603ec002866d0812272c1f683eb14d500b646e88db0006235c18e8009073e003c00388cf0a3a0dec006801312c6000c003803911b6235c18e8009073e1c9459d800f15e2233c56f83630736194402c8b2511de2d641318c53029e152c65d851d0e9e18ac61e88d518f6156c1058131005a000c46e88db001a0dec003800f063a0e7c0a7808d0a3a18ac2c68141111e0fb430380790a160dac30b822107fa0b3c4c180fb000a0c4c20482db01861f8c0ab80bb01f900b666580d312360bd4367810b168a296458e846914de104c3e480608027237446d831d066621ac13081e30025002646b88db00060c740078007119e147431588d511b21404432834912020fb40048a2d01be1c745bc8b77111619c446684410eca09b4016858502c60aac471402d91b6181c46e89070d422b0c2ef82fb02d2058c1fe825311c5002646c800f000e233c28e8865005a236446e88d711b6000c18e8007011a003c467851d0c560d241f6802f03ae161400481c305560c544f18163147a0ca419a806b06b60d7c06b402f91b2003c003862b119e14741a483ed11aa183448088db11ae14042af80a70ada000c005872516762bc456f83630736194402c8b2511de2d646298cc9063a32ec3a7858d187a00e463d814104c629bc0988b1d168a1b3c0b2891b01a60c24269803501b6013c2e7842903e60b32016c2e51199002e46d800b180100ae4b488d510f618ac432807f12021e9c38b821b034a2dcc167866f136609a43b987790a850096466847711c1001e00388da803f2c94371808b04f100766298c3d026a080a00cc19b0781005609381e30a8e0052004c1c30012076a00ac2d50c0e0fb428484fb0085004e09283fd0a15002e1bb88d905ca002a006c1dd0381001e34a800711a9002607c802a800f233c46e80090286001c46b866710f61eac00180dd09da214446c818b06fa03944f48979117a09bc4c5802502520d9c35983d5059e211409788cd001a075c305839f068207e40bf80b6801b28ec1f5833318261d32004c8cf000e000c06e88d90012075c197839f090e03540fb80148013001c46b80dd11b2332c65c87ab16ca000c63d800f002618d41f587c9004a0024066800d09ea008c284833302f100263e483eb11ba0064629872515be0d8c1cd874f16762bc40ae8a5905ba0fcc2828c01023a07544088b910dfe18243f583eb0c6a214443d88dd0b2605240a58617081e2c9408586d1037e2cfc0be801d130e27540048512803b034c49b80a480331d7c008822113060984033899b0d6626b2009c6ff1802001c46b80dd10a2332c007874f0e4a2cec5b2800318f62bc44668a6f137a1794037820d00ba18240ea87eb10222e4400c8713019a01140df8b3f028a004c46b815d14b22b7c37f8c01197223740a4814b081e2c9400f812114fe034c4c389d5001206ba009c8d7019a1c3446e887b01ba236442886670ebe004411089e913061d6c3a587490e72004c0cd84e88033314c00788cd010e2cec46e872514de01746008b6515e2083403781d510222e4437f85e50c121fac4de800711ae21ec06e88d919961d3c3338cb90f5631ec56f815d008a29640df8b3f02fa006437f8c0110a221ec2c98617164a007c0908c5b0432034c4c3803313a900663af8011044230f44c180f300ce316c4d6821907aa034c4ea817712f100565d288dc801b2144020400982ce))) (q (ReplayFast.packedGroup 5 0x5e00188db002a237426d88cf11aa04b40054015801e233c00580771199004640187fd016a0eb2006c91115f60b14104400b8006002400782a311b607a446c832f01aa024446e800b043a24441bd848703a6012c2e2811115f60a143bd807502260adc147809a8013000c46d800f119e2374004850100ee233410e84db054a1a54006858d0c5614740a780f10aee0fb41a988d50f5625140de86850271003646d8003119e003c0048077119a237426d86ff18022bc456f83630e9e064c3288a6f163a04ac1078bed0fca1fac10e8091054a1a544de88650a021c945b2801510222e444c48291001a242c5928b3b168a1b441d0812111aa30f43d580dd026e1c2c10c801111aa1eac48588650a02233c44586790052006c044861f132e01f428f851b0be22eac58d840114e2196c3a586028023314c37e8b8f0d06004446d850107c615dc4cc80f114d228bc0cd81ef0209004600880e70042021465d823f030e0ea402b818d158a02fc664825502662b4452c8593007900461058255000a33240558ad110fe01c2006cc01001e2bc456f8363119e1d3c0c98651001201dc5378b1d02562d9440888db0e4a233400a8b910006237426d86ff17da2624148820f0fca1fac10e8091054a1a5443285010682049c092857711aa30f43d580dd026e2ce400888db0006233c007800900ee233446e84db11aa0d0404882a5119e01dc46685d7025a0fb4080800d00310046629801d18b6009c59d8b25168a1b441d086fd171e1a0c00882ff0d160e6400c83ed029603e403281510f9e06cc2034011928a082c12a800519920ffc03c8b1e801b164c0654009919e003c006814f0a3a163446e88d900060dec46a8011119e003c00688dd11b6236400181df09b6002456881690a8d004634a87ab15a2033c0b4887f002e04e2006c8dd11b623641bd8003019e21fc568859317ca233c46a861700461eac00683411512081403e8a2b0a5e108c24588f0801b008c37f8c3d180223740078af115be0d8c467874f0326000c46d88d915a206845f68989167200345b2881105ea004446a87ab0d2a000c46d88dd15a2164c1bd80cf10fe233c30b821d13f62f943e08aa109ce007c464807d0b96049c31b861d15f619a40c781ea8023314c62d8219041e0fbc1318b9111aa04dc2c9837b019e21fc30b821d13f62cec5928be519961c940088013132e2334537861b137a29641e18133171e1a0c002402391ba003c467800311b62364568859306f6033c43f88d50c2e2f9407184db051a235c46682af09da0fac20980230682146c60288f115122b0c449865f047618e2011c8d7119e236c011869510a2) (q (ReplayFast.packedGroup 4 0x233c56f83630736194400a89bd000a008446b88dd004e136c10e8b2502f62cec2db8bed177217740038b650c8223bc14388110a0a1a040d5806900261c9446d88cf0042235c5928adf06c60e6c477817b16ca141465d80e7017a134c02980ed0e9e2bc41a08127132e003430d8cc914b2042c368811903ea04dc00b8635082611d40088216802f29bc1c7870b04320f6c40381870752015c0c683f91589004e2da8585066a25cc4c94005802a233c004800311b62354005850103d2024446e84db043a2ee43d580dd051e0a1c01385dd000e006446d800311ba003c467800911aa002c06e81e9000e08742ee809117720a3c151800516ca18ac0b48163033a1dfc220837900ee2542002c8db0006005446e84db001e233c00488d5001603740f48341002e314c10e8127001a332403b801311b6000c00a88dd09b62fb4392800911aa233c00580dd164a003c56f83630736009c59d88ef0a0a30f43a78af114de2c745a286d103ea316c32885b716b201a408c80a5041e1f943408159012207a410e8bb9137a0a8c28080b90b9e082c5ca8683000a095437e838f14b205740598cbb158a20340c383a900ae0634184803f02a229ac22085be803316d42c28a89066a264c4a48189091e0ed40b9860d0a3a011c03181cf124219843c687910159) (ReplayFast.packedGroup 1 0x234400188cb00020012001c0030b32233a002c8d3154a2892001c0090006236c61e88d5001607a43928091001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080000000000004000004009000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080000000000004000004009000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080000000000004000004009000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 84, 87, 98, 122, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080000000000004000004009000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)

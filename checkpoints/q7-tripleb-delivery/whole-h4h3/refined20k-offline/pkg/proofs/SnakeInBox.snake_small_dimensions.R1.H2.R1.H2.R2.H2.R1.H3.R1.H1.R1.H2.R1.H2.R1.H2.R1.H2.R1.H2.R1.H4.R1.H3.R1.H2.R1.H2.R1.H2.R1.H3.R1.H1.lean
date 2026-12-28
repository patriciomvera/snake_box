import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be33c4f88f)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x5a034)) (.fork (leaf 0x15629451883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12d82a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728e3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x116a2b)) (.fork (leaf 0x106a0b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x109147) (leaf 0x17e2ec5b8b3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe2dbe24e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc758730c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf23e2)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11b806)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xee5d53a8)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd65a5348)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x1328b4)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x110619430))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2ec4f89b)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdfdb836e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a473869)) (.fork (leaf 0x10d18f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc3d802fe)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3785f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb355f2bc)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149862))) (.fork (.fork (leaf 0xea19431825) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x105603262)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcb58f240)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf825e)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbc5712e0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12581a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61cc35863)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc4f897)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdedb624c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf85e925a)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021f42e83d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb155b2b4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd159b244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10616f) (leaf 0x103e00260)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120890)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfedf625e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb956b236)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf05d9256)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644a889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd85a9248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a26c4681d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe0dba372)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3b47586b)) (.fork (leaf 0x11518f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11f88e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x10e1a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfbdf025c)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb5563234)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xecdd2254)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x10d197) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45288d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x106e06262)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe65c5388)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcd593242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109151) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdbdb035e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc4087f)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3544e895)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xdd5b3364)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf75e725a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x10d1f7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122894)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x13a2544681d) (leaf 0x14585a))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xe35bf24e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc8589310)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12f8ae)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb8569236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b826)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644b889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124898)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10960b264)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 6 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17a2d4568a5)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe05b9370)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c54869)) (.fork (leaf 0x11218f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4d82302)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef25c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca38c52865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb4561234)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12a824)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x123896)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x105e04406)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121812)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1005f93f0)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xbd5732e4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12c8a8)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdb5af24a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e440879)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17a2ec4e89b)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf95eb25a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb255d2b8)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd1d9c336)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x10c16f) (leaf 0x131832)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10f1f5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xca58d240)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f725e)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba56d236)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf15db256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722844c889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd95ab248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x20238440861)) (.fork (leaf 0x10e1b1) (leaf 0x63e))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x105147) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12789e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc6d8623e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3a472865)) (.fork (leaf 0x18622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xeddd4254)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x114197) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd5da4246)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10760740c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10817b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe6dc638a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xce595242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf55e3258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdc5b1360)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3344e88d)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10d613266)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d44e895)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdd5b324a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d86a))) (.fork (.fork (leaf 0x107169) (leaf 0x12d8aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43a85d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc8250)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122814)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe37a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c658ab)) (.fork (leaf 0x14224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x12f82e)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeedd63aa)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x124818)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x108e0a264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10c175) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be36c4f89b)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b924c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc4581300)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x138840))) (.fork (.fork (leaf 0x10614b) (leaf 0x11a804)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xeb5cf252)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123816)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x105e04262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668cb)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xffdf83ee)) (leaf 0x1111d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12c828)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12589a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c4e89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdf5b724c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xf8dea25a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd1d9c244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x108a0f) (leaf 0x103e003fe)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10e1f5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe3dc037e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc9d8c240)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb9d6c236)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf0dda256)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1b23542c855)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x109e0c416)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac568ab)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12781e)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc658523e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x10f1a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf03de)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xed5d3254)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x111197) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd55a3246)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xba15426845)) (.fork (leaf 0x15a2944682d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x107607262)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe6dc6250)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x154878))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x101dfc260)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4f01e)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf4de2258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdc5b124a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2b44e88d)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3545a895)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12681c)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf7de825a)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb0d5a2b2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1111f7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431843) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd0d9a244)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1035ff3fc)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x202384688a1)) (.fork (leaf 0x1021e43a839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668c5)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10615d) (leaf 0xe35bf37c)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x120810)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19222424809)) (.fork (leaf 0x1131a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb8d6a236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b8a6)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622b454831) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b414)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba24c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x11318f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11f80e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef3dc)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f871) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4d62234)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a8a4)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd45a1246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b45582d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106605262)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5250)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121892)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x130830)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0x107151) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdbdb024a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023f44087d)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba36c4e89b)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb824c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12e82c)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda19431845) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd259d338)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcad8e240)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xff5f73ec)) (leaf 0x1e636c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd9dac248)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1cc32863)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d418)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13583a))) (.fork (.fork (leaf 0x107147) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe25bd24e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc758723e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xfcdf225c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb6d66234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xee5d5254)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x115197) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd5da4346)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132834)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1478de))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe75c7250)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xced96242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf5de4258)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdcdb224a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3345688d)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10d613424)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ba135c26b04da11722d5cddd1bd913a62748c6c8b5313a463545a389d231a22cec4e918cd165e2748c6488eb11d45bf459588ea2df22c8c47516f5163e23a8b788b1711d45bb449d893a2dc22c3c49d16dd160624e8b6c8aff12745b54573893a2da2250c4a116a515c62508b508adb12845a7456b89422d322b4c4a11695159e0058b428ab7132c576455989962baa2a7c4cb15d115062658ae68a47128c56544a989522aea28dc4a9157112b62568aac89c712b4555449f953a138c24f8a8e8a33138c545450f92ea1b6a283c9750b2d123e4bc848e843725dc10d407d92e601f202ac97700a914163f18a350fcd13c64bd8095067203c2277c8110fc10a4e149845889db118c25e8799096103d607a897a89d731fc3778c8089d331840008c6289cf2d542c98b5689c3062c4bf414192ee04fc0a044d392f603c402d80f6898f118c3cb87af130e01e403944af9096213422d44a795862b14252c4c7130102662698099130512865a38465169112765b28b67027f25fc09f85a31305126e5aa89cb16ad11d65b9846916e911ce282898481df2ccc59889c5160d03b658d80ed1639002e0058b2d16362c74113800b0982132c59680ef15ba2bb457f800b0996128c59680ef165e2c4c58a8b0715f62bac2738ada844f2bc44e18af281df2c7458d8ad313762b52005c4e901de132c57784c115c212bc56884a91582089c23a849b093a1284239800b1bd637a4528400b8016297a239c47314d912862528a76893b1284542449b893a2a5223ac4751549089e2538ab281df132c26084a3095212b45818b0515e22bcc5768add15be2b4c56a8acd15762ab4077849f09362a345478a8914fa089c53d40ef953a2a5c54c80ef09c113a626584c109462c5c58c8b0709ca2bfc5768adf09cf2b2c56189b5158913965838af113822bca271c4e314f2118453d44e3893629f2270c54112f5132e571846715c9130625184af159d128e26084cb0946127c24d8a9f15422a645468a8f151229f41128a7a899712b455744c189522af2257c4af095a129c55844af89522afa256caa700062aa2254cab508c62ada253c47509462a8a23ac49d08ea2a4a24ec4a1093a2a0a250c4a5094229d2252c4a5094e37a46f38a4e894f002c52e44a588e629aa251c475093e2a4223ac49d08ea2a0224ec4a1093a29ca250c4a10946379c6f28a4c8947002c52d44a188e629a224fc475093629fa23ac49d08ea29c224ec49d093e37946f18a4a893f002c52c449d88e6299a24dc47514de126c24e8de11bbe291a24ec00b14a9126e2398a6288eb11d424d8de31bc2292224dc00b14ad11d6532847392ee2982005c97314a5002600489f9001511c600489f7001511be00489f5001511b600489f3001511ae00489ed0015001e00489d90015001600289a7000d11a600289a5000d119e00289a3000d000e00289a1000d0006000899f00051196000899d0005118e000899b0005118600089990005117e4bc8975132511764bb89731321116e4ba8979131d11664b989771319115e00589710011114e005896f00111146005896d0011113e4b2800a889b258c005444992c2002a223c95f001511164a9800a888725440054441929e002a21fc94d001510ae4a5800a885323b4005442791d2002a212c8e70015108e472800a8827209c0054411904a002a201c82300150ffe37d800687db1be400343e58dee001a1eec6f5000d0f6e379800687b31bc400343d58d7e000a1e9c6bd00050f4635d8002879f1ae400143b38d6e000a1d5c6b300150e7e357800a872316ec003438d8b72001a1c3c5b5000d0e162d9800686c716c400343618b5e001a1aec5ad000d0d6e2d58006867716a400343298b02000a191c4f1000d0bfe276800685d713ac00342e989d2001a173c4e5000d0ac62718006855f12a400342ad894e001a154c4a5000d0a6e251800684ab1284003422f893a001a116c49b000d08ae23a8002845311cc001422788e2000a112c46f0005088e003846d0009088600384650009082600184630001080e0018461000107fe001845f000107ee001845d000107e6001845b000107de0018459000107d60048457001507ce227800883e3113400441ef889200220f6c4470011073e22180088397110400441c9887e00220ddc429001106c62128008832f108c004418187aa00220b8c3d3001105761e8800882b70f3c0044159845a00120abc22b00090556114800482a7089c0024151844a00120a7c1fb000105360fc8000829707dc000414383ea000209bc1f3000104d60f7800882670574002413182b60012093c1570009048e0a9800482430544002411f829a001208ec14b0009046e09180008233047c0004117823a0002060c119000102b608b8000815702b400240a981560012053c0a90009029605380048147029400240a18146001204fc0a10009027604f800481370274002407181360012037c071000101b6037800080d701b4000406980d60002032c0690001018e032800480c3018c002405f80c2001202ec05f0009016e02e800480b3016c002402380460002010c0210001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2de57880b715e505d60ba897c84971fdc2818504848b0914125845890ab02fc05e845890a71a24262852c90a31f8451887e6909f25fc09d8199032921364bd81e3009603c215fc27b0bb20afa424c34508b103de07b897a907722bc51988a89047208c54d454f8a9e2c92203c4071b6120e62038dae906f153c59344a7894e2b1a3efc7df15ad20d64c1809503c6070223bc8a9115a1bec398847690672604326861c884f235445884270ee520c66ca88dd1b2d20be6048651181516364c0864b0b1a18823e8cd130fa23452416c1e9067a1534079482b89a61172413cc4703d23112412cc17183230246058bfd13ae2fd2367ccd10f06334a351c5110ced1236343867880a7014c246897a8acf261c2ec8559930e09ec18982bc8a6b16c4367845e8327064c4bf4523921a242c4cb45179312083c202836689cb0f0c0b283a683d3261427281e912fd1396351897a8997172c2e6845a898326241a083af06cd128e23084768943046c0a78458893b260c2cf864b0c81126e3cc879508b503ee4bd80f5137203ea23ac2e105ba2652138ccd104e2334a076c7e514721f82005c49b104a11d424e84a916c612842ac85230016128c26084cb16862cc45a28af109ca03b45798b330a2e2b12076cacb15be03b45798af116662cc45698ad501d614d44bd40ed95da2b6c5758b01162603b459445238a462bec2b380ef161d15662b380ef0ab22c4c595800b168920962e78b8c89372e845cf8825171e126c5c8482589522d7c2c385950ae3173c5c544a98ae220942a78b2b0952156458a48259682153c5928b1b163a2cfc59989c71661153e2548b11161e1394256c49f15ed12a624f852315f9127e2a78825104e12a42568823093d209e2538ac8904b1f7c56c4823904625ec54b848d1531208e54b80531531206e629800718a91ffe6468005191d1fe664d871f19391fd63fa897b1a7e0cf469e47f59a7a207c69f46b19b1a230c6c7440793121ac46d684071b551ac6358898a8fe337342388dce8ab737540048dd68ab3148c580855b0fbe130456e45238ab21fc425385228fe31f7c56d45cf970226142e78b82838307044c147e992fe067402385c88fbf2b4c04b8ad48fb3332c66e8cdf19a2334c66289e1197900fe2428973007d063e23c8528831725fc0c5811f031d1f5e233845c8f9f086412281fc8d9f1b3c3a747cd880e23cc1fc47c98c9a192c2d847c7915e28dc45547c58c3e26023e1c89310f51eee6ba83751aed1ee63cf84bb0961199629b852c8cbb198432e86228cc3198433285b08f5f023422e46699812302c33489808f53262c47f8a3b120d0a4e1478292880f101c4c443f587ea262a3c7c98b126a20f447f415385a2054c16b45c78b8e261238bc55f08bd1c46388871708b5014e029897e869b26241d8834306cd0d2e1a6834b08b11e363c6878f08bd1e9e3dd89868ef310141a083fa8edf210c45446b984fe1ae23b5c80b102a265a2f6c7ad0bd91d9e382845a8eab1eac3aa47639b66107c6da47558e0a1f8a3a8c4fd0f5a1f8a358cdab1b5a1ac448a89868e8316c422f86c30e991ce64c2869d0c0a19f2397c68f0cf11cae4e681908cb319644cb47218dca1aec38cc887111a265a37dc841107e116a37cc5b10e911bde5de8bd28deb15842b186c88de7205c3f640f981f225ea378c7c3130d0f4e1d983d30e8d12ce25985f08dcf0dec4ca46e3926e16cc36fc875145621e236dcd9d08da367a368c7fb0da11b2e1a083f88d7b344c1728d148cb735d46bb8893112a117a04cc27f07e9025e04b809912f500b66778cfe8057351c2358d48805336dc3654027804e00ac014802d0006196c4c2897d11821fec38087490ef61a3c35e845f05d2140c29546d993ca0fda36ac34107e11b4e37483cf10ed196e32d897c843f0f2c10f46d18dfe190a366c9850a0619f21adc35b1b811b2e1ad8dbe8d6f1adc4c346c9926624bc4cb46c5880a0fe235ec97d0d1e1af2108c21113111afe49b859f10e11af62e285de8bc324cc35089668bbf25f42f083630bbd0e361c6897c87db1b941f686bb90e6291443b433b867625f2279c4f309611ae620283f2871b0e341c385dc828f0f2c0a346b78572277415d46b588be16c437e86c30e951ace4bf83c30b911ac66d5840f1b591abe3a38a2f0e890d6e6dd846f1b790cee19d835b0bb9182e3fd86428c13182c304845a8d5b16cc47f46a98e121f92323c7a90c8d1a9e3bf88c90e911a4641e8871126e02544c1465b930a1a3c12046478f4e116a0cac19512fd190e27c863d902e1f92318c2ff070a117a311c77d0efe265a30bc6e910e1183e2948a0b0a4d0db61b589dd06d918363b78a2f0ed9181e34782408be31eb430384fd096117b63d5845a8bd71c04456423792fa1a3c2e2823684831fec2818528846f25f424088c10bbd08c611b823108b108ee120823a8bcf244c48045db825a176617182df08b917260c7897e8b83002446f893312cd16f64c5890b125e16d22ddc65b0b6116e63b88a2b0ee916de4898917056916d6483898a8b672114423845a8b631e043bd845e8b5f1c6446d876c8b5b0f5422d8849108e262c4c4840507e108ee11d8458881303fc080845c852f106c1f74295852e0a5422c43e5930e1eec1f287be8513102430c428585120a1422c428b851a0a2c22c44ef8f22)) (q (ReplayFast.packedGroup 6 0xc323e3c5c511821f1a413c349080a0fea207c40f1311208e4be8037033a05e2410c5090aa5207e126824f08b1194e31186530b610f461ea83d110e1206e68e8d1f0d7a341c6788cf68fff33d468447f999ea34123f8ccd519d11f7e2718cc08f6732b466046db995a331a360c81b0ff11ac66078c248cdb303c61545db8b162fe22e7cbe517f116ae5f28bfe891b12345e945a7972a2eba2cbcb9517511506275882719ad13ae27187ff1985138e27584e30a82165c63b44eb89d632ba271c5a709c6208c61e45a78b46207c61345a38b321fc460845998b161f7c5fd458b8b161b6c5f3458b891a1ac45ea456980021ba43bb87270d81123624685cf177d1236246858b175512362b98569172d00964c2816502de12344be400d801e0034230804d04620092259c463099212ca26fc82109bd126641084988afb238c2d3449791c6125a26dc9490f65124e4a484da8877256c249442192b224aa1e5c9590cd90cfe4ac859883d725642be41dd83d6077213cc33f04f1020e19f808287070f2c1c14277879609da10ec42104390516210814480ff108403f40578876015a24fc49f10f90f6624f8b2107b2176c59c4573893e15cc2d58b22880f168c203486d90da101a473cd731b0123966b98d7e91c335c46bf48dd9ab2359a467cd591ac9233669785909197344469148c99a1e348a463cd111a4123166878d20917b33bc68048bb999a338245ccccf19c122d66678ce2915f160465c44e9986213a244bcc3309d122366038c1a910b301460d4883980e3072440cbdd17e1002e0058bca90ff002c5e4487d964215ca24fc87d093e2be243ecaf51619156e6e2855a8b2b370c2ad45879b8a37222b8cdc31b9102de05b8bb2895302dc5d8400b816e002c5da44a7894e2e6205bc87d0ae216542c380b709522d8243ec4a7173921be2538b9a8ab7371c2ad435b9b720d6a203cda9080d20e66d388388b47362c2d1486d9b12168a2cecd870b391fd66c2859c8b2334ec2c8458f9a72163a015cd3700561fd46a0402b8056352a413ccbf0fff13ac655458198fa16022bfcc7b0afd15ae63c856a8ff331d42a044eb8b2e1fe43ff8c7309d6320a3ffc7ff19211fe63fc8c9e89d3310c274451b9882146a28ccc3f0a31206e61d84e28b2f208c2cb881b1872209c624481b9036315a411cc23103f30343f8cbf70fbf2f8c36dcbd10d632eec2e7cba70b1715a45c94573966e0f622b4c5db0b9e162c2b98b59166a15a22e7c5cf1709176e58f85ab95ea2c221b3ca8906cd16a654383668ab716a42ad87f11ba5156e2ad8dda8b5316ac2d487f11ba116a62ad8dd88b47168c6cd86b11b25168e36d8da28b3b16746cc86b11b21167636d8da08b2316443fa8d448b2300ac6a7458f8b1e1fd46a1458f805635322c0c5810b1e13ac645458f8ffe32622c0c7f9194d15fe2bf858109d632222c0c7ff192d15fe3fc8ca48ad715ac2bf84eb190d15fe3ff8c948ad71fe465145418a8215ac2758c848ad71ffc64945418ff23282274c4e90a82209c62845419036317a28dc5a90a36209c627451b9036317228cc5a30a32209c62645199036316a271c59d09c6209c62544e390363162253c4a70b2202dc5ae8580894f173c5c443d987b2163c2bf856b16b50f662e78b8686cf15043ef84a70a36138c28c8822867b207c19e897a857b16c422f874d07b21dca0a6c14d1312261c0a1814f057a176c1b3412588ca05ac09e81248f871b943e144b780021c3c37486c08963118c25b84b090d718a4312887090d311c44ae47cf80021f3a039c4630162023c03947b988c61ee2365c98b080a1b2a35cc6b91315219e231809300e517c62318079050201ca279c46309e5178623185f0801300242f046a583d21a9214cc98b05320a5a432c5130bf213b2310c2db13720b5230fc52b140a14c2233c7e314261faa1fbc9810c42281c30f43f393160fdc4f483f286db0db44c440af88ce02ba1f7c3ef13150fe61fc898a8c8b19144c146418c82260a30ec61d1301186e30d898090c718844c0463f8c7e260a2f2c5e512f90ad615a898690c30004360482988da23ba225c471089519f633e89848cf319e44c247c18f82261a3dec7bd130d170640a85c08b4b04fc4bc85a483fb00040fe44d5812e25e426a44d7812e25e426b47bf8f7e261a255c003095511ae235882890bf0d9c4c4485d88ca0492159c2b3130d0ade15b898685730ae44c3485b857a261a15dc2bb130d2166231807290af11840124191832225fa1b7c36f13110d961b2898886d70dac4c4436986d226220afc46902bd0f5e23683d6831b06344bf417d82fa25f20bbc17712f9019e001806682e705cc4be417982f225f20bdc17b12f9160e2328582838b07144c141c7838e260a0e1c1c3130517762ee897c8bc7178c4be483788e2257233fc907131519ee47f898a8cef19fc4c246198c3226022b6c9051315155e480898a81e703cc4bd40f181e225ea1f8c3f1131515562aa897a8aa7118c25845518aae25ea2a7c55112f512b62a9897a890f19ec4c244558cee2612113c00908a900ee01d848712f902de2b680b7167603bc5988b33167a159458e8b21161612b4578847315e502de41b854f163a2c6c113854f163620dc05b84ad161a2bd42a087df094e146c27188230a322a1c4d58a88844f2c1c58582270959) (q (ReplayFast.packedGroup 6 0x298e23c84a294c30cf440b84d294bf1e5c52ec7f70fc51b9e6ba8d770f761b9a515cc090cc6302a2c9c5b3145504be097859312f928d60488858816302c4059845891270df422e88931469296e68e8d7b1a5635b42c78a5993ea358252bc3c309c1276e4ed82b894ab1454289845a94a7261c10689b2937f03c44df80f29483261428a8a4094a31bbc31049df85ae277c16a49b3930e216c4d982b6949f083422e4a4183f607dc5208984949b25ec525c09505ad292604a897a948f1a24262852894831a1c2df8678947f17ec48989089477181449b8908946f244c30c4a358006117a375c6eb10c106464bf8191135e064a518c5030ff61f8a175c68d05d528be46088b2945b14444bd46078902181a515c935121128a6030805f02f1289e33e81e9032928964be812f02f11a36343868d02ed288e04a80f2943b1b340f485c881eb03d404d80f0825f04bc4c44a17941e134c0a9845c942b24d432389088a171b3c66c44cf8a16133a509c9370cf5283e4bd80ff011603da38bc339012a0b422aec55d0e2d282e2db8a09841e2622502c175024605da501c6ff13f71fec3f249f9820604144ca415982b211724ddc713106117c604985f08dab262c20286d48d5b262c49b86ac919b14342e1848b08f90ace4c382b313c60ad2418c8170a221f82403c7fd067a0bc43f5480188d2117a273c801100e265a214c21108522182253c4e7174a25fc4be8b910342129c5d68bc08ae320c42b8486f93762332015c9bb00551b06273886e89c72584360436789ce25841b384e3198d15ae4b0856a8aff25842bf48af92c222ba254c4e70951237627384a6816f139c05b44eb89ce25841b384ea8fbf0d9c27389610fbd176e27383670bb5166627383670b3115061b384e712c2150467445a386ce139c2d18c24891b139c1b3848c8ae7139c1b3857281df139c1b380ee8b17139c1b3858b17fd2206005888090db20c443644079062101a2cec8310b391fd641887f48b5316a446e48cf8b52233a2c7c9bb0b1d16464dd8d310b2127de2d48d5493eb16a46ab49f389f613fc22d46d7900e20da108c6d70422261a4f8c987041e0c4c13d82b48f4f261c22d879f0d8e1e9a4f6c82517be2fa2331c6670cc6117a3dfc6e912d51ef63de8a250f7d1e7e3ce879f08b527ae4bd80b501ed27460c689d1032927a64c3827b0bb21ada4f2c8a50cf108e611c823f08b127764c383170d6d2766599856516610f664c38cf30d7a0f624e5c8110fd9271e3f987e292f320c46b7897911ce101c3fa89b986b620e401489b8938b236c43886e9138710a44e0c4cb115110a637e870308b5108e211842910f126de197827b05a121fe34389808017139c43f89c11746258c4db800a938312a4005496383422e3a2d4cd511086354a273c98916aa2d5c2d484e7130116a6097897c86cf0d9c24285a892c325844b18986937734d44048d329373372c2ad49b7894e02da47dc8fb11f221c2481c199120526d63fe831708cd26b64ba865708b926ae49b883d12111b0e36186e110c10f6e1ed8878934f012c40b897a934b0c5c186404d809a00be0178856929b129426282ba8abf157c23f894d1347280c29549a1899a253a4cfc5610ac6265a4ceca050de1266e25284c50d6d26661ff83dd0f79264e013804510ad26463a6874f090a230c0ba44f3899a13ca4c7c8a50cf521a645f8868870b18641c2861c931b00cc42b43db87b621c24aec983126e24f2137c95d0e9d021e137845c80eb021c03a43a9875226524bccd7d1ad235aa24fcba50b2d0f6667b8d071a3103be24f80ef07b125de452855692eb261c03d82e30d6d06865db81a1177125ce68982ef1a2925c64be845d11c600d40be496f92f60254078496d97c22fa24b5c6c710c125a6124824308b1259e244877092cb0d741c886ba92c731bc1088c7092c331bc36b8c7092bf025c16849578c92255a4aec9ff0e9924f64c1864b1279256e20480fc92b30e1c3e243d783520f5a4abc64f132d01d603a885892ab013c482495382ba26522cacd6d1af515c643687f506b620e42b880290b292546326845e855f1d24512874a855311fc3a482a9055e280c297494f8972154a4a6c47f0abe14ba4a5c3b109c9133e26785529293157c3184927898a1a4c294440f924e103c4c342a9855e0aa429542eb8c320bac3e240bb87de106c4c140b9817202ec22c41c5838a27340e34947835a06ac40f41df83be064a49ec59f0c89235646a893b916e22c249cc43f132d243e202890e82fb25f40bb89c902f9195e4c3820d05be216a329c5b10cae194a332c4bb0cca13ca495c47b0945249619980b5061916fe2e185bf08b511f623e84a2924711a42ec491f8a221a242ae84bf0ff614b243ec85510f9247622f85b10dca1dda48cc6870b8a1a02191c9870986187419187be922f1b1c25b41a78836107c33d41a38346069c2ec491582ca25f42e3872e922307a433e4567930e2624107885f06de049c2b3472b92fe1cac2e4490f881e155a424c3431091079620d89371305077e0ef81e51329241e4c388eb11c601ec35b4905805e02ec0b18856920704b40bd49019316106c1f788ff835a06ac22c48ef840e07f2476c69b0d0619f2475c199033a1762474c16708a907660ec867c90bb04f442e417382e6273c0ba48e38332067422e487d8666) (ReplayFast.packedGroup 6 0x16ee32e85bb0c45010e021885687e3262c1fc89d507e12c9627b855d0a652c8e1f28afa92a3192c4a84b218fee140c3f14089811203ca58fc83f0f7d2c66239867c957718741fb840f15752c5e0198ac09373217c4a9c12f0c3115063fb850313950e46281868086bb0d741c8887683630dac4a9885f03620daa0cbc98913160ff41fc819706dd13ae57c8aaf15ca13ac3f88b090a81101e3b1840713712c5660a8be10b9d2c4e46181769623205c38987e4961f126c4c34b0d8cda1462585c97d02560eec0ba49198d3a17bc48c4a9993161e5c54c4b0993c232f23b1c7631b6625046da47638ec6260a440caf917b22202412cc0310492c164c0877b0f0216c425f8b0395f62562580c1e90cf906964c5883d0cfd068e0d181a508e92bfe202898b081e243c522856c92b314b44fe8530906f262c33f88370d9118c61c8895883a719440e989828c27184c4298529053618c257ec16712fd2bee30c86310c392176095885c95f32f342868bce93db260c5fa8c0113d92bde4c5829108360fd64c583f507dd1c5608780f2844f1074113470f8e1e1c5422d4af593160d04579c98b08361ae2578c6b109c5120e4c4820f15e100f6241803d12f92bc6202836e95df0b644de82da95db17ec4c24aeb825a05e2574c45b0f422182573c41b106915ce2b98ae595e211cc57947eb97d62ff43f5450d8a1a261204cc41b01312b8e3f98ae18936119a56fc9f719912b76461836e95b710141a086d513aa0fe2383c7070e1a116a56cc45901260b421fac9ef07e92b5e2fb85f908b515ce2b980ef13b22c72378c9870fe61bc2400c6091309160e2e585828fa70bb43e9880095ab025c04a85e113052b4e377877295a304bc4314acf8a32304c61449e385a2278c1694a8990662a22566c12b10bd2b2e15a80a510b51466558851889c72ac4271451b9562146a44bcab1112d13a655884e889d72ac427547df95621f7a2a0cab10a8129be27c8a6e959313e43fd87ec9003200422e4ac7842a07f2562c83d1587236c4584ac1817e012c42b406f85061e6c4c3406d80da01bc0e04abf862609ec18645898b12289255ec27b050614122f3c98b0f2e179a556c4f70d121a024b6cc17104a20bc4b649ff92f6014407d46638cc626023c5ccd10f16334a3f5cc1517be173a2f2c7f30dfe1faa138cd751aee2254556408799a2334c13880868bc717944ff85e29577217c097c12f130113064c484c1075e049e093836e95731a5c30c4ab7802a004414a478d99a21e3466949c78e12271a4d5c5f5135513be38984ee956b103c202867e9567025419982d0956330dc34b8c34816f02dc5d28bac955f339c67282830f36261a556cd75112635da555c4ff12552aa627e84ec87bf103c1ef867e8bfb0c3418d8311132905a60b4804c8a1b17f44c045098a12143422d4aa7833e066c4ca4aa58976154a551c9970c9e246c30e4a1b9162286c4544aa192f60ccc2694a9f9722169c4be8bc1178606845d1859694bb126c52e4a9d84fe29e452e898695130e1422f49d78d8e126c43045558d3a13dc2aa47d19a32346c3e88d030ff122361418797130d06a66bc859c834b06940d485d8910722344418c09181630045fa89d717e52146141827b10a127d63f987970fd90ba629582e90a51258637f864f0f921dac3b84939889224e2467c011002a0a4c10c832f05a120ae239867883bf25fc17082dd11d6077a2d4c97b05260ccc0a9882a8b2316442d4456b8b22233a28cc5190ad512a62548bc4816f02dc5e345a993ea16a22c0c9f51ac500ae0158d171a5115fe2bf89610b0232ea535c57f196d27de2bf8cb4805700ac4fb458f9a5a163a34bc697130129962fe85c50d0e19e2425c209109610a251fc24508b2212453246d3868a2622191c32313010f3e1e786e90da6286443d49d18f2e28fa2c2c585130126761488a6a9207240c4be404d816601323dfc6fd0f7d12b627b869b0ac212b205dc5fb131617f42f780ba91db23b44c248218bf212f441049178f2a245a4ccc5fb13011b1641e898b10861b144c44929881e24a23d2c04b1511133e3d284ce91270dfc44947cf868609f410387ce8f7b1ef44c344b593a225fa1ffc5f3096a13242a943dd87ba261c1ff899d1331143e108850e80fb129403e45a78d82169a54dc71d0e36116a54cc9130ad92a5e2fd8556952b34ac2c74a93908620f41f84a91809e215a547c8ef08b12a3649088368b0b1614325886295170d1c1a48458935f25ec07b89af01f121be43788ce951302cc0b1802e950f27dc693802a950b1a3c53f410b821615944bd41c5838a260a541cb331662042c4ec897a8fc31c4c40b87e094eb29e428287f314e92a0634e897a94ff121c510867893c333444f08cd294fb25ec19c805101f129e63cd827f130d180e4c2871b0e3a29e422d86030cf129ee4ca83bf033e172253cc71b099529de4c284870cf207a451081c694eb09fc4c3476794621c2e385876694e7145428986fa8d0b261434c86850cf929c62e58841115129be40b87f70fd929b638088c3116128364c28455141a19da207c40f1301134627e84b90be61342535c27f130e1e6c1254a6993062fcc4178a6797fa304a3d0c7a10f4a116a268c7a509a2154a1d4c3ad0751209660c882517e62ff23bcc27f08361de2532c21904fa23ba4e3c797138d)))) (q (q (ReplayFast.packedGroup 6 0x25aa54ec40f080a2c8a2d2c87106c216921edc9510c5218941ed46659302200c42983ab0b961a24262852908fe158c33286a109961c1c36188b1160622fc45b8a9c967b1a7431d8635167a25ea5c0c6fb10752dfe45f8b7d916e2a8a5bdc941126e0fd2551caa313010fd64c5829107e92226444845e810f11a40434b79933e25625bbc8db0e1226145388b5b14aa29cc3df44f189e225ea5bac82f17e90dae1b584e28faf35d46bb865b06fe0df43eb4b0b9162235445f895695cb2c2c4bd47a795ca25ea0e8cc09181607443d34b7382c219825b8c8a915fa19844bf4b6f83c603c25b6c98b05222bdc480c901035a1282585c09503c626fa3dbc37d06dd185e3b18d5f1ab90f3e4c085ef0cfa1a641dd897f1616132c30b84b7157618741e7891b12421edc2794b0b930217bc23188651516189c55d4af992f625f41dd86970d1a2c2c0c18185164e08e2351c69d0d4522460cd8af8884b35d46bb8891084a265a30bc6790cfa173426586290c4a1bec30b4b6b83c203d21e7c71315fa210c31688b108c6109426583cf096d2da63b9848f80a6123a3c3ccd10f0e334a1b5cb390d610d961b589ef06c92d9e6b6858f14b108a6114852885370a6c2944b658dde278a5b1c12d03612d8644a889296bf25fc5d281a10b312d465c8897d12fe2e940d08b508a17142c3274b5d91c605f25adc7f30e121f8a5a5c33316952d66234845c96af30b428d47d38bde1a2433e42ef85de1f4a56ccbc10c910a4e1498ad896ab336432744f183c613c24e3c473138d2d4e26484b096a3165c32e44bb81de12ec58e4b4f813a02ac4ef4b4d920a1e944bd87090fe6119a2f9c03b00721d1a27ec4fd14b913b62f984ec9697024416844ef900613ba5a4c13d10692d1e2fe8d76946b215451a4b1f90de2a5458f4b458cba2faa5a1c4a50c1d2d060a982d104371bbc10d4b3f91c6065259ecab30dde21c259dc97b163627642c54b398cba173a59bc27b0f5f17643d749739a32344c68a89730fa5167e2cf88950dbd1f4e3ea87d2966b1b244844b1597d62fcc5348bfd16291ebe16d82d7042e1eba597cc290a312cb610c82d08227044c4ca4b2b812a2132594c21903f92c9e05e809101e12c7e4708a590b2b16542b8462d86922a2c11c8b168bfb0df41bf845c89df16c4316438b94aa13ba188ccf91a0e1f441c58d18832f2624148897b124a0c6c1888333016a25f43d281970bfa2a9c4fc81e103aa05ec4d78a0f120625c40958091158e116206bc97b012a078c20d89af142e036c06b8a049633144440b8ab095f307540bb49ab811626ba4d0c83d1341186e41f87be8a03187430d86970a0126862e289a08cc306ac42e45bb8cc216ea018c91313550036018800c95cb02544df4ab18fe61c243f64aaf92422a7648d89968dd71ecc3f846c78d8e1baa2fec2910666065c2fe4a97937e25ea517c98b12262a5a0bfc17f0a06261250ac98b050e2b6a500cc0903a6302a191c32308bd1a4e4c285c50bf619e20bfc693107a05fc4be88db130a17144d049d185220c64492435d8dd20d724d0c701145d254e1b7836b081e254a14bc291052d197e32f899692ef26142e286788d2705fc4be89770d2626024bbc977130925e61488a9c92ef05fc4be89770b8a26042f7867892ef26144c1817f12fa0e4c1cb85c50d1e24ac14c89890e262bdc590492b8a1a19e214dc29b0a5922f60c380f090d31fdc294417f82fe26222cec59d080d1e9e0e9845c8197033c06542ed92e6117468982ed1a29032e065817489e71dac3f641a99abe35ec6b581a9080d12ee25d84f2828f051c040462d855e11fc29a46018e2629ba2ffc62d08bd010e2ff86010f4d009e013804282ff05fc4c246f78dee1fc23bbc88b1122265a280c12f02f51126280847b0a5111063b98a010eed0ff6245892a87171af467842e7907200a20f2c3fd080226520bfc50302fe260434484c50bf60e4c1c58abb0cf21e5c40187090fda0cf4489868910d2271c26285fb11b622942e68977117a27444bf844103ca11241e18291147629bc3df85bb130625ec2658911156602543dc86ef05ce13543b984dd00a6125c4df80f3091e15d44ac48bd914a17342e58a148ec71d8c4bc45718ec615c23f8caaf0fe10d9e57c8ae515620d9a3efcaaf117900b6557802c8def2b9457c87de8bb72b9457c85da8b332b9457c85988b472b9457c85a2891b2b9457c848c81df2b94077465d95f21bda2c5caf915ca162a005caf900162f6c5f8435b8ec60d6a014c7630051193e5578cea8c9b2be45ec464995f22f5a317caaf19d9168640184850a5105fe4c085a102fd18b6372862d123916863cd8393072e02ec34485a08c5b28043b945a18f32140c3ca8541899619e2255c5a110e1108e245876c82ff0e4c1c58b1f02fe260c4c08689098a17bc55d8503084617bc34489a10d3a132c3404423849625ec19985ef0d1219e440187010fda1f2432786490c9a192c2f7868911b6229444f84cb151a25fc552876b012e18b4313862f08462c641ed8871135e117c3b0857508fe12aa1cdc98b07fa10541fc417f93160e4c1c5839907360e5c20d89810d1213142a0824b05222b6c05d83f1081e0e1430c812f10061ef419183e508be000c23f8b2512f60ccc04a815305ae0904177892508ba039c072897f033205fa2a0c7130a81) (q (ReplayFast.packedGroup 6 0x331466c864f19fa342c465881b0ad6307c35884e30f661fc4188858f14b235b44738a73007615c45a981891af6283c1384185930212f4421897b130617bc46d8a73007621945a980530312061404b89af032e07cc4fc846d02ba254c1b786830d16103c4b08500832f0b4450b86ef08d216c43b9418392f602d41e283bf13f229f404b886482b70ee4200815a81ef2e4446e80b7110219345ef8bed11062fcc6008981130620bc60b8897020a2c740778a9f0c922fa45348c2f0a3615fc088897b16ee0ccc4be897f0062369446d898500521c246ae89891b0620ec57e8b510b9e19b428c8a6b0306236c014811116ee1c244c288b1118620ec4be8afd130200c44c483c5077e26c40cb897b016a0ccc14889ef01ee118c0488707135e1bbc5a5841502b627e20cbc261032d060e65e86cf0c36332445c84cb19ba12f431787df03b6118c4bd80b5066617bc4178d691a0618b46548cb1198a33643278cfd1a16232c40d856b183e1ac427187b30fe20c442c78a591ada239c28988650ae22d4c04b8d7b0cb626bc6ba8d770442060a0edcc1f0d62138c6598cc519b2193c0ed87f10f6632a401c89d115f2140c11f83ce83b733f46818d0b1196357440d856b130220ec30d84cb097a22c445f88c3006236942f78d691b060c442c78a591ada239c3f985130fda202c40a8571161635ec55d86830849060e07f889282b70c6c0eb844a81ef0d2407b41059306260438488db130a29c42f7869d03b6041441f850909961152082c981130626140ed88db10761efc26540f7951625a4482402982222ddc4be81f101ee210c41e898b13120a442178029083625fc0828b19130904164bd8333016a02540f189af05ae054c50b8103020a060c096815a8377058442e41b180720eec18c823904b9060e4c48103020a2d8c204415b82b627e40f281bb06d100a607b8841107e26144c089830bde0774367897d13022f7c088898516ee03dc41e898b12fe2e4446e80b7110219345f68883183e13a45f98c01130620bc60b8c2d0a3615fc2f7842f1aba26246d2883f03e235a46818d8315fa226c26584a703b612ec324897b16a20ccc05a85cf162a1ac461484e30a3232cc53587d9117218bc3ef802916ee03dc41e898b1302260c4c2883f099604440ed897d12fe210c0f883bf136206c2014ccbd198a25ac3278cfd1a16232c40d856b10ca00ec04b8185135e040c08286e711c221b41ad85870ab600a441c87f51af635b452c858f06221fc43d98ca9007203740be403b9306076c4bd87010bde26244be87f314e621943f683ff012e20544df81e9030619f40ec817d0d061a2c01c803b055e16c431189311279077634489f30cf106c64bd80b508c60cbc217829113120c1c4328b4d1652025c22c89af0256040c08289f903ca10541b481bb13bd03de4c2898111b620ec2e680f70f7e2b5a07bcb7713022614517897f085e0a4446d883b03e204444be81dd034e2c644bd8333016a025455981e301ee21343778a1702060414383846314da26240968a8b0361077646d8985130220ec4c18709116222dc45f87f303ba19d433786990d3e1fb430d880b099612f455141dd96ee04440ee897b016a0ccc4c08985145e236c4c1870912fe10bc0f8861b130220ec26584bd12f622c445b88bf1186172c4be8afd0fe6295443287ed0cfa025c40588150d0626bc5858997020a11bc48d8aa70a010f36080819d00cd0c1628187d283bb236c4c289811076260c0ed87bf0995076e266882082232ddc4c0897d11b6200c26289850d120c14421883d107e21044c589891aba27cc14888530a5211fc23d86fb15ae154c33e8a9d012e0ac40f483ab0a6e25ec1998111083618e40a9867909aa2bf445184d909be25fc0f586ab0d4a1144227857b021e042c22e8469109e26c448e41119302200c42986890cfa14dc58e897b098a14a423f82b10cb607a404b85a113160a446d28b9111ba02dc440864d17be2fb44418b070ae62a7c3248be9104a225c60f8c2d0a3615fc6b48d0312fa360c4c18bf314d220bc3138c29157625fc5d28b510a320eec0ad83b90342173c5358ca90d6232c427187d919961b6c31788b50fbe25ac3278cfd1a16232c40d856b11c20f844bd833312fa07c433c8afd061625ec46d80f101ee06144d8811102fa0f1c0ed81dd07990f861cd83f90ae207cc6bd8d6d14b2163c1888b8309d50c164c28503130226145bb89890afa26044c2880310a61a24262852908f62ddc4be85a5060a1efc56b4305930228bc20d897f11b620ec40188530d121314294847f131211ec148867d12222cf4332897b066602540a983e10522106c4bd8ab30dde25fc41d8afd060a02fc05e8a8b0cc221540008b290996154c38082b109aa22c426e8731092e2da21f0c9af09a603c4085818708ba20d409683eb07c229b442f45a591b6260434484c5130617bc3e986850d3e26042f78709156222c42088b7e8afb15f428685ef0bf62bdc4c1457d9302200c4298689098a14a4517829111b62e1420d857d167a1f4a2bec67d0afa199441d457d92f62acc377870911621cec43083ab107629c426585530562135426e84df0afa1aac352844d0b4a21ea5c2c9810d1213144c187d307561a7c38488b1117e22dc551841115612e0e59881138222044a4b5c6cf19b11c1e2e584cb0e0e) (ReplayFast.packedGroup 6 0x1e44ee80e911d61a5c50e4a3393161c2456487ab0f5a236c3b88aed0b7a261446d84cb095a002445988bf0c45271e13d887c819702e406380cb138e03441a983510565288618b86d0943317ec4c24a118682262c26f8984941f1dcc39384b6941b17644d94a0785ae0cf43b649f986a623ac0bc49ef833a0124395492792fa17644758aea8e171c0446183b1158918263cb89a088cf119c4c589810f2e26822e1c609034d11f637f849688f31c2c564446793de119c4c085f708f227bc4c085ef130617ec2868989086e2bda23cc7f70a06249c23c8ad70e362972233c9ef08ce26042f7891d1305119e4f7847d0f360a444c085f70bf21fcc385846688fb27bc4c4834113021a1c2fb85f9017610dc3858ae30b860d042888487130217dc2fc847d086e02ea4f7c68f0a06171433c49d7824204741b24127824e217a414c88b1051258e28189148f1b07a44b1428f851e1e324e8c08b01e526fe09d845c82d305a422c49a9931617ec2f349a1931617ec48988968a9f1544508854e88fb1c2c0768ae30a9211f24b9c8170e1e03b24b5c4c50c0d05ae0b6816a82630484098819092c704fc270449f893e25864b18ad8923b25ec02881e3123918fe31f86411442260a4a9ca9b0fd9250620c8994927b1a1c56b867892632fa45338b2e89cb0ed4272449f8b4e127c2be491d92f60ce43d348cd92f6014420d84f1012a233c42a416b82d6116245ec32f061922be2fd86870ced0a8e5ef8be905462602451c51116211efe42287be912f15b45228556912725ec05a897b03c602541998a168cef19e45088676910325ec42a844a90bb1a2428186789097304c28d45db89962e021bcc5db16662cc4087837890830eec4c446f381de062458e437995060de4379483b90f6286443b465f89fe197a41cc4f709f91fc64fc899503c203f2322c6990c891c0e38189808eef200c3bb447f88fe14aa3f5c019002e006c4b845a399ba168a3efcaf1105e26023ecc9810bb620bc57847d38e8622c23d9c17d144a2ae2114ca390452126a3c6c24316511dde224849a8dd732f436786ea8e8b08f44e8473b93e613f22adcbe914d10e1e38084ee86c70e1c1b1882886b70d6c2ad43918d120e4207cc08b01f11c162d98a3a8e0713143448aba8dcf0a4437346f397062cca088c03902211bc637786ed156517fe2d885fe8dcf0ccc33646b1849a28d440f46a38a221bca34ac9730b1d19be5358cc8810f021c3c64073835a01ca336c41b149519a64c1841b03562d22151c5ab03050a7614e82a305ad199651286188cc329a4597465f900611ec523465d81de165a327ccdd0b2919365b38d7a83b72d540ed878b0f6628ac578464999521842317ca55092d184e04a89ae8c231b6c3678b548c0316ec22045cf8fe61bc450387c089eb1c1410489d681af07dc06b43fd8e0613d41fe457f912e15fa274c4e90afd169644b88ae8b0f13a4457435b86b6161a2d1c62f0fbd16863178cfc8b2b18bc67d44a98952193205bc0b70c99146e617851a8afb2f0c32445559282107c4c145378c22184a145c28b13150c1618289848a331f4c4c24507964e25ea280c6a3130913f63e9898489d71e5c30044e38bf6261226fc8db1341137656d898a813302644c544d98aaa25ea266c203109510a610182090851094638f8250831306244c2442f86922dca0adc42f02b50036059800c898711cc58044bd8e062332256c4ad12f501560298054897704bc283406580e2019403e44a782020674023806684c7098c271436586ca262224bc7f3139511be05a8a810cf911b63bb8d7688a3200c523847b15ad0fae34b8678847f08fc1f5444b930625ec19980950896213447f444b92f60ccc4c1897b03c6025445e8ae6884b058c0b084588803168c27143eb82c62c5a1bcc37906ee11721f2c1e914190f865a38d74811325ec0858088879f1c4c454439b983e2cba191cc131619060e0c187ea8517101414583f086371d3451987448633302460586690cbd0c46470859484c3200c45f8260855f19742d5426397be168a130c695151908e62658aac83e705ec4d4817883cb129c32441dd953e19220edccdb0c9d062627b869d0fa5061620489ae83072dd4609411186320972021c98107ca010c1c28322820b22fc34a86d681ef2ccc0878b30807700ec4c440d783fe13f201dc36f13920da2014c981130a060c5bb82910076106c07b897b022202d4199802911b62614384898101ae0a4420d897b156602d413184f112fd035e30d80d7108620f436283f1081e06144bd809505ae236c3ea810503c625fa0c2c7bd098604140f1897e81af0a443848a71083625ec5598095016a0ccc4c4897d107629b44e18afd12fe118c06b884d124a2a2c0a58b7108b1060e4c5883d145d04164bd80950f4e014c0cb40f79632261201dc981130a03dc01d89830bde29cc344867880772e4446e80b7110219345ef8bed11062fcc6008981130620bc60b8897020a2c740778a9f0c922fa45348c2f0a3615fc0148b77052226140888709131200c407b8843073625ec05a8333107e25fc4be815b15fa226c2658b510b9e19b428c8a6b030632f43678cc91172337431787df030a0a444be898902b6260c0188843073620fc26581830d9e32f444d8afd12f602d41998da50bde20bc6ae8d691a06360c1dd8ca91962))) (q (ReplayFast.packedGroup 6 0x27a4035881f08ca261c2ec850d128e0bec18088970f4617b4577848b0dde16ba02bc97b012a26bc02b87971341015e4c380570bb2103c15c885b131202845274057930e176444b897b012a1e8c16b8555034901564c385d9048e205c17a83010e3e103c485890d0572188c03585b9103e122c2328af8808314442868689122100fe123823d049e010c26f89810a1a0bec184871f131225fc4be819908d205941d8812d0f7a07cc0bc8697007e07043fd8503090a0104427852b05d2015c46d8053057a01542af85750c25010e4bf82f506020c2438f804308ca023c4c48345024a06ec4c0812f025225f42fd8687038212f457689e9092e129430344bd902e12f457c41c183c6070224bc9e9135a103c43f41c1945a24420cbc5ed0b85023e3cb87f30d4625ec04a81e3130204f42fd8b15039a070432886d3024a04bc1fb868712fa06ec4c44043849e0934123897f05f60bd418083090e3e207c231809310b21294556897b135e023c0f180a100a6010c2f884c7130e26042fd89130caa2c540cb85150fba164c14985a905ae1bbc23487d5162d065e4bf897b03c627d424b8a390faa236c0cb4043812621642528aad0ff6140c021897f0126216425286070a061fec4d7808f00b6014c4bd8463133226043448449048212142bb8811102a1f6c2b6877512fa05944c483b1124e28e442381a68eeb116c37488db0ee515de4ac85790ff60a6c4be81650fda1e8c4c483b1124e0b6437787750c1a1dec3bf88df0aed010e4c387970086260258bc5b10ee92c562aa841b15312c4620e8417154d010e4c384a50d12244c32f829b00852ab623188170a2227d44c385f1133226043fd8ac90abe1a243d589590892116c2b18561155a1a8429d85b90ef61dfc2918afa955b26042e58aac961b1764577456d8f021dfc3bd877d012a26042fd8577094a12fc26285b1130e11a42ec82d70cda0ae42aa840f0ad915de4c08959160615dc29145cf8b9e261a585c52316692c0637485c30de11dae311876b0b712be62f68ac895db25ec04a8aa095d70a6c591417382e625f23e6c5550f991f0617787c0844f089c23a4ae7912e262a49ec9850b7e24f2571c9fb12970d044a541c3862a0c3c55340a3814601c40e1409f8156027c0e14ae18e6216c439682e8906720cc4c04adb80921722566c97b066a014407a4abb930e0c5c03c82b4955727f43a54833897e20ca386c70d09962aaa55cc20706d120e641c8984937f1cac0c98049137d295641e8a5480bb064c02e84e094e7144440b80ec943f236c53983ce88ab121c50f8454815302a4456478d8f1a06364e7818c953f0b8c15c4a8d930a17ec520893c80e701e40394a699af635b452c8a9514bf1af468e4a5591b61c4c50d4011802a004414a841b05a114c630f85310a56129440482b48beb0cf419987e48abf1fec2af42d58dde1bb416a45b5931617d449b85b49497261c18f840d041e216a0c1c183165d28e619e881105ad21fe252887f0c31017e25282b480b3017c02c80f2946f28dc4c046df8dbe21c422188d7132d28d64bd80b108b2012c07d49fb93f62602519c0530ed9288628a85131439170635085c0937726ec2e585cd0bd928762d9845b0bda12da50cc797049509164c382e3014a0ae20b4c24502d11ef60b287bc9427066450940e581ca039c0bb4a138276064a508c4cb10b9077e4bf81df0bb128164c483b101ff2b344c440f992f603fc07c49b98d1a17ec4dc49fb930a17ec42e89fb0f561eb426549fb886e261428187fb0a09077e09d81de8d07261434186990cf9276e34f85c0938f25fc0b283c313dd26ae37f89f49157106c38b40a9948622aa052c0a500e20b5a04dc0a901360b5a48cca9b15c1240e4c389db056d127e360897f174a2eb424f48e997d227b4601896c917b1c244fd4891803a005c04585d905ad14b626287f70a5920d640887130dda1db2400c6970a1a19e2057c2e3011603fc05747bd8762240a0c1c5730d822eb456c8beb0b16060c4c0478f912225f2375cd7b080f1fd420346d1899629fa32ac4a500f21ef22a3c7310a550bce4bd8333103e0bcc04889ae89f325ec07f89aa88032fd4200446d88da35d2047c97b011e2dba0f9c1f312f9138e22c881f158112c632a865287470ac425843a199521baa1cec98b0bda155a1c9c5ef123223a44be438f812e151c0784351826604840e14343930604ec41a4239931618145094123823a048c0c841758d122602065c9370aaa260c030c09502a500be1a0898b07460e3c01780df01ba03540308709019625ec08089850a0628c452f888d0d6e284450285d881971b44030c34100c2262c26f898480c300bc06a80dd01be0e8c1c7817d02ea2814030835306a20afa017c3a106820e8c1a28343073a0e3c508802f12f6032c4e3898504720d044c5898109c61c243fd87510f562614265885c84731c2451840e981d2262a065c98112fa210c18b80e702fa05d4384835306a2262c27185e7019626cc0378a31130903a63d1878e819723ac4bf402f871e0e8c508834113160d141a180cb005e28841a283a106860e744e389810682262c50c84f90ff61c243a887550d52153411c8984805f2884368839d0742284427c834113161c241d1898112fa0e4c421827b061a22f419e8ac913ea1eac5198053091600bc4bf88011092) (q (ReplayFast.packedGroup 6 0x1bbc1628863121a26bc0108600872725f4096819903e50e3e18b89dd10b601e40628207103e264c22c4357862e27c4159821106ae0f5c3c1874f13fa1d2a1a9c98b0f3e28ba1a2c6790cfa25fc0f4805109c2171c0b3897c864b1a244c2430786662afa180c4a9176e02dc46e8b91171e274c5dc42758f0609d217dc55512850b964c382830f610af64048324851b26fc4bf428b8d3a0e4a137c26f1321094e0b584e2830712340c142518da22612126c73b13090926239846e848707dc38640cb926a032a11ac453096108764f7897e8437284c4bf41cd8bde26120ddc8af130906963c8847c832f21744c2417b846a13920afc7930d8d053e46d83c6829b262c36c83ee828711544c24073851a01ca034c069018a01f2057c07b015d04ce0f4838e8253153c4bd412594fe261208cc24912a9041633b8984814f1e743df4055921a0412021c1fb09e900fe4c285fb0d1219da012c7ad129d004e012897f05f60c04184871f007e25ec04a81e301e2014c0288055130a004c4bd88db107a2b1453888a90b9a17b40cb8b01141d004e4c4871f12fe0094009803f06120bec02a8307130a0c0408c8043029e009402a803f12f625fc18482fb03c60254078805100a6046c180871f11b61bc456288350ee61ccc1688153024a0942021c97b0086078c04a80f100a229544be81bb00a6046c05388db0de220f45628a71106a1db43b988a90e4e16a43ed87dd0ef61e042e684b708d20d0c22f845b07fe2602092c21b043a094a08cc97b03c602540e281cd027e236c378883d16f621c202ac013060e2bdc4c4403f80260c1c01f89850e3e009441e881711b622a453885cd0bda2b2201fcaf71311008e21789888043206446c8008802b234c49d4013804a25fc17d82f5060e0c04184871f0026118401180210492046c4bf898511b6205c2868a710a2226240478987002a210c46a88b1143629b445f897d130204a40928a250d1a05e41a988ed0cfa0ad442d86a1094a0b943d98863088a16ec3b589970a7604ca00ac9811312236c53888170232262c2f68ac8802700944bf82fb060e0c04184871f0026000400a82430296053c46d805512fe0094009814b0486236c0a1850d05f60bd418083090e3e057c41e8a1b14da25f40a689850002143401f85cb0b9a132c28884a50bda065c2a984cf12bd05364bd8041012a078c0788053106a2acc00885550f520f7c0a6415f804a236c38f883d115101564c5841b130a015440b851114e22624145898716321e6424d84cb0916015a099c7ef08d504a6421850d081e0f8c1ce4125930e23ac32b88e3011a2b243d085ed05ae106c4c5411b965625ea08cc8db14e2023c4c38511102e143420d88ed080a1b141f888d5116217b400488bf0d46028e3f78b0a811f126c58c405788ee16e202ac8db12f602540f18ab301e2014c41a403f93020004286803f0002143404a883d00aa0f9c46d8011056a22a43d185cb0c5d01564d489870b6e155c33f87a3083e2aca01fc97b0a22205c4d58987056a16dc1f3883d007d010e309897a807f155c3d684cb11b622a2009c02512fe0bec17a830706020c2438f803f0086046c1808307007e00944c289810a1a0bec38f851111da004c0358459011e06ac060846500d6128425285110a1a1c7c2e685ed13122c644c3883d0cf6243c08c885f04220a9402a87cb099e2ba202ac21108ca17342f6850d034e0b5c02a80570995023e41e8128802714344c089850e3e0c0417a82fb060e00fc047801308c606b40518125004a1c7c1808307007e023c2318981014612bc46d88a8823725ec04a81e3135e046c4bf81e3012a00fc4c289810a1a1c7c03580a108b2128423280c10356057c2e6883d0265057e4c2850d10b9046e0af8985130214342e6817b0b9a172c286811b018206ac4c4883d135204cc00e89e882f7116423181ad0249057e41e88db115104ce4c485ed13520e7433d81a7130e103c32b845d11b622c4461836d126e0d42094c8db115104661ce890d0bda19ec28888c31162111c4698b0b101a0462092c4af1352261c2e584cb0bda0e7433d81a70b6e084443086ef0f960a4a08cc5ed073a1fb43f785228147261428685cd10b9023e4c2804306020c1c01f89810a1a1164250808f0b9a2172047c9850a1a2174288883d004a171418081ab0a1a11944c485ed0182045c08c897f05ea1c7c4d4839d034e261c4f485b7042201542658057011e04cc1b688db118622c2047c97d0332057c1aa823902f60d4434b891080af143404b894e80ab11941018a1c80870c04183803f12fe0c2402089850a1a14444c086890cf217342e585ed130a1c7c3fd86a2807f24044c54025930a093c1268307007e25fc17a8043128e2604012813d0276207c0358055008600944bf813d103e118c0da89cd13021434184871f0082298428886890cf22b243d584ca80ab18244f48988807f2db44c4402580862604286897f061200fc0208511004a1a244884025808625fc01f8309008214442868981004a0e6402e404192f6078c576403f808626044a3850d12fe0bec17a8301061200fc02b8043007e1c7c288881713ea260428688ed128e01042aa85c100aa0692020c71f06020bd40218981007e1444020881713ea26244f4808f081e195c22e81890145023e021871f0a22091c40b89f505ea) (ReplayFast.packedGroup 6 0x165c0f189850d1206ac0c9804d11c60e6c1098001032e132c55b84c30e2d152e4c0898509ee1a242a5465383ca0a8a008c339012a0864008454b91b6152c4c0459782ce065a2a6c5730b2d152e286867d0e0215342a581e5054a1dc4375877b145506ae0778b1d130a13dc0d581ad0a1a25a433e854d1179037e06f80fa846b1dfc3be82350cb2194a19ac051066a2a5a28cc5030a3103964d9898712fa007c47580e507ad007e00f801b141a261a375cbf517be307c49843d792fa2b2c15a88e301c605da1cdc3d707350a164bf804b050a078c04a895a8db305440ab82da87af23fc1eb46d193062fd40d786d08bcb126c2f246d3983e2d5a368cc0914cd0a8e1518c1f165d1b1e4c3847513650a5e21b82968d43004c49246778d3e255a32ac2910de1194637f86a28c7b21d452188728c5f261434e867c8157300460b409d813a02ac16b432b86560b74577461384f62c32140c4cb050104e609c81948c131fdc300c4c50a6517ce07687f70e3a126c3f344d9812e023426c89828b8f236c38988b0814b261c2ec845d014a240a2e1c555083619fa1f7c13b0332064a0a6c14d07de261c3cd85e48b830a5c4c545578d12155a2dfc4a510c516ee4c085fb0f8916be26583ce8b571f9451e87e285031c4414043cf91b60f3a2c9c32f166d0f7e2aa83de8aef1c4c14045719302261c3cb891302e1157e389855e8adb261c2ec890280bb25fc2ec805d008e0f040d184b48abf26ec140455b8b66116c37488610e4e11022acc8450dd210a22abc4bf12b1154e25f845e8a9f25ec023871487cf23041f344f58bda28c21fec5cd07f913960d1828c89c7148c41b44df880a09fc20d83fa899f25fc0ce8ada898f083c2ac428f840e0a3a261c4b9099d12f637f863c89630ebc0bf83a68403080456344a98e2629ca0bdc97f02f617144be44a192c626121b6c989080a17f424b836d025a117224bc989041a1eda246c9850b8a1cba23ec98708ef10144d6446f930e01ec54f446b8f561eb44c285bf151911564c3840f14120aca0edccc516aa076c669445397be26045fe85ab17ea111e3798b50888b35b447286ea886b25fc4758192840b2a2c22c8295040a2ca220fc9850d122b5c33c43e78e120f9a0c9c97f032626c40ca43e78b8a02a21f1c83f0e3622c21ebc98117be156a1e3c98112260e3e262861c810b261c18b89e880ef01dc042885886af011c07d434d877a0f044ca43319312081c1a642c58be21162152c78112cd0a164bf816303c6012c427428399ee3434465886f11c229a42b84281907a236c454427d83f607dc41e88db1381076e5aa81db0f0a334212cc6bd1a31089e0f4814283eb034458340c992fa2bf40be88eb12fd030e06180c90569075624282590e99074e4bd841b012a078c0a980f3013611720e6c503102a280a0c0c5fb0d1224420b8c9870a061fdc34484c515d6214a004c8df001105a640b89aa81cf014c4d3876c81b712e44ac4009903a0022069caab0e9d02be37786ed15dd011620d81a70bda262a017c987005e14344c085ef0bf62bd44c1402f914e261c017828304f628c2017c5c512fe25f457e83b10726261c01785d9114a227c45385cd0b9602bc2e2897f12fa2bf41d88393130e00bc45288a70b9a172c02285ed1316101407389ac808b261c2ec890f135a294c4da80cd100e0112057c05b135a294c4d987fd062e0c844b882110e8e17cc0b9812f01a6260405781d30d12149443140d3914625ea058c4151281016e20784050739011627c845c805f17144be83b1130e229457e897f0b9a172c0ce87eb03e6075c0ea8981025602c42fd85ed121e00bc0228047054a0a144bd8317071e14440c480d303b2260c0fa843507820cc40f48226805f00bc45289870b8a25fc4c080b10bf617342e585ed121e25f457e87eb033a016c28180db02d2076413d80d303d20f042e441698202140c3f0897a805f17144bf8981016217ec4be8afd076206740f9812b130e00d401787eb114a229c2e685cb02d209f413d827f050205c42e685cb0bda22942fd897f0d2e070411c898282e326ec51a4169806a25fc0ce8067130e17b448781d503ae05a40f481d90a2225ec0f38a21130e08444d98475030200ea0b4c5ed130e25fc2e48171078211d44d9838f0422081c4188a1d08c628d2058c5c512fe26044c3897d006a00bc57e87eb033a262c0e6827f080a02c402d8101058a25ea058c9871316101413f85c512fa00d4017897f1302073457e83b1033a07cc09587eb0d2e02c43e780490d660b14261816912f502c64c3898b080a09fc2e2897d006a00bc4bf8981039a2bf41d8819d03e604ac3f588a1114e02c40298045008e25ec288881703b21db434e86ef13062bd41f881ad074a2a3a058c5c512fa25fc57e87eb01ce17144be8987006a00bc4c081cd130e262c202827f0b8a25f457e83b112fe06740f9812b006a00bc3f582c512f602c407d81e90a0607620b4ca7d012205a20e6c50d039a2bcc4c142c58b8a25f457e851103b207a434e85c913060e5c1f840b1930e0314058820705650a964bf8047137625ea069c5c512fa2bf41d8897f072626b40ce81f30256260401a8a25130e00bc3f581d503ae1a5c44f88a1114e0e3c23a83bd06ae129403c82a5018a034c40f83a713260bf421b8459147e262c47785fb1372))))) (q (q (q (ReplayFast.packedGroup 6 0xccc281828707d20304448898105e62d842b78556800f1fec46d887b0d7e0ccc18689db0e0a1fb418783151016137c4be83b100760e9c1bd888b1302001c1a642ad92fa120429886fd071a230c39b885f0e7604bc3a082ad06f9001e003852289bf140c34788c107191336000837f0ece0ebc3d585591312029c4c38405050e2aec22c8989130e10141a0897b108a27ec00f438d89021bf43fd84cc867707ec101838d06761b8a266c73b0df101de4bd833308b21ac40488077094a26bc5b0856f12b1112e3448980875f029c4c3837f13120d043b3897f13f600044c1897b0666137c08d88fe860f26143b3897f06fe00041d7876712fe26241a085030dd227ec4bd837f0f56133411e8605122a12c41838986875f0ebc25085fb13010ebe4c483af0682112c38b437f92f626241a08767000207ec101820910aa26142818775126e1814246837f12fa28141088a1c88531bf4374884510c210a4240898513021a244c480a7130e1014302850306822434485867d0cf21a1434f86230ad21cdc273851f11ae04bc2e887ca8a3f120439b84e70a3e17742c688630bd20bfc35a45698dfa211435387491616226420885688f9720a41b4477592f61d9c4bf80010cd22152349c7fb0d251d9e4c28203041207ec2f6876684b326241a083b1033a0db208fc77504b1047608f811d02f11efe30e8619129225620b7c16f12fd1ef632785950d1b2c24662465592f602542694357890a1fec297410192f604041ab457d8e22286a1f2c3e50a0d15ce2b9857d174a15320c6c18d12fd185e5ef8981159e19544178bf5167106fe3468664837b06f40df819489cb13944bf45818b02185a00dc32f0036085c30944e585c60b7c272467f8a461b2433f47b792f6078c51147b3833a06642c947b1930e09ec4d6442383ee1c3c211418f93e61a3c0c74345868a2a0433e47af816e27b23d4c4810ff61d221adc98704f627a432b80a108b90566241812702b10b9e1f088e510da0d6c17387f51af635a46b640ef81de15f45d2865c8f3b169c05b88830f1a1e723cdc5a7016e220c4f6879c87df0fbc4bf459599be16522d0ccdf0b411e4666e85a083bb29ac0ee474594d6332a360c9f703b9146e60a851a8cab3054597430186022fba005c301001502de05b8bee8b4f02dc00545738ae6169a142c5730d8103be07785a6816702cc14240c98b8a0322118c41b0ca905c60b8898081cf013c0734205846208122a8c55112f51cce3cb80308cb319644bf47158e2a25fa037c7a300dd1bce3998af4852f0a5c4c545198a322612350c27b0d41136604584d888ab244c22a46ed8a0622f2200c6ed131509a62008984837706ec4c2424391b609a2111c1fb0485088611082228d8f204c3d087ec8d471bfc3f9849b0d451a4e37f89ca89d310dc3a2449f983e2e94180898317e61a4c37984e9093e1b1a354c7ef0d511de655d8458888f2e9418081e50ef2307c2748b570f36111c3c844f58e1213d23cecb5709d11b1e3638b568f372fbc4f6479381de1b023c8cbef17d620923c6c98317e620bc055477980162fbc44146ed907a08e2363cbef180225b234bc69d10711a4e5f9898300162214441882f17c22fb2323c6fb1151026e4bd808b013603ca2f1c697020916664c084c5146d0e262cc8388892f1fec28185aa88031a1c349433592f6078c19a437d8bc625f20f3c97f12f60dd41be837b132a079c07a8b3e875b25fc0f4813f0f190ea62528ad087131f7c200415f88c616cc376845b0c8e057c2148aba86ff20f4302840f156a28ec3ce898683c307844c342c787261022139c989080a125c41d410384e6040a160c8db10e106464c488db07120d3443d836f021a17f2091c13f0322048c0f381a2824704fc091805c83c30b7c529410383c2079c363401f92fe26244c3827f003e26cc17082dd02060fec060811710be0da41d682c100ba07840f383a885831ba41bf410393120b0420c82c7135e040c20483a9024d0dfe1bf88db10751dd63ff87d08d430c5c350477195722622278c97b00a213c23afc29111251d4609781f28e9f260c04a81e30686071c20480fd08b91706421883d0b8106ee2e281ba8e97261c13f8a0c8bcf340c1ec425999e6261c3ff825885d7260451282ea895f262c25785e68e771204174473393f61de2397c98b052210dc1fc471f94f222344c5403f807e260238ecacb00fa0ad2322c9850b8a1c3211ac983046a19143114717847a10dc1d3471580a21aca386c9850a062a12331c503148d04c64c589a9148a2a62091c13102460da2297c9a30a5d138646988b71165088e1118662831b0634270420b84161172222ca590889165e3898ac281fb011c07e406f80de1e5c2cb8aee8dd7140c43446d18c46034a2a8c563101e154232cc16514ad16be0fd81f70b5d09a602982690c190cd64bd833514662a5a329c7fb0ea1152e19e8817152d075610881d487df0fbc2a5459785be261a2a5c41b0a95071e4c1808d013a071a2a5c27f0f5d130e1f7897e87371d7c56242a3877617144be41dd916a22e45848cc8809b013458d80ef03ba2d44151404d809a2c7407781dd16a20a8a026c04d1302261434e8304842708344c441ab88b20a54596404d8ca626040f286eb1402260c60f8b2f17be25f40f28b5117d21b442a5850d13aa26044bf8573160e) (ReplayFast.packedGroup 6 0xacc42786dd081a176421d84750006123c29d852b006a1e3a165c6ff0ff6261c28186890a660bfc1ae874d04220fb42db82ca86c3172c41e870900aa17b400a839d0cf61fb43648615082214ca1aec5b10eae2592194c4a5081e2bfc1948618864b1a240638255131611540cb8ae70f561eb42654255864a1c2434480c70ff607ac4c381e900a6065c0b385c511b6262420286b7056a084418d874704aa226c1ed8983109e17641b084bf0972132c1ae85b086c31fec28181e9048214cc3f580cf0a76040219fc3eb02e50c963448989018e0db2165c22f15f50b260b286b285871fec4c3850303d2014c20286b7056a0b0c16582c911d6081c3848497032e059c11585cb032a1b1c4bd80f110aa0c2c08b882684730d0440881fb0e5e280a0f5c9870d12065c0b3822b0472031c19f898b03d61a244c3850306c223ac109832486c30cfc4c586890472031c0cb81e900a612d409f898911b6059c1d8822b130e1a241b08211056616dc57f83290f890d8637f87fb0456140c34487470e9a175c3ab875906f61aec3f684bf097216c42d9863111e221c20f5c5cb0bda262435b88eb15fe07aa194c3290bd90cfe4c385030d120cfc475821306490cfe11c8361032e1a240638167130e262420281ea818f1fec28181e900a612941208533018e035429d80fa83d7261c2e280530a061a24513813f13121c242e587fb04561adc15a821106361d1c46188bf11360dec25f84b906fe095409781f30a560eac29d8413091e12440f5833f0af612ec514892286ff1f1412a8a1d138a113421589290c4624b434d837d8876123a1bdc8630ea209021b0c98904721fec0cb8167130e1a24202865706f6261c34488eb120e0d821bdc3b106f612944318241025e174c0f9437b930e101415a8211113e1aba11cc05303d2065c115823886eb29642f3858e847317140b389870a061a244c483bb041e0c944758a2706de262c41e823906750dbe4c38989041e0db42528863025e0d9441181210bb108e64c58167025e174c19488230bda176411c884f1305084e3fd898704262624483899b0a510db64c3820f080a0ad21b3c98713120eec10784050a2e0ea415a43619336090219dc8630b76129450543258d1205d44a6840f0c390c364bd813309f90c1e4c3897d0d6e27e415a411b847e012c23081e90666241456084850ff614ac1748529075614fc25c811b01f6116c4c185790aea1ba434f89970e82223c41d42f38266012c4bf42d3899619c455241578d3e1a64557415182a2055c05342cf848e2b8a160c7fb0bda19420fdc7a30d2507e646185ea831f07e40fd818e855b1e5c4844283886e2852083c1070c1108de6858a5b080d08265fe861683cf2f7c1b3419192f60ccc3d3411f8ffe047c68f858f0ad611120c2cc1f12fe25f40d081e5168a114c30b417590b626cc15b84a510121a24294416f9366019415b416d99521b6c3088595050505ae4be83b1072503f62ec840901f9057e19e8817102229240a9406189520e2c076897b067a018206dc68901b5048e0ce804900cd039e4c5863f0f9a0e3c4c040c18d121802053c2d313ce0b62048c97d130e0ec41c9847680ef15bc25f8526807f25ec1998184803f26042fd8598800f003c00381bb1301003e3b380a7130e0a1c37e800713120d044bf86e913f625f446d8441001e007c4be8989014e261c2028287068200043d58559140a1de200fc7ab0ef61e044c480a7130e101437e88450dd2000443085590e4a1ca401d8981064a183c25f845f112a007c1fd855510f5007e28688ff130a260c34e895c801f1dfc3be88db0dfa2114374824f01ce241401f8473130a05d400f88610e4a1ca4007403f8dfa1ba4073877f0efa05944c688570ff612144c2800f07a6227c01f401f91ee23e447e88fb10f60d84582400f8012140c42289810bf6015429785611615001e183897f0ece0dfc1d787ab0ab21ba44228937014e261c143897b13f60004003800f049e05b44c9804b11b621ec43886bf027e0ccc43e89a5061e0c5400f8989080a25ec1a083b100760db45b581e6803f25f426f8984800f0c1c4bf8767075e1eac2ac86fd0dd2211443089371312029c4c38405050e0d0400089850a06001c0b5816f02ca2aec4be84810d1e0ab42ef859f15b9001e4fd897f12f60dfc4c28503060e1d9c1d787ab0ab21bf43748845126e26240538987080a0a1c1a081fb0406133400383af130a181428183070ece1eac2ac8989014e261c2028287003e230c1d8897d09021a3c19d838d062e0ad42528077060e029c3b383af0f5615644c48987080a0a1c18b82b5094a25f424088450dfa1b0c29084290e921e0454440778ff614ca00fc97f06fe26143b383af0f5615643748845126e26240538987080a0d0442f836f11b60b0443d844b046e26241bd837513f625ec4c28503014e261c2028287068221141998077003e030409583fb12fa106416782c9090226bc42d8531062a044a03bc97b066626241bd8937014e261c37e88450dd200040fd820908b2057c0488077135e01ac15a82b7061e0c541718191024508de4fd897f13120d041bf80a7130e00044bd8985080a211437483af126e236c43d844b0ece1eac2ac8287046e007c3bc4237930e26241a0840510be0dbc09789850a060a1c11b80ff08b201dc03582b512f6)) (q (ReplayFast.packedGroup 6 0x5f45ef82af10961b0401689870d7a1a2428187fb00e2195c384897b0bea12940418bf316720c8c65887450f7a231c07189591aba360c6b48195045a0894032821100ce230c1aa870b14da034c6ba8da50df6307c3ad84d115e20e8468186490159019e38481bd026a065a032c97b1312195c46d898710b60b7403289c9076e29b442186fb06d2118c090807d08ba0204087827700ce097c13a411d80c632a45d2800b018e12040f28301110606845c880690d3a2c7432e8b45104a169411682250ff6140c007870912f617d407288db1312195c5388d5d1b061a240388d69090a261c35e8cf30566065c16182111a06307c5ab86c1005a231408e84bf0a4a12e428e8271160e2ccc0c18cb10e8a1ef46858bdf1a3a0e242b5864911c2179c2c78a591ada35ec2038a1d1b49047668189870d7a33cc6548ba500160794180888303422e4434e8b1d0cba2d1441285a5183e2d5c360802d118a360c02981e911b61a24041866119621d143de8d0b1a3a15ac1088d690d121b3c09a81bd11860d5438580d31aea36943ad88e1080e32f46bd8cc51ada2d541ba40ad99f2342c08f4065823a05e449380ad0a9e05040a38064837b289443141358f920f6c44d80d28107213c0de8ae508ba153c4ac4069818e1214072848100a607a44c4817d0cae1c2434485030ff601c44c1884f08ba052403484a501c62562034c06900a607a407280630476236c00789890cae1a2428187fb00e2260c427845d018e1214240817d0e1229c40ca813f045a08944c386b705660b0c108808304220ee446183b7069e1c2c06983f10f0607c4033813508e9020e04184b90bb61bec50e83e3096e0f4445f844d08560bec49484211289020e4c382b3040e07a40298195130604f420d87fb0a0628941838863073e020c29d864305822564009890511fe0fca0dfc78f03ae11d20a4c0530a7625ec2fa810f0f6d020e24788810932073435586a480d3039446d800f13121a2428180c7090a12040be870914e208b4112806900a607a4072806311b6003c4c486570d12140c3fd80711306213c22e870914e2065409f80c7090208b42428225130e0acc1618211010612fc25c85db0df6287437489c514da21dc2268a25060e18c421f82fb0f8a2bcc4a2839f035e0f2c3354083842205f434481bf1186034c3bd8783160603740334069894a038c1c2861912b212ec29d837d0b35003e02981e90dfe1a2428187fb00e203940ca80c7090212144c389890762195c0be811d02f21174056800f0d3a25ec2fa8239051205040a4808304f20ae4071806900ca134a11cc0c7090212140728a2511b608b411286890cca1f1425c86fb07b5003e679805303d20b2465e80630d9e32a45d2800b018e12040f2830111061214072898907622f7c47485a5117600b40ca811d0d12140c3fd80710cae11746ae86ff027e35a411d89870d7a06844c18bf508361bcc11c8c1f032e06bc0da804d0da6340c6048cb10cde23143de8cc51a162d5468e85e70ad6163c52c8d6d11ce003c15a834111b608441cb89e5113e1f34069875710e10ad61eb82b5094a256429d854f0bea25ea007c48509022f7c5c886890cca0bac29284b904e22c1c6bd854d16722bc41d087f90056357c6b58d790b3a369400784ca84f307a402980e5032a031c0318481090a0ec40bc80ad023a05040a48279045a08942478495092625ec1a0823b077a0f04164813f130e140c34482dd04ea019c1e6810d021e11d42ab895901b610b425286150f9a0b0c26b8640851306e43794071930e0b8c03882b88477039428181e90d12014c2e4818b04aa2622038c4a503d2014c23780710142256429d823a84ab261c475819d0ff607a402986b71336101423e865712b2238c29d810b00e208ee4bd80f30dfe17d2072c167032d018e4c3806311d603944c58213131104264bd808b02120cb40794213930e083c202885a81cb261c03188eb018e08943448989041e1adc42d8329032d018e063822503d2014c03181eb0b9206540728063018e236c41e806a81cb262c46d81eb090a261c281868913120eec107840506da195c42d8acb094a0b84240811d01ca0dbc03588430df6120c231815d0e3a02041c1838116c20bfc4ac41eb95fa065a035c7230fa5018e031898b02ca0ed40638485130e1a240cb85d5144a0cec03584b90c2a2b9c3d584ca80d7065c06385d5090a0ed40b28689130e018c4c58a25067607a402984b5023a262410788db045a08942818665081e195c56580e508ba1fec39189590a7625ec2fa810f0a9e1edc56a89830b660f6a031c1e900a605942e483bd096a0ed40638485130e140c34481eb094a084c0cb85d5023a28940bc81770512218c05680e3094a261c0f480531312083c1a0865710b62b2c241815905c201ac12e895900c614ec17f80fb16c201a41c08383010101ae1ca823b00d61b52109c1eb094a07a4029816511b612d409f83b5018e12142818689032e175433288f711e623d4438875d0ec21fec3f641eb86da2622063c9870a061a2406381eb11d6084c15d41eb832e08ac3fd8255131607ac1cf85030d120d84192805303d21bfc0cb81670b920f041de8195027e236c1158689018e1fec12a898b03d6261c28189890d6e0ec416584bf097218541ae85b315ce1d342da87ab08d608441f689830a1e) (q (ReplayFast.packedGroup 6 0x2b7c3278d0b1a3a2a542c88581150e179c5aa8cc51962307c567407d92a218a43128677110e18f2038c33d130e23ac0cd819f057a02c419382d7013601fc47186d9130e2624202816e80d31a6422785490d120adc0ba8069094a0894242848112b2123c0b98411092a04bc26d886305ca18a431283d50dd21b7a033c00f1012140c3aa865300cd01a634482b702ea1294242848102e604bc30c40678996065a026c987004e23ac0cd819f0332067400788090a0607a4344805304ae096c18e831f00ce262c0588069130e23ac281804c80d3260c34e897b0b5617d404d8a510c42238c46d8155130e26242418365080a210c097856d10d616fa032c7ad00c9019e0078071130d019649b85ed0b6612aa026c5ab0fca0cf42a48a4c804f003c40489870a0607a4344805300ca07ac384819511b604fc5388989009a0bc417a831705ee0be4074802703d2014c41e88a9045617b43f6854912f625bc0998983126e0f6c320402793161014013898b03d2014c4b783f115ee14ec1a388ff01a214aa013c9830d3a0c3428380f101ea260c34e897b1312262c202813f0d12019c42186c51526155416681170c8223bc4a887c908b21b94013885710e617f40ea803a80cf260c34e897b131629c400a88b107b622fc31f811b01bd01365d2800b00ca014c0f481eb07ce079418088830b92236c5c881950e12003c40489870d7a06842818d25117a16ac0318549131636944bd8b1d0cba2d1441280ad160e01340e481f100ce07c445e854912f60cf42d588db03d21a24029884f12de106c3db81d3012a19b44158149021a10e411580db08ea10f42ed83bf043e00045a0406793062fcc417869917fa212c2bf8bf31a06236c6ae898907ce2e4409f8d690e12360c67989870d9e1d844058769010632f442188bb005a2314437806904ae019a034cca915be193c6858d1d152a160452c8a871ada179c4738b55080e33146bd8cb11aea1eec1bc8322809b1a24281880900a607a445e8549174a0f9c0f2830103422e4458e865d168a20942e488db0e12018c2d5844f067a349400588831aba26246b4819500d22e940f2830103422e4458e865d168a20944c3898b080a25ec6d28d8319e607a4029884f12de106c0e98ae501322f7c0fa86c50006052407b81af0da601345af8c1f088e22c429585571812077457887430cb600b4659807c80d3260c5f9882f0d322ff4425857f130e236c4c4898b080a369438488090b56340c45e8d251aba04fc6b48d830d7a33cc36780810ec2202c3b48cbd117600b4462886f0106210c549804d0cde193c6858d1d152a2964063825700d1037e2aa8a8b07f103462428856815b034406f4083802a22c44388877117e24e203ec74502d901960f4805302ca17241cb800f130e01942818317062a0be417a82f100a607a40b285c9077a0f0425a807d0d12140c404831701d20be4178805303d2236c25a813f107a020c4c483b1107a0be418b82f100a607a416486ff02ca236c25a813f1012140c344884f015a140c0fd82f9062e0bc437f813f10121a2437780af0c260a7c1508041029214c424582c1090a16242c140ad8d7621c421f844d12de1a6c29d85491592110429588f10c461cc436b408393061a7449b83db010625ea03ec11d13061a744bd850701f603c4090898880cb262402981e911b612d409f89870a061a245018761026a014c0f4850314061d8419e800f101212f44bd80810dfe28c41d881650b920ef41e088db096a04fc4c386890ca602b4427809500fa10340f7846b02ee121402c81d500c901f6501833d097a25ec37f813f00fa1edc5728555082e06dc08988710b5a11ec29541358d9615544f288708243262c36586d506821054166811711de044c1ab8252823b13744c440e9845e11fa063cca90b020c44543846d0bce2d546628cb1009a23443d440ad930624dc43885b30456065a041c1330c7d01f60f4884f00f902063a987590fc901f632187e512f602544168a390bb2043423a406793120eec4eb8405090603fc0ae8067028101c61898503101214143d687ab0996065a034c9890776275c202848301fe0fe40ae81410832019e0a283c9029d01962ec817480c720f43f188a914e208ac2f6400f9312261c02980c7044a1214240800f00c60194475898b0d121adc194819680cb103c4c580e503d2065446d813f15ce17b43d587ad108e176c4c483b1144a160a031c7fb0a061a24038806311c6195c4c44063801e262c0638481045a1214112805311b6018c03281e901ca236c0ca813f1316039434489890762289403384b90d5a16cc2c185ec80cf06f431383db0bc216ca032c709080229c42f6406380a607a407288db032a1a2428187fb00e2003c4c580c7044a260c427813d00ca031c24086890a061fec03881e901ca014c4c1884f001e262c37f85c9077a0f040ca813f090a08944c483b10cae05f4512845d0292018c4ac80db094a16cc15982110b062872032c709107a03a44c48a710cae17b402284f508ba1fb40098149067a152432a897b11260c2c43e80db0002176a031c98701c606fc35b400f8a061a24007819904aa2622007c987001e10144c4400f8476003c034811d19e6018c6548ba50016031c24081e50602220c0d08b910d3a2c7432e8b45104a1694417848501ca014c0f488db1312) (ReplayFast.packedGroup 6 0x236c2bb876f15e5037e5a28108807b17dc2e58390801f003c00285ef0bf6262c4c186730bf217dc28680df007a10dc57b898881bf261c00285fb1316003c2f789830a1a1bcc4c44061848e10dc4a5403d80a6092c4b987f70e1e126c4bd87e5044a025401e882c801f00142f789830bf6262c08e841b0ce619c42fc85f70a1a07a434480531312003c148871111b60184454400f931200142f789830bf6262c20d86730ce217e42fb850d0d12014c54d897911b6003c1e7406190861bec57982250916261c4bd8191012a0d0c19980df0c3d003e3b7883f0df62bcc112848b130e18244bd85f30fee01841a1833d001e052422e411d800a17bc4c186730ce217e42fb85fb0a1a07a4029871111b622a437d883f0916042c08e819108a104764c4884315e6261a02fc9870e7e0c4c107805f0a51046e4c3820f06260db4083823300d61cfc252826b022214a208bc989130e10141dd820f0626084c0838233024e09ac0ac803704b9044e46d8b80821f236c37d88b282171c2424b410997ea2ff401d851a820f083c2028aca81f7261c190807906d903ce658808281e3236c2be40e999a2334c3c3878b0f0a1e240ab8a8881ab2d1410440c982ce0412056c987015a037406c80d501920ae2050c6750c360b4a045c97b0666007404580a101e501364c3827b0cae25ec19987e90316013422e40a1802e02844f440e792f6025442780df8a9e074a06bc67914e227ca069c86301970a6c1ed40c7868e0a3a060c635046221c2055c97b0666260c334885512dd00c63cb8030812725ec045810b01e5020e3a287bc80fb262c3cf89a080d3066409c404d86b6274201dcbdf16710016002897d0a061a244bb40278f6e10c4216897b04fe19b417082dd034617240ca834d027604340e9400b8f421a4a002c709000a1fdc28180530106002c38f806712f21f8c19e8549060625ec0998aa9095d002e002800b0a92150c554804c80170014098898900a61a2428180050fee25ec2fa8027098a020c24784990d5607a4005807d0126113c0348699001e1f6c13081a50eca1d844058a710c36116c27683ff00760d1c1a488550666118c54582f3040607fc126403b812e18dc319882d0a9614b454e810f0c7a2d8438c803b08be05445ac40938fee140c3f6849b11b629c2040c8db14e101f6002800b04c2140c3fb8027098a020c24784990d5625ec2fa868900a62d6c06b87e50f2a132c22780690d32113c3b2880b16fa22b2005c9890016020421b80050fee140c4bd85f500a607a413080270106123c24c86ab01ca1a241a083b10126113c03486990eca1d643b0880b01560e640098309075a04cc078869100fa039a055c4c5074e05fc1088b7d01a5024e3fb85030fda1e543cc84cb032d020600282610a061fdc01384c50106123c24c86ab12f617d4344805316b61f9452e844f00d21a642c2808110162a8c45b853501a61ed441940838456065a034c9830d4a2b941d5852c801700143fb850312f617d40728027098a07a4344805300160ed41308083047e141c2748437047a0d2c32f852d12d60e9c247817f092a0694249819713ca172c48b849b09962ac416983a3001e10443b0809709aa054403e80688107140c5ad80d70f2a132c0cb406991c606f2033c71f0fd901363fb85030fda1e54508403d8fee140c34481070cc5009e117822d0181003e4bd81e901162a5c416810b0a59002e01c803d0dd500164c380050e3e09ec3848a30800b1c243448503001e20244c3800b062e03a417c82f1004e014c02680050a7614ac11286c70b96065a026c987001e002c18b86890a06202418a82f9061e0bd4178802711d6273c0cd819f00a60134344850301d2014c03388eb139e06640ce85030d12014c29d869d0a922b2406d852b13061eac11284850c262c4422d885705ae1194046809300d2238a026c98b01620b5c16d804d0a761a742a4852b13061364242809311c6215c10a8459085e2622026c98711d60bc40cd819f062a0c3c4c580b105b61bbc17c82f705ea273c0f4897b0a0e03d44b788e31306020c36288db131200542cb8a7114da09cc45f811b151500160f4897b01ea25bc07d813311c6260c002893f0099020e4c386cb131101a610a845880cf07a44bd80f512de03ec09988e3000a032c026c49d00e2117a005c7091a4a009c0cc819d001e20244c386bd19e606842818ba5001607a43448053009a32a4033898b1b4a01a445e85ab067a152468181d3163a02b44c18bf30f2603a44178bad110a0f9c56c8b91060219740558b450b4a2ff442586c1005a23144c48987033a35a468186bd19e61f5c6c186cf0ed2357465e886f15be2384327823680e315bc2ab406980ce262c0138199033a003c40489870a0607a434480530b561f9419e854903a6260c03481090eca1d8412c89e5107501a6013819d00a6140c00788090fca0cf4033898b0b5606642a481d313061a240f480ad01d20134038847103da07bc03484b901b614a43038411090a05cc097876100fa218a034c00f00a607a44048027009a019c4c585030b561f942a4844f015a067419e819903a6260c34c807103de073c0f68471130e1a240748a3111d6273c03482110a061f9434480810eca1d8440580d304de22dc44e812f12ae265c41d84430f8901fe6818cf319521b0401688c5197a)))) (q (q (ReplayFast.packedGroup 6 0x34744378a9514b21d8c6af8a8707b205545788bdf167101de4c18713010217bc4c38075832e2c842e6849a809b32f433781468093023417189de808308cc01b826d0626083c151825c806b0464063842f11fe02e200fc049003e1c4c040401f907a05b42fd8041003e244c2e1401f806a01342af801f0d1217ec064807d02da13dc0c0827b001220f402085550b86105c20d841d121a242c4c4870111aa02645bc80db094a271409f8193086a070c35b404994aa25f2020c035009a157c00f86890bf6032403e816d09ee060426180e10f66164c0c98049027e02ac04b80950aa2010402a8701107a235427b800911b61c844cb86c910f22714447855d01b500d641e87c702da013427b8181003e1a242fd80c9107a01f42af807700ea038401a815d034d00d6261855f04f60cbc2c98049043a00d405583c5077e097c1328097012a048c5778565022a11d409481d716260e6a03ac31704f61ecc0ce819907be11bc00d404d80fa20f400f816d0bf625ec48e84f100ea014419c81e3012a11cc34482690cf225f42e58167098602fc0558417083a0f7c4c4804d04ca02f430940bf82da007c27884730d1217ec33c85cd0b9613d2055c9b70f6609942e4407d803e05b44c384eb00e901de00f816d09d601d62fd883d1226170c018897b09e2014404a84730d12286433c88cf0b961734055807c803f29542fd897d01ca007a020c8170959007e4c4871300821a2446d883d01c217ec5628a7100ea007c00484f711aa22fc04c80db05021ba43b9872d0a8d007e0b685fb107a236c538827d01c21a24020801f158a25ec04a84f5066609ec0f180bd008a25ec0bf889102a61cb4398845d08d22b842d8847300ee26ba05ec97b12fa1c2c0ce80591542153c0bc8473017a02fc09580db08b20004140407584fa236c5388ac500821a2441e8503019e00240ba890b11ee01d425c855a82eb033c004850304fa236c5388ac5107a010434480e10bf6235445f817511f205dc37286e9138612e43df41778ee61cb43988ae10a56267c447887a82eb17ec484855b0dea036a067c16d0a06060400f841b04fa236c5388ac500821a24070897b012a05fc4bd80950a0613d4396873115c20ccc373852b08d2153c2ec401f8e2620f42fd898712260ab44978933098a01043448ac50a06007c03ac8d5117e2de200fc16d130e01d4281899d04fa236c538879f0bf620f448985c3055a2864020868901c225ec378867d084e1db43b9840307ba0f1c00f8537073e201436440418e26262456288c304fa236c5388191107a05b407085fb072605dc0c1831711aa22fc0d1840f12161ec43f580cf0082002427b88ed0a46188c0ba41a38bf620f413d88c30726170c160889283231c4c4c3898902ef286456288c3072605da0c6c2d5140d060e4c388db107a15dc38985af02ba171c2e589bb008a25ec04a817f0e4e1cb451087e282ff16e43b9833d16c905de41e85fb12260ab4497893302da170c0708ac500ea140c3af88ed11aa22fc311899702eb203c2dc416f885e0a52026c987009a17220b6c9830bf620f428181970d06172c2e685ed0e120054051404d8386013208bc9890c5a045a051ca3b121624342fd89db014613ca0b1c20108b10036006820482bb20f42bb85af0b9617b20aaccb3198a142a00dc01b08b9053e4c1808d169e06ac0d681c4829320343544133826606dc4ef40c59816088460440c38566030c062817c828f1b3c327414592c215ca0a0c6f70ff104ce0d981b50319046e288862e801b058c006410b9636098a05cc0b9058904262f7824881c7093c48240e18a06018e031800f0d12121c33e822b0bf22b5c37d891680eb262c41e808104fa0d4a021c41b065e25f408c842f01720a4c22c821710ce01d407180e116b9008e20d800100861bbc149802281a3126c558403d8cbe00f42628689083604cc1fa85c10bf6244c3dc87970d021c1c26586e10f7d00f6384803c80c7140c031898b0bf6003c344867c8133262c2b185610cfd018e281806280ff19741b5406380c6260c00784fc80c726240318987001e1a2409986f280c7106c4c3800f0d12014c46d87010266262406880990102018c243867d09fa08ac2e285fb0bf22b5c4be86b90df600043748135116202ac22084890ef61cc4396814508d2261c202841b04fe002c00982f706160bf4122865708ba264c54585f11686219a031c0d113121a2400781330e02236c6c1841b0d9e261c13f86bd00a6349408588bd039a182c3fd83e700c60cf4405897b163a2b944be8b9103ca2e946d286b903c61e4c32e8b07034204d405b884301ce2d1445888d509fa111c599852b104a22fc18c81090b1601ac03f4099930e26242028689001e04cc04c85fb0cf903464c48689001e1c0446d898700a61d6c3b481470102280c24380c70cfa13f411585c50bf202ac56b86fb12fa29b44588135085e046c501832f08361fec005847900260c2c0a083b304ca0c6c0688292828f261c4c484050d12003c09980990bf619f2055c983015625ea0a2c6890aa62c920a0c41b0f661caa08dc97d130e1014143805f0726046a02fc74300bd04e6679898701e6342c52f88cb163d04d60b381428157078c05540d597ea0352099c50d0cf900ee01d8af0824f2f7c5f4403d8a0600f452e412181be20bc425411d8e26) (q (ReplayFast.packedGroup 6 0x1f5c25f80590a9e129c4ac4057902e1444380808111b6023c0fb84610b9a122c02b4019803e262c0ad87010102101413f8015085e106c0f1809500e61bc419986e70d4202d40a980b305ba0b8421980fd1516116400c812d00021dc4284835106e60a2c40b87f10486077a060c0ed0a2a179201fc9870e02020401f83fd0d4500fe38088db130e200c2628689003e262c01f8291002a106c4bd81e3012a1bc419986e701c218343b98781017a1f6c3ee852d0cc6153c39487c0817f302460580c50cce17fa05ec97b066602540f1897d08361d7c4f580dd01b204b40cc817d02e6059c0fc406397222e9432e8184807f261c00f898b002a106c4ce803b814200ce2fb85cb032d00163808033002a25f446d80050076018c01f801f1316101434480e1017a005404084f70d1213145378229017102f64f884a5102e16e439a8240807f00544be88db000a00cc01d8063041e007c4c584050d120a441dd80130e2604441fe878308821ba456b80c9007e02aa031c20f003e262c2028291077610bc20d897b03c6025419986e7047e22440708503009a224c2d485d910aa153c000822301b6176a026c09503c6106c1a18351025a06b4545837080771c4c01d803f130d00ee04089870066007c4c580050522236c00a841b12f61bc407087730076261c26286890e6a1baa019c005002a007c4c5869712f61b9c4be806311d60c4c34482910bde10bc28c819701ca013431d86350c5600cc1b34063800a261c026c69712f600542f7801f1316236c28c81970c7618e42e68aa90df6030201fc8170a221c4c02685cd091600fc251404d8e260204351403f8e6a16e201dc71312fa00e414888db0776106c04a86f1016a0ccc0a9874f0a1a00ec40b85110846034201dc97d007e0cd41c9812d0fba059c19f400592fa2e4446e81a1183e007c4c58015083632f46d28d831a06349438980810d12267428180a1130e33cc35e84050172059c5d280ab160e0794223854d016e2d1405e8b91003e262c00a86890a06106c3898081133a02844c380b9174a10144be816701562c1c2a6844703ca1af46798d2511b623740d08c1f197a36946c18d030076005404a81e3003e262c20d8713010226740508987041e1014281868911b625f41dd842f0bde146409280e50c7618d43158005031a0b8c47580330d7206e40ca804702b100ee03187af01be03540ee804d005a342c4628d1d152a164401d860b163900ee5c880ef12fa06845d2865d01aa2fd46818581150e0f640aa826301ee00ea05ecb3b104a25ec58d8121030a1a5c4ec81dd009a2fd4131802d1a1605544628d1d07b22a5454385910b01018e04a841b05be018c0c6403b83a200ea055c987041e25f41dd803903c202aa05cc92b023900ce34488db12fa0eec421834710e21ba426584630972116401981bc81570c841eb40a18a061a2438984a90fee01d4076897b0bea14342f7815f03c602540e3834308ba011c2a78ae50a5901fe0cb85cb00e900561f3801480fb171450f8976802b00544be801f1b4a2e440d0807d0d7a260c34b8b1d01422f7c68186cf197a307c5f98983105e23742d388851952161c45d80ef016e1e345ab8adf0b4623146ae8cf30c9e342c68e856b1b062fa43308cb1198a2d541ec858f14b21d8c6af802b0ff20e845d2807e814300544c1807784c21314344870111b617bc2818197060a020434185cd0d3e034424d880b0c36028422d86270992026200ac989002a33cc60f8b9111ba260c34b8b1d01de02dc3c68b570f3a01dc4be897b00fa0c4c35e81a1003e262c148882f17e632f46d28d831a06101410781071aba02ac5838ba5024e19840ee804d005a342c4628d1d0ad62f7c32e8d5d19e6340c59c8af102aa0f642c78a590ec60b9c6af86cf01ee05040154015931201f4107897d0776260c380808104c2131434485ef0a06065c18286830b9a1a7c068849b101602845518627002a210c38140ab852203ec0ad897b015608fc54540ab92f602d41dd856701fe040408181b080fb01f44c1898704c21c04262868911b617bc2818197060a020434185cd0d3e126c068861b0142202c265862707fe026638083f7154622dc3bf836309dd01f6389897d1082307c5c888dd13061a5c58e80ef016e1e345ab879d00ee25ec4c384c50d1233c40d0801f0bde20bc5f98cbd1b4a360c681850301ca1fdc0cb830501022e9434185cd03d21a7c32e849b168a1fb4330880b03ba01340168d0b1192357403e8b07053602641858d6917be05c40748b3912422bc4236815519ee206c683811f0ad61bdc18880f7015502662818689130e13143fb8d83003e262c6d28cbd130620bc2f78077183e1a5c46d897d1082039418281e917222c745d2865d0102065c2e6849b034203bc5a286611a06237405b878d16ae33c40268d0b0f3a077401688c900fa0a6c37587ed101600144bd833302e2055c3bf80a10e7a1dcc04b85cf0dde298404c40ab8d2a296204cc2ef014d01f66ae898912f60ccc678897d03422fcc4c18d03049213e4080839317be0bb459c8d1d15e215ac0aa8cf71a0e34642c78a5905cd01de1f38c1f172223744c181e5016e1e345ab80770d7a127c5d2897d03421c4c0408d250bde20bc5f98cbd003e36946c18d031aba1a5c03a8b1d19e619745a2866103ba01340168d0b118a) (ReplayFast.packedGroup 6 0x2e4446e8b070ae602dc60f8cf312fa06845d2844700c619745a2882516ae0774016803902ce03942fc811280730004002801f131600544c3827f12f60384111833900a21edc278847300e225f433688eb05ba0b846b4841b012a054c0f180491b4a360c68183ef01ce0a340018059021a14bc06d88db078a196c53d86fb00d626246ae8ca902fa072c09c4023802a261c4be801f131609fc000800512f60ce433688eb03c60144466813d02c2065200ec0511156099439540179a06005a00ac01d003e262c00a801d0952262400f898b0002106c002832f007200f44be8119085e053c009801d0a2201a428685f90086059c09a800f0446008c20f406980661a2401e897d000a0464197801d0a22000400f898b032e19f42e6849b01a21514432802305a5010e4c5841b12fa010c10c8347040207f41f988e306b20d7c0f940238df6008a01ec01d00ae00cc01e898880af1444344852d0fee00cc2f9853d0a72050c43285cd123100fe046809d038900f6262801d0a221a2429687f712fa00f407281350bf214f43bb8952807b00040098005065e131400e85110d1221a4242852d12fa007c4c5865f01a21ddc29e8539104200f437d845b06162a4401140398d2e00760028001123a1a242788473003e262c4bd8011012a078c19c805112fa14b4044854f003a0014000891d0d1213c4239852d12f6078c19c805112fa007c4c585ef09fa039431c80e710ca180c4bc401d933a00664bd809503c6106c0a981d311c604ec1a1806d0a1a109451340179036342c3c8868d0b4100060008697130500366818271010e0062000c01d0e02236c6ae8b9111ba2c7407780b70f1a307c5ab879d12fa06844c185ef174a19745a2866103ba0034679802d1a06261c35e88c5195203cc6858d1d0ad6001400b801f13162624202897b00a20ce43448001196226746d28d83032e140c28c87fb03d235a401c803f130625f458e8b91174a197460f882f17e606845788bdf167100fe32483d90b1e29646b688e7080e35ec01f868907c209c4267807105d2097c2428122807f022c17c8acc80731a244bd8051021202b44ff401d802e25f44c1800d003e262c4ce8689000a25ec19c80510a0613f409281e902ce141c08b40179722237458e80ef016e1e3460f8b570f3a25f40d089830bde2e9432e8b450cc207740068cf3005a340c4c386bd118a1a24002882f17e6007c6d2898b1b06349401980e50a3207a44c480390e26140c6928987133a25ec19c80511b0610140558b0714623574437803f002e0074049856d0ff612944ac853300f611ec587403f9aba261c35e8cf3163a2e4432e89e112f625f40d08d03007e03dc1738a59152a3474685808319662bc45ef8b38807f261c35e8cf312fa06845c88d030fb232cc0418d0b1a3a2a542c08a8707b2079c5aa4039995232c40798d5d1a1621bc68e8a950b022a1c1ec864915e22f7c59c400d9306003403b400182ce0f9406b8001084900364c185ef0052001400f898b001a25f44c483bb12f608fc26285ef0d120ce40288033032e140c07285190fee14b411481e905362a7404985071516081409580ff00d2208c105400d8bde26244bd8051067202d407c897d046600e41dd800d02ce0e4c13584a704160442006c97d077600e44bd833900a2287c1f5822702e6141c095800c80531c4c03f4015852209fc2548986800b00142e280150052261c46d803f09fe13ec3898646807f26242e28687017100a6002802900ae13dc01f4057802a25ec04a81e3003e262c4ce80050b8a1a1c20d871300fa140c01987f70e1a143453b80a10bea19a41a1809d061621342d4403f8b8a1a1c2438679001e17dc2fc871101e2298c37d402993120014343801f1316005420d802912f612a41fa850d00f900a646d85c50d0e1c4c03e83cf0ede17e42f780bb0df619a42308294803323845aa840707b21932002c989003e262c01f827f0d7a00143678ca9172223744be81a1183e005420d8cbd1b4a360c681808111b63574014869713b22fd45d281e5088e02dc4f688bb16ae2b7c2d188c5016632a465e8b9111ba079405b89ed16ae2b7c5d28bf51aba236c35e870112fa068400f8da51b06340c00c8bdf1636197406a8b391962076c66285a11a1634742b5805719e60f642c78a590ec6357c01587f9102e0e8415280bf15e102ce583854d01aa32c46628b550b42342c68e856b00ae33cc1ec858f14b21d8c6af802b0ff2205c1d0826316361bc4070860c805332f400286cf183e32a45c888dd0b4e2c7407780b71106161c45d801512fa020446d870101c2007c4c5841b007e09fc4bd86f10ee61e0404a83330c1a35a405e81e31aba1a2420286bd034236946c18d030ff6140c3ed80b902ce2e94031865d19622d14662882516aa2d5c56f85a30b4223146858d1d0ad602cc00f898b12f61b9c199809503c625f420d829d10a60aac153854f057e00a410d40b387b2163c52c8d6d11ce101c6bd865b0fae153c2ab40818d12007c4c5803f04fe1af400287010d9e32a45c888dd0b4e25f40d08c1f002a106c65e8da51b06340c692860b0dda140c4bd8b1d067a078c04a80ef016e220c2c388bb1ad2038446d808102fe357405087830f0233cc5d2802d0cba23145a2886f104a2d5c56f864f1a16347454a8a591ada239c2038d7b0cb6))) (q (ReplayFast.packedGroup 6 0x2af424283ab00221bfc3fd898b0bf61a2440b82c10012158c2dc88470efe1cc4271401192f600044be83b1131617ec09889870d121b340f481970942140c29f80950bea153c49382d70aaa00cc2f6898e801b000c00684b9131617ec0cb85cd131617ec35680330bd90036000897d0006262c4c483b10a061a2439c897b0bf61b340988987001e07a425080050ff61bfc224824112b20a6c55e85f5090a236c0068011137a18e42a78025124e005435640118a0600044c585fb09421a24366800f0d3e25f44c483b10ff6236c39c897b0dfe17d40988987157a24dc0f48011004a2b543d686330a9e2b9c493890d12160b6411a8ad28023262c2fd86ad006617b2006c97d131600440128ad50c4e00340c64015815e0192008c97d13161ab42d9806507b62944006c8eb0379000e4c4899d0006140c00680030a061a2400080110c8a000a008c9830de614344bb400d930e1fdc262818f001a00041a0843701761232006c24b0f321e5449e4007807e1172001c011000e00344c480e10bf6065c34486cd0066088c160801f130624dc00088db0bf61fec28186890e662294001400d801a2622008c989002217ec2b8401180020d0400887fb130e198c39e8735000a26743448503098a0a6c32f852d0dfe000401988db011e034452e8777067a10dc30d85cf01c202ec22d87730cfa219437781e9012e0b642a782ee802300044c380110002140c32f86ff086e00cc52e40118d12140c2968341133a02ec33e83ab032e236c3fd84c50536197c019889f114a09840688777122e202c40a82d3153a0ac41f883871306192c04c400d8dfe000400681890c160a0c4c1400d800225f44bd87fb0dfe140c2fa80190a3217bc3448125000e083c1a0827f02ca236c452801100021a242818125114a236c019897d0ff61bfc28c81e90bde001c0b28437072e01d43f4800c80231b2c2aa8003005208f42584003868225f41da8165090600342cf87c30006067401b845f07b612fc0de400d841e10141a083b504fe130428b856d025e12940694007800a1bfc000800d102e03842dc877d0efe004400380090039004637f80010c1610dc0c48983142a2622006c00d002200040708005000e236c4ed85fb0a061a0c49b81970d121b3437f87fb00660154111889f114a09442f682a90146009425984570c661c8444488788023007c4c1400d8ff61bfc281897b0bea25f400080230ff61bfc281897b0bea25f4000851903d2003400a8988801b26243fd80050dfe140c0008689024a227c15488db0bde27944be83b1195206845838285174a2eb40a28b910a9a2d1460f8661196202dc4128b57197a2b7c3678cc516aa005c5f98519105e369435e8d030b4e220c2bf88bb0b4623140b28d5d0ad635a41ed800d11b61a242f7850313ca00cc28c869f0d06049429684c50eee0984558891705a6104426584c90131003667983d90b1e29646b688e7002235ec2ce8d791ad600346af40238032262200fc41b0ff6001437f850312f617d404a89e30dde0004070800711b618340bf880b102a1dfc00ec5fb032e1a2436685030066015411188a5099617b406d83ab161500664c1841b12f602544f1827f0cda078c0b2840507622bd426e8027008e012c2ec88ff026e013200ac97b04fe19b40b2840515ea13740dc842d004e0174025812d11fe0cc2006c02b0ff200341d0401192fa1f5c32d819d097e0ba424281bc801b15345788bdf16710016000800508ce261c281848d04d21914286898315ea2622002c00107861a244be8165000a262c2fd86cd03d2133c4c585fb0262261c34486cd03d2065c019883d0b9a17b4200867b13061554261859309e90016000897d006600142fd81970b9a262416784f4800b25f46d280110066307c00083c30a061a242f7811b024a13f44f28345027e26245838285174a2eb40a280b712fa06845c8854d168a20945ab85a7110615fc4bd83390a060004453897902ca07a41e187e900a2062c0e9866103ba2fcc17687150336067c44f85cd11422c7468180611a4a29744c38cf3080a17640168d69118a001400687d91966020c6858d1d152a00041e181650316261c2ec840500c234941a083b10a0625e46ae886f14b235b4473801502f6292c109831d090610c453d80b106ee029200acd030c921fec1ec82a9150e1f5c0d440119312260c2818001085e004414a897908c21c6c00a4011800201844c189c702ca0f0c28186890022015c4c38af50f9e137428688ff086210b40e0804f09ca04cc32c4015914e2b5c0cb40119306106c4bd84f100a20ce40f1801101360062006c33916622a0c07588e3042e029a002c98712f60ce402881e90a061a2407a830d11c6085c106865705b60adc3fe8555094a032c31f400187ce26244be8005003e262c0068015130e000401a87090c162472006c0230ff6228c00f898b002a261c011898912fa0004002891f0d7a340c6798c1f1722237458385730d2e1ebc5ab879b03422e942a680d503ba00b44628bf513b213dc3448da5001a059c05c400d930e106c4be87b3080a09fc5838b911b060034384898712fa017c4f884c7077602a4252804104821214493400d995206846ae8d69174a261c13f841b00921af46798d0301e632c46858d1d0ad6003400e810b0db5008e01187fb002a03841118d25163a) (q (ReplayFast.packedGroup 5 0x261c288827f002e004401785e2802f1ff418b84bc802b14440b4400d801a00142818268801b2624001897d000a17ec000816502d600340178196801b001c00186ff000a17ec09887970fe62c54281875f0fc5001e4c48007000600142fd8001005e065a003c983006200164c4800d000e005400280011316106c00b898706821a1c37f85110fe6205c03380bb12ed00364c480150006001c4c580010682006400286871482003200cc97b012a078c4c5841b000214342f780bb052e05343348295134e152a003c015000a262c0008007131210dc28886ff14e6261c53286f2800f26240038987000200544c580050d0e1bcc2868a410019001e00a897b012a078c4c58001086e1bfc20d8003003214342fb85ef06860304334833d0a96269c023829502be001a00cc00514821a1c0064015930617bc00286871482003637f89770a260032008c97d02ca1fac0484005931200440008003000a00644c58011130e09fc001840503c200044be816502d6001421b8511097a1ff44ba8971002a260c379802f100100664c5898704fe13744c18341017600bc28040158bde1a740ec4011800a12a4000898b000a00541a08291017600042888b190f321a240084015886e1bfc53940058002000c4c5897b002a19a44c181e3000a261c0398989130e09fc4bd897d02ca0ec40b5840503c20b1c51a82070e961fac0ce8101019a030a002c989000a00044be8165000605ac1d8898b068200544bd8019000600544c1897d1316106c002897b00020e943d2816f0075006628187f30e26260c04a81e31316106c0768b5b14ea17d42a5815f14720a64168804b008e117447f809f0296061c1d34015931217bc0008003002a00bc0cb4017931609fc36540158bde0014014401193ca245c2a04005931200044bd898b000603841118689066602d421b829112fa05941a0816b017600cc0cb802f0936140c33e88a5122e0b4c008800112f6262c00184e9052210dc1a080bb032e00bc1d88689016a1c2419984f913ca19f40f4810108ba001443280970c4e0544381400584c21a7c34c88db13160d04265889f0dd221ac002401183d2025c4c18045142d00362e288c1021d001626286890e061874108891b0da1000e2818003131609a44c48003131617ec34486cd001e088c001898b002a00344c180950006262c2fd8131130e00140068011097216cc2de89830d121b3400785b30a061fec55e86ff0bf6065c34486cd0066236c02a805b099617b450e804502fe15643bf872909e60eac298401592f600cc16040118006262c2fd8131130e001400689830d121b3400785030ff61bfc224824112b2) (ReplayFast.packedGroup 3 0x44c2898112fe001c0018004800f1a2427f85cd0446003c2434001930a2604000897e800b140c005400380662612000c00d000a06ec00285fb001a000c0008989002a004400d8989000e004c0008003000a17ec006897d002a1bfc2888987002e205c428801912ea0024008816502d623b401788db107a22cc2f185bd09c222fc3f589710ed602144d68053091601e402d80e3109211940b1401992ea261c4be816502d60f0c00c8831043a26b422e840b081a085c037832b066e099c553872a803717ec28888ed004200bc0a48709107a04142de84e10d16265a00cc98712fa05940b5831704f625d44e3801a8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008900800a000000040002000000000000040008000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008900800a000000040002000000000000040008000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008900800a000000040002000000000000040008000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 102, 157, 174, 205, 207, 219, 228, 231, 235, 250] 0x40008900800a000000040002000000000000040008000000410000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622b41882d)) (.fork (leaf 0xe21b43584d) (leaf 0x15687c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ae0e41a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd95ab248)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e675282)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xba56d236)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13a8c4)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf25dd256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x15aeae292)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec568ab)) (leaf 0x3c03886e0d81a028030)) (.fork (.fork (leaf 0x9611421803) (leaf 0x11562326a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x128820)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14968b514)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xca58d240)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x133e6027c)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xffdf83ee)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x14e8ec)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 11 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 7 4 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20238440861)) (.fork (leaf 0xe21bc3582f) (leaf 0x63e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x110619430)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdf5b736c)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x144681286)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc357f23c)) (leaf 0x2f43e83f07c0f61a82d03a)) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xfadee25c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1626bd296)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xb255d2b8)) (leaf 0xf21d439865)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11c63126e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xeadce252)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x150e9a28c)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xd1d9c336)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x140850)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x105e04262)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1528f4)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 42 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 5 4 (by decide))⟩,(low h 61 [62, 63, 53, 45, 29, 125] (by decide))⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 21 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 0 5 (by decide))⟩,(up h 58 [57, 60, 50] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 9 5 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xbe15c27847)) (.fork (leaf 0xe21b43282d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10de14266)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xdc5b1360)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14167b4f4)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbf57723a)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13b8c6)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12d82a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x15e6b5568)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6b8d3)) (leaf 0xf61cc31853)) (.fork (.fork (leaf 0xca13422843) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe75c738c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14ce92522)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xce595242)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x136e6627e)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x102dfe3fa)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1508f0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 49 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 57 [61, 49, 41] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c4f88f)) (leaf 0x108a0f)) (.fork (.fork (leaf 0x10b13f) (leaf 0x1358ba)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe2dbe24e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x146685508)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc6d8623e)) (leaf 0x20220438861)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13065927a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12f82e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x165ec4298)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb6565234)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0xa212423809) (leaf 0x139842)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee5d53a8)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1488e0)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd5da4246)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xae15429813) (leaf 0x13b66f4dc)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x108e0a264)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1548f8)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(conC h 3 (by decide))⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 64 [56, 48, 128] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec1f83b)) (.fork (leaf 0xfa1b43582d) (leaf 0x15787e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10ce12266)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xdb5af24a)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x142854)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xbd5732e4)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xb613425843) (leaf 0x125e44274)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf45e1258)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x15d6b3294)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba354668c5)) (leaf 0xea1cc29833)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x116e2626c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe65c5388)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14be9028a)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x121812)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x134e6227c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x101dfc260)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x14f8ee)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 3 6 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 57 [58, 41, 25] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023e440879)) (leaf 0xfe1bc2782f)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11161b434)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe0dba24c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x145683504)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xc4d82302)) (leaf 0x1021fc3b86f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12de54278)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfbdf03de)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10aa13) (leaf 0x164ec2298)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb4561234)) (leaf 0xea1cc32855)) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e635270)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xecdd2254)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x15369f28e)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x123896)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a66d4d8)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x107607262)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1538f6)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 55 [63, 39, 23] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 63 [64, 59, 55] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 21 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 51 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 58 [57, 50, 42] (by decide))⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 46 5 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb215c2a853)) (.fork (leaf 0x1da1b43284d) (leaf 0x2b9))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x134838)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdd5b3364)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14267d4f8)) (leaf 0x1ea39471865)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc157b2f4)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf85e925a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x160eba296)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc738e3)) (leaf 0x3c83d0760e81cc29032)) (.fork (.fork (leaf 0xca15426845) (leaf 0x11a62d26e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1298a2)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1468dc)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x122894)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x137e6827e)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x103e003fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x176ee62a2)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 12 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 4 7 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 50 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 57 [58, 59, 61, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 45 1 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c4f89b)) (leaf 0x1021c437869)) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11462126a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe3dc024e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x148689510)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc8589310)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13e8cc)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xfedf63ea)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe619431823) (leaf 0x168eca592)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb8569236)) (leaf 0xfe1dc39837)) (.fork (.fork (leaf 0xb212422809) (leaf 0x12263d272)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf05d9256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x157ea8290)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x124898)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1418d2)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x109e0c416)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1558fa)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 56 [55, 52, 64] (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 14 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 6 7 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 59 [57, 63, 27] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xf61cc1d833)) (.fork (leaf 0xda1ac3284d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1338b6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12581a)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13f677282)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbc5712e0)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x125643274)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12c8a8)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14a864)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a8b3)) (leaf 0xee1d439833)) (.fork (.fork (leaf 0x9611c21803) (leaf 0x13683c)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe5dc4250)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x149e8c516)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xcb58f240)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13466127c)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x130830)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x16ced229c)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 3 4 (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 57 [58, 59, 25] (by decide))⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 15 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 7 6 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xf61cc35863)) (leaf 0xfe1bc3582f)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x110e1a432)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe05b924c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x144e82502)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc3d802fe)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfb5ef3dc)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x14c868)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb355f2bc)) (leaf 0xfa1d439865)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1388c0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12a824)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1478de)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd2d9e33a)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x139e6c280)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x106605262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x17aeee2a4)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 55 [53, 63, 23] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 13 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 5 5 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 21 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 7 (by decide))⟩,(up h 58 [57, 62, 50] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 9 7 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 39 3 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xf61ac2d84b)) (.fork (leaf 0xfa1b43282d) (leaf 0x2b5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10e615266)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xdcdb2362)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x141e7c4f6)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc05792f0)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x128e4a276)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf75e725a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x15eeb656a)) (leaf 0x2023f4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac728e3)) (leaf 0x3c83d0740e618829032)) (.fork (.fork (leaf 0xca13424845) (leaf 0x13783e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe7dc838e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14d693524)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xcf597242)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13766727e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1035ff3fc)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x173ee02a0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 57 [58, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc4f897)) (leaf 0x10c16f)) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x113e2026a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe35bf24e)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1448d8)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc758730c)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13165b27a)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xfe5f525e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14d86a)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11b806)) (leaf 0xf21dc39837)) (.fork (.fork (leaf 0xd212423809) (leaf 0x12163b272)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12b826)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x156ea6290)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd65a5348)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13be704de)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10960b414)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x181efc2a8)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(bitC h 54 0 5 (by decide))⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 59 [60, 57, 27] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 10 7 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xda19426845)) (.fork (leaf 0x1da1b43584d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10d613266)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdbdb035e)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x140e7a284)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11d80a)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x126e46274)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf55e3258)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x15deb4566)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de39c678c7)) (leaf 0xf61dc39833)) (.fork (.fork (leaf 0xca12422843) (leaf 0x11762744c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe6dc638a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14c691520)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xcd593242)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13f84e)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0xea19422825) (leaf 0x1706d929e)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 12 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 33 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 49 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 57 [59, 61, 25] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 15 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc4087f)) (leaf 0x2dc3b83f0700de1a83304e)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x111e1c436)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12789e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x145e84506)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x11f88e)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12f65727a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xfcdf225c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1656c3298)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb5563234)) (leaf 0xf21d432855)) (.fork (.fork (leaf 0x109147) (leaf 0x11f637270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xeddd4254)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1546a128e)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd4da2246)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13ae6e4da)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x132834)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17e6f52a6)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 55 [56, 53, 51, 63, 39, 119] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 58 [60, 50, 42] (by decide))⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 10 4 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da1b42682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10fe18268)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xdedb624c)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x142e7e4fa)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x11e88c)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13c848)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf95eb25a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x161ebc296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb155b2b4)) (leaf 0x3c83d0760e81cc31052)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11b62f26e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe9dcc252)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14fe9828c)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd159b244)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13866927e)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1318b2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1776e75cc)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 121] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3945a8a5)) (leaf 0x1021c437831)) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe45c124e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x148e8a512)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x120890)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x13365f27c)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xff5f73ec)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1696cb594)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb956b236)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12363f272)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf15db256)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x159eac292)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xd85a9248)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13de74282)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10a60d418)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1857032aa)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 56 [55, 64, 24] (by decide))⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 43 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 2 5 (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xee1cc1b833)) (.fork (leaf 0xfa1b435865) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x133836)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd9dac248)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13ee76282)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbbd702de)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124e42274)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12c828)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x15b6af292)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722dc5a8b3)) (leaf 0xf61dc3a873)) (.fork (.fork (leaf 0xa611421803) (leaf 0x115623444)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1288a0)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x149e8c288)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xcad8e240)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x133e604be)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1005f93f0)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x16c6d129c)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 3 3 (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 57 [58, 59, 61] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 53 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xea1cc32863)) (leaf 0xe21bc2782f)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x110e1a268)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xdfdb824c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x144e82286)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc357f2fc)) (leaf 0x10817b)) (.fork (.fork (leaf 0xda17426845) (leaf 0x12c651278)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfb5ef25c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1626bd578)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb2d5e2ba)) (leaf 0xf21d439855)) (.fork (.fork (leaf 0xae12423843) (leaf 0x138840)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xeb5cf252)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14785e)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd259d338)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1408d0)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x105e04406)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x17a6ed2a4)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 55 [56, 39, 23] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 13 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 60 0 3 (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 21 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 58 [57, 60, 42] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 9 6 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xa213c2684b)) (.fork (leaf 0xe21b42682d) (leaf 0x2b3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x10de14426)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xdcdb224a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x141e7c284)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xbfd782ee)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x128649276)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12d8aa)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15eeb6294)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728e3)) (leaf 0x3c83d0760e618829032)) (.fork (.fork (leaf 0xca15422843) (leaf 0x118e2a26c)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe7dc8250)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x14d69328a)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xced96242)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x136e664ca)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1035ff260)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1736df2a0)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 57 [59, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 8 6 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3545a895)) (leaf 0x10a16f)) (.fork (.fork (leaf 0x10ca17) (leaf 0x11361f26a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe2dbe37a)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x144858)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc758723e)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x130e5a27a)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12f8ae)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xd619431843) (leaf 0x165ec4586)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb6d66234)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0xb212423809) (leaf 0x1398c2)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xeedd63aa)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1566a5290)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd5da4346)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13be70280)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10960b264)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1816fb2a8)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(bitC h 54 0 4 (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 14 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 6 5 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 1 7 (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x20230440841)) (.fork (leaf 0xda1ac2682d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10ce12422)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdbdb024a)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1428d4)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbdd742e6)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0xd613425843) (leaf 0x126645274)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf4de2258)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x15deb4294)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c678c7)) (leaf 0xf61dc39853)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11762726c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe6dc6250)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x14c69128a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x121892)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1025fd260)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x16fed829e)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 12 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 3 7 (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 57 [59, 61, 41] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 15 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f44087d)) (leaf 0x2dc3b83f0700de1a83302e)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x111e1c268)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12781e)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x145e84286)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11f80e)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13d8ca)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xfc5f13e0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x164ec2582)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb4d62234)) (leaf 0x1ea1d439865)) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11ee36270)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xed5d3254)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x153ea028e)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd45a1246)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13ae6e280)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x10760740c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x17def42a6)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 21 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 58 [57, 50, 122] (by decide))⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 24 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xea1cc2a853)) (.fork (leaf 0xfa1b42682d) (leaf 0x2bb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1348b8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12689c)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x142e7e284)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11e80c)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a64d276)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf8dea25a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1616bb296)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb0d5a2b2)) (leaf 0x3c83d0760e81cc31032)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11ae2e26e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe95cb252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14f69728c)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xd0d9a244)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xe214427811) (leaf 0x137e684ce)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x131832)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1776e72a2)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 0 2 (by decide))⟩,(low h 57 [58, 59, 61, 49, 25, 121] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 16 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d4568a5)) (leaf 0x1021c437851)) (.fork (.fork (leaf 0x1021041e839) (leaf 0x114621440)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe3dc037e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x148e8a288)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x120810)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x132e5e27c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xff5f725e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1696cb29a)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb8d6a236)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xb214424809) (leaf 0x122e3e272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xf0dda256)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x149862)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xd7da8248)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13d673282)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10a60d264)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x184f022aa)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 56 [55, 64, 40] (by decide))⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 52 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 2 4 (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 40 3 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc1c837)) (.fork (leaf 0xda1ac3282d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10c611266)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12589a)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13f6774ec)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xbcd722e2)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x125643484)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf3de0258)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14a8e4)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b8b3)) (leaf 0xf61d439833)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1368bc)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe65c5250)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14585a)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xcbd9031e)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1346614c0)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1308b0)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14f86e)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 57 [58, 61, 25] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 7 7 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c440871)) (leaf 0xde1ac2782f)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11161b268)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe05b9370)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x145683286)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc4581300)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12d653278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xfbdf025c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x14c8e8)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11a804)) (leaf 0xfa1d439855)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11de34270)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12a8a4)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x152e9e28e)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x123816)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13a66d280)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x106e06262)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x153876)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 55 [53, 39, 23] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 58 [57, 62, 42] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c2884f)) (.fork (leaf 0xda1942682d) (leaf 0x2b7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10e615428)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xdd5b324a)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14267d284)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xc0d7a2f2)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12964b276)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf7de825a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14b866)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac738e3)) (leaf 0x3c83b0740e618829032)) (.fork (.fork (leaf 0xca15424845) (leaf 0x1378be)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x129822)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14685c)) (leaf 0x3d83f0780ed1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x122814)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x1376674cc)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x103e00260)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1518f2)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 12 7 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 57 [58, 59, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec4f89b)) (leaf 0x1021c43786d)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x113e2043e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe35bf37c)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x148689288)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xc7d8830e)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x13e84c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfedf625e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x168eca29a)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb7d68236)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0xa212422809) (leaf 0x121e3c272)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12b8a6)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1576a7290)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x124818)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x141852)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x15587a)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 56 [55, 54, 64] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(prev h 6 6 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xea1942a845)) (.fork (leaf 0xe21b43284d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10d613424)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdc5b124a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14167b284)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11d88a)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13b846)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x15e6b5294)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8d3)) (leaf 0x1e61dc39833)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x117e2826c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe75c7250)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14ce9228a)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcdd94242)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13666527e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x102dfe260)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x150870)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 12 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 34 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 49 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 57 [59, 25, 121] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3345688d)) (leaf 0x10716f)) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x13583a)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe25bd24e)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x146685286)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc658523e)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12fe5827a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xfcdf23e2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1656c3584)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb5d64234)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11fe38270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xee5d5254)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x148860)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd55a3246)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13b66f280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1328b4)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x154878)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 54 0 3 (by decide))⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 10 5 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf61cc2d853)) (.fork (leaf 0xe21bc3584f) (leaf 0x2bf))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x110619268)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xdf5b724c)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1438d6)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc2d7e23c)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12e8ac)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x161ebc576)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb1d5c2b6)) (leaf 0x1e83b0740e618829032)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11be3026e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea5cd252)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x15069928c)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xd1d9c244)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1386694d0)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x105603262)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x152874)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 5 3 (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 4 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 25] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c5b8a7)) (leaf 0x1021c436869)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x114e22442)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe45c1380)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14968b288)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc9d8c240)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13365f4bc)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xffdf825e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14e86c)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb9d6c236)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a844)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xf1ddc256)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x15a6ad292)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd8daa248)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13de744e6)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ae0e264)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x185703604)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 56 [54, 52, 64] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 11 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb52310c9cb13c1187637886d28c3714042d646198d421ec2306c3eb0f81182e5e783c117a1151e3d6821b0a8d18061d8845c868b2ccc1a28b348bff2e945d387350e6e0b8a2fec22701d917ee3f180e68be72c1458d45eb96de0eb45b8456f97d615ba2e4c22101cd16c640d845a8af316c43d54571876211522a6c54d17e915be2a68bf2862b0c543d8455f88d2117212fc25f0abd159e2da85b08abf182c3d9455b88d2115a18ac313101e0c522acc7a7084e14e22abcbdf08e22f822aac6330f5d15365f783cb17e1151e3d681b503f1062e0c587a68a8b1bc436545438cae19643e145418c321ed229fc3d9101e0f6a0fec1fd0f5907e60fc87ac89130f2c24444fd88ae1eda140c28705020a92032c06509fa1ec228dc2910a3514f63d5812703a5080e101880503f914ee1a1833f05bd14e60c287a68a5b192c426864e8a571c4c38a82d48a53196c32a82e28a3f1a9428f4527860e0c24152451f8d4e0b8a28dc28b05490186030858a8a2303c407982de8a1f1eac23d80770391143623d845289df114c276c30306020a92275c05f01950bde17c82f70549120633b848089d30b2416782de89cf3044610443b887629f2272c43b14f5133e21d8a78899b10ec53b44cb887629d206ec0dd131d132606e898c898f03744c544c581ba2622261c0dd130d0f461e8898089830f444bf44bf87a225f225ec3d112f512ee1e88978881f103c4b144b9881e258225bc40f12bd12d6207895c8967103c4ad44b188c62402257c46311fd12ae23188fc8953118c47d44a784d2237a21fc43f119d124621f88cc88931124460446d889222fa21ac8b108da10d4451448788da227a135c79f04d5097612e860d0f65121603c84838742038a240c6eb0d8d0bfe17f82a4889f0db427b868109e110f65478619152110ee538800114e510de0c087a6804b038c01280e888570db433f868b0f62017c02d40498f5e0aa402482b0881f255c1c9895887a325d44bb812b8f4e04ac3d585570f690f3e4b287f512cd09be4c8899302bb05743d340dd93060eac4c240d781ae24b2005c00b127a24b4137800b0872118c49e80dd11e22404489800b127e246c492426f920a1fbc48340dd925a239c3f388e88017120406e8463120610e447a844f11ca10fc46a826f07a2103c2158437079e002c60f8c1d10c9002e0058872879f0f3c44044378876222a215c4371131103e21588a887a30f4445c426f887a231a06ec463087209a421f8449122e24644828907120223c447988e711c2233c46080dd086a103c45088a3113a2244137888e81bb22c445580dc8903246c494446d88da22341b0888e88db103c448446391ee0e5447c443984d2113c471426988c611b421c8435081e22cc45a88ad1142228c44e889104d2223a236c4491185118e21f88d0889f113c224843d1189113e21f88d2889322ec00188bc887f23241b688ca887b0f4421c88b687a310ac1e888a6885710dc2158896886f10ec21b8888887710ec21e8c1d1836218a21ec00b10e110ee1e7887e88730f4421a88a487a310ac1e88894885710dc2158886886f10dc21c8c1b1832218221cc00b10dd10de1e7887c886b0f44207889287a310ac1e88884885710ac21a8c19182e217a21ac00b10d910ae1e7887a881f0f44441840f08563054609885a8857002c434440f879e21da1e8c3d1081e305c60a885c881f002c43543d190f20f3e3cf887480171e6c4334009801220b400543cd801220ac00543cb801220a400543c18012209c00543ad8012208400540078012202c0054005800a1f4c00343ab800a1f440034395800a1f3c0034003800a1f34003400180021f2c001439380021f24001436d80021f1c001436180021f1400142e38f421e743df42df8f3e1e6c3de42d58f3a1e843dd42a58f361e7c3dc427f8f2a002a13ec76d001509ee3b5800a84f31da400542778dfa002a13ac601000509ce274800684e31334001426f8992000a134c4c70005091e00384c50009091600384c30009090e00384bf0009090600384bd000908fe00184b9000108f600184b7000108ee00184b5000108e600184b3000108de00484af001508d625480088467129c0044231890e0022117c48500110896241800884471204004421f887e0022100c43b001107fe21c800883e710dc00441f1875a00220f6c3ab0011079613f8004838709f400241c184f600120d3c2790009069613b8004834309d4002419d84e600120a8c271000904fe1378004827b091c000413b848a000209cc243000104de1208000826b08fc0004133847a0022098c23b001104be11a8008825b04fc0024119827a001208bc13b0009045609c8004822704dc0024111826a0012087c133000904360988004820704bc00240c7825a0012060c1190001023608b800081170454000408982260002043c1110001021604680048107022c00240818112001203fc087000901f6042800480b3020c002405781020012029c07f0009014602c8000809f014c002404d80a20012025c04f000901260268004808f01240024025808e0012011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12fc3ae8a60897f001c53744bd89ca12f43ae8a5e897b001c53644b5899e12d43ae8a5c896b001c53544a9899a12a43ae8a5a8953001c53444918922131c224896d097d12461378998890f121c26284bd096a25aa243c26f132d11b625486b90ada124423684870df915462a887a8854f00dc3d140cd96b22d5c0668b5707122d62066c6d90f61032e3d787a3006a033406582a70fbe1a32277c7b708f613ba08dc39302ae04a408d44f596662cd434586b289e30db427a84f08c031d2c39e44f980021a92183c30709f1016e1b6809100e6016a26cc7af09b218e22adc7b708d2180222ec7b705de11a42ad880508b91ee62ad87b685e30db402f82f100b50c163db83050a19113e2908583089d164e19d87e50669164636488390da1116e3d485931066164222bc7b708b6207c22b47a58f6e117440284568bf717ec075453f8a7e1eca047c395011d1e8622d87b688a7114c3db479f88ba1eda2d7c5af0f5516ae2d587aa8b1f163c3d4458d8b1a1ea22d6c5ad0f5516a62d487aa861f0c3c3d847298e521ed23c7c3cb0f1d12961e684a4819f033c3d145dd8bba1eb22ecc5d90f591a7634e87b084930004124469f8d3e1ec231dc63b0f5d1e7631c87ae87ab0f543d943af8726046a186c30d0f610c4618887b086270c4c3d84317862e1ec21d6c3ad075d1e6e1b6805a81a7034c3d1479981961e8a3cac0cd0f45034606887a285530aa43d7479386c2009a0c3c1870f4d1dc615387ae87bb0f743d943d387a61eca1ecc3d90f650f5e1eb87b287b70f6c3d9414187560502220c3c10881060e0c187a680ab000c02a41cd839a1eaa0e7c1cf0f55072e0e587aa83a307443d542af855e1eba155c2ab0f5d18ce31987ae8c6f18dc3d7400980121e622efc5df0f59162e2c587a88e371c6c3d945db8ee21eda22ac4550f6d175e1b684f0896f176c3d644ad8bae1eb2255c0090959112625b84491296250c4a087a301f1112625587a31236247c22489050132241a3c8c21d0409193e599864f16691e3614a829b05491df63d38127031e062a3bac227007a038a3b6c3b505491dae02682de8dfb1bf4457446b88d62f923b4c46b17c512ae25589368adb15b446d46b98d7223aa313c7ab00f2089c0e444d18e7a189431384d08c6b18d43d74763978e1d8c5e442d195c20b445714513872a13ec35d85128ecf28642dd8a1a8d532ccc3548b348a6f08b41d2853701c91d7e3d782a9034a0aaa3aeca57045a29523a6ca271452286450d8a0d100e2812396cae10cba2b8a359c6b30f85169e2d387aa855b0ab43d740c98f46032c3f580c88e5714742eb42b18ece1ed2044c7af05621f5c15640878112021c21b47158f6214ec38a471f8dce1b1a38ac7b105d60de418b46058a5218141714713815a1274102418983121e9a384c7a301a61f5c06747078f66096423483d4895f109c0a483fc894f135c319422d845a1e9a231c1bf037a0a921aec35d0d521ec221cc5690ad60b52207c7b3076210141ea43d186c213421e7c7a90b2620f42c740c1818204f415242698f56154c2da85aa81bb1a0433e82d481af039c3f280ec81ab0d0419e87c081671b2c42786c680170f3c38380dd07a210fc4b9840f095e129c00582690872118c4a9894112aa241448d80d5120a250446b80b30f45035646f88f301ae24144a088e701a9035e48088ef11fe245449280d71271129e253890f1236248a257c91b095e249449d800b12a91c1e137899c879f26bc4d68707079e267a383c43f12de130426484b984de266a21fc4b90e0e12ac49d843f095e249a383c951095624d4496894f12861fc44a044ab887e246c4914449886a242a21fc435094e244221ac4ab0e0e1c2421f84490dfa10d2384c56d11b91c1e35c88ec8dfb22ac02288ac800f298c0038a648df72a740028a9e8def2d941d28b628aaf1bdc2ab87b317821d445df46f78f5e2efc20e8bc08aaf2efc20c8bc088d711ac5f0867317bd11ae3d9855717c211ac5ef45578aae1eda367cc01079a300a258cc090012302a257c4a7122a12c435c843911e1129e25786cf0ada129a367c6b911dd15b646b87a911b201943d1426f932209bc3d6856d132510f621e87b4839307243d546cd8a9e162a35cc8e700f623a20c2cadb15de2bc45708ae315aa205c56641818f620bb4127831682071e9c0c0810303091ac617186ad872a0b7a352c267052a0922302c6050c751a862db85b50a511a6e00082890d3513e627b84f90f461ec4234837b04a60c3a34dc25104911a662c887a887cb2e941f28ba685cf0b9c32e87ae8d1f1a643d845898b121ea2346c2e905c20b7a0ebc7ab03a2072403882df03ba075c3e0468b96662cd41a286b90f610bfe17d82fe83a7074c3d5446b88d619cc3d9445988b21eda33ac70b0f6d0676198819d066d1596383870905a905760ae85650f5919ce3be87a88cdf1ebc15880490f660f741ea81c30cdd19c62888031019919be08a82de8cd317a43d180350199011602287a68ccb1ecc20383b307a90ef604d809f05490eee1de83bb054907ee0fd820510121782330cba50e5a2e9a32fc6b70d760b8a32cc7110f69106620c874d0f5d080e3d68221028a080a2adc2ef0ab5195e37386ef0f8519565f3847f17d1155e5ef8be10aae1dd43d8464f8d621ab4171462b8fee061a312c70f0e1a) (ReplayFast.packedGroup 6 0x2ccc1aa8b3491730b7c41984c9805e21e225cc4b9099122de4f789f6916b03ac0ce85108cbf2ccc32f8b3483670a6414982a4836306c40d982a49097192c425864c9167138432547558f5e136c3aa863491631eb4104814503f922be53f825f150122b612982a491572d5c1c68b58915329fc12e8a80914314443ca4895901e1f1c40a8b4f1036139444a45b38b662282453c82f0f391fa63d585b50fd12296271852c8c1f01943cc410b8a2203ba082c9431282041408582de8a3f0b8c28f860f0d45228e11080e2914316e43e1489f80ba1e6a44eca7f04b62a0244dc36d054907e60ad81f891330104433489783fe1f0244ac82117022234449cb8f11232e745d6488f8c2e1d84328435d86ba0b7a446c7cb0dee15343b484b90ade1322101c7ad0412080a445c5b705c5222614c829308c518d631a88490c6d221e27b85d68b5b16dc28185ac89ab13541e848858dfe1eca3bfc407095d19ae28385d6883f107c1fe40ad815a088407444718efe11c43d846678cd6199c3e148838a5a1ed2440c5010f5521fe229847b0f55028604e80a1054921f62f288750bc1096e12e825b0f610ac615884270c911fde3d7840b006a0aa20e6c1cd0fee073a43dc1bb03721822435c86b03111fa62a985ae84fb06d43f4427984f209f439e487982d21fcc0b745bf8f62095c19f83168b7b14a42df85bc908312b442085dc90ef0e6c04b837490eb15842ae82d490e7135c1e848718e221ed2157c2ab101a0aba2b3c7ab0aa6159a437c2e30a521844328486d8e061c1416a483f8bca158c2f046058c0a1eba280c5010b6e15e62bc883f0b591fa60518672833f06640cf853a8e2b1ec43d9825907aa0f7408a871483a71eac0e887e903a518ae3d3862b0a711db61d9876c90d7085c11487c090d31ec442d883300c60c52127c24f0491219e01480a1028e1e4a432c12102d9218e2ec85e1036a17d43d548618f6e11ec229885f837606e4152485d84a6092242dc18f032614ea426c145029612b241ec2090426177241cc251054a047c1dc81b9106b04a41d747f982ca1fe40b34833831e064c16f482d815a0e6c1ba482b8f5e096420b82a88ce7086c1048145040911c633984710f651f26019819302d51b86015815f0f251b7628a85d6871b0e3437087b08c130a7414f82a48b7b150c2de85288713182436c83890f61182636e87ae84bb097430487ae8f8f2cfc5a08345164e2c2458940d38f46034c3f087948f8b018c06747bf97122e62267cb7d16b6133a3decb3716911eee5878b288f2f2c3c591475d95ce2bf23a9c00715a11bf655e8ad08df72af456b44a989521bea265c4cb0df51be650f8a348dcb287c51d46df89862822367c9f314111ae64f98a0e897712ec4f0426f84de26f2359c9a313791ac613789b68d4b268c4db468b8d161f2459c468b8ce21f1c59246718ce21f145884671897e1efc57f44bf887a1ef4574443d800e1d745694007887a12a425f8007150d10f621e8abe8953182c25487bb1499182e2f686fd146d17b62ab86cf1441155e26186b91415130e26186b313e9130e25d86a513c512ee24384c31399121e13784bb137109be259826f1349009e00e801b0f46025c338400d801e00341b0803f0502009a218c2e90cc619b417086b0879b17b41e686df0ea61de43cb43a98df21b92136c3a904d910be218842e886b10d449884870d162522259c4350966182c499446b8aae11aa3e5c7cb08d520a65d18bb2904f2e8c5d8482197422ec240fcb831729206e5c18b92902b2d4c2b6480f96622d12405cb2f168920265988b428ffb2cbc5a147fb960a2c723facb0716351fc656e8af28fdf2b7c57947ed95be2bd23f3c4cd159110ee520843a8fcb290c21d47e3942e28aa3efca1514551f5e50b8a2c8fa727a44ff47d193d62802005c00b13b11f3e00589d6886b1f3c21a890c8f9f242449044b197f212c2264cbf7096113065fc8bfc89732fdc5fe443f887e2702248c43f137d002e21f800b1385112624889a6887f1f3c25c84c90982112421f89708f9f12444d547cd892226a2258cbfb096115365f6854c88d72f6c235476997b21da22abcbbd0aad1f2e5dd85568c732ee431c46f7976e18e22b6cb610ad913965af84e48bd72d742f586f716d117ae2f58b748f932c843e3cb0d0f8b2bec3dfcae50f7b2b3c3aec43d1575133654684cc898f2a2c26344c59512131237dca85097d10f6003875d0df62a0c21e8a928df71bec550475d95562ab221dca53087512f652884bc896b293c25a44cb949612a2003c7bb0996001c524875d14b1001e0038a668f7728cc37eca1d0d9f281c35cc9f10d67277c352c9c9098726d425dc26f134112ce4a3848684df1a2c13784c3097625a44a284b284df09bc4ca468b925e182e484891c88db227423644e7913611b2258c4e709621b3c60344b18962303a273c4e70c161b3c602460b896230322abc60b179a155c5e2460b8c162f5231cc6391796155c5e146398c162f4a2b6c56d0dee2db22b6c5eb16f1139627286f716d513962f58b76899f133c37b8b66899f17ac5b944cd899a133c21e8a9a899f1bec55444cd95562ad2263c4c7099a10f454c44cd8df62a9a263caab1565131626284c7087a2a5a263c6fb154913165558ab0897f12fc262843d1529131637d8aa2897f2aac557443b8876))) (q (ReplayFast.packedGroup 6 0x84c3d140a592421eb405281fd04411c463c682a50eda217201fc093007d09f624e827c8dc316143db85870aee21fa36ec58309ee1b72148c2910dc1157e38587b70dfe1c442af87b292af00f44ab45178d12145a4b4c6630d1a19b444a473587de1cd21d9c3b305da094c27c469d8d3a1ec2479c8f30f4d13ce2bd84f309fe175a31ac6350f5d210642087ac855f0abc3d746b38f9a1aca3e2c7c50f45256e2bd895a915f22bc3d549678ee6176a4b2c2010f81258e12482a492c31edc24d845487770eec1244785969e139233cc8710e161152020c0410f2515f63db86790ee615f43c240b181620a924afc23f05a925761db83b9054916263d485890b15256e27b892e92b30e741ba423f847e08ec3124633854e18ca04cc0990f451f6607487d901d5205640a881a92af024c0a388ce8fb7121c25d8621032e26c2076c0e90fb603b24aacb3b12a723e45a585ea92a3010c2e441cd839a1eaa082c021003e04143d1493d928e1b2436b893c929f12dc42385d8929b2b841738ae2902f1cb43d742dd95c2205c57142d985b20b743e047bd8f7a133a4a5c3a1008603aa4a3c683128d2526059894785de1ec24a2c7c10846065429c493f8f5a12dc2ec822d108e073a49ec2ef0f6120763d685dd045a17d43d3804301c91e863db8455103a1e82491c7a702b6248a49dc5230a42189249cc0f90f4511c623887a8908705340a782a481a303443d145899086162249bc1c105bd24d63d58a030ece283451144b38f46246c259489384be224a099cb9d026524ce36b87ae92631a1434482d4925f1a2428485d68d0f147434348c9880623223a6ca290e9a280c50646878d0e1bb4363485d84ce0bb442e48e38cfe238a306cba5174e0f94306492b9432170c50d41af841205a20d6c1ad035e1f02494c0750f35243e048809305491cd61f687b505be1cd44874927967e2eb45a78b9d09ca249612f8b8e9247109c21b49218a46148416a491f8f62095c18847eb81c61fac072491787121b5c18942398f5a148c11c48118e161ed23f0c07b0bad097619b88110669096e12d825d0f5d0c463d883170fc20c4211cc23d0472245c3d645a78bea169a48ec3890d91246603c833680cb01943d149178bca21d42ec491580060d3c16f491380720b7a487c00305c519be3d787b304b219ba292c525121e17a2488c20f01a9243e07987a28bd31e8c2f4802f0f292436091816a921717942f48168921301e4072455181ce015c0714123824615443d940258f3200940ce82de8cd72b345758aed0aff1cb455c86fc8a2f145c33541b78afe06dc3d5479981e201bc074407f8f3201fc3ca441f87fe107a481c7b7036a1432480c7af04b2101415448ff82ce04440b448fd81ea03dc3e048c783ca0b7a178c07705e115c63db84690ae112ce25988d2861b1ec41868819061d22ae378851d0d8d04ce5d686f70ed104be099812f0a7122561d582e28ec71d8c46340cd8ec603344558af116062bac44a4449915226cc3d3899f032e11244dd89ce911b1d8c4464815819a2052267c8ab019a133a2f5c0cd0bd51f3645487cc89972274265400791522274236800715ad131644e84c4898f227426347e7913a1f9a248c8a9092123ee454844884df11b4454826e887f22a421f467188da22744548671164510f6454889d08da10f2254c46d113a22a4254475388da22a444e87528dbf22a423686de8aaf22a42368556897f11b4454889d097e2bf2358c46d11521ac2305c8a908da182a2f6c46d115217b451a44bb915211b425d4487915211b424344b3915211b42594435915211b421a44c3915211b42618a0e8fa7002c3e947d180161f423e5c7630f9511ae3b1846a8c731d8c31c46f78ec61bda40fc8ab103d206e455881a89cb0334272456d819a2d542b648f991562dfa12fc8ab1701097612e825f0f6121260aa815905491a7e3a689ed13ed170e2e385c305c5034606887d5019d1a7634e88490d3d23de04b80e891eb069c16f48f383061ffc0c548f195c210c457148ef8e7617621a8c34906a21f02032c0650f5123b6144828f054917163d484fb0b8a1622475c7b106f60c5241dc7b116160d1441d48e988da22a44d984ba91cf0b2c16687c091cb1bac36948e38dae1b22470c763173e1d64414846b0dee237e2a687690ade2372457c5a91086169a2bfc57f0f511f3e2f287a8801722a43e7800b032e26c2005c491001522ae4388b7a9153259445489650246259a454c7b30aa2259a3b1c7630f6911b623687a2913b22a43d8889d115e1eba066c7a3019a22ac3d748dd97fe12c246dc5170a0a175a458c7ad012a088445848d987020e2c3e04865831e219246bc39106e9080e3d680950405235645e85bf05bd234e4a180f9128123461bd83748b5b16b43d5403f807e233e01487928f0b1edc3c285da8ea31d4420c87b2919b01ac44f48cb88e6117e230845e912b2c0458c8b2b1129229e453863a8eab1ebc32d875480d301a444f48c987fe1f020fcc7ad043607e2463cb9f105222343accbaf172e2e6a1d4c3a90eb1231609585ae8b8328642e08a1a91871ea42db84fb0c3511be23784a490772c4c5938b3a8c371ea42c6883b0b1d139e3d585290d42186a21ac91b086911b6273803708d923065608ad4917f051445c48bd8f62018c1a18314832f27140cb89c69177) (q (ReplayFast.packedGroup 6 0x245432f497583820cca4b2ca1705c5117e23a845e920b1d4c3ae48a98e621ccc3e1489d8c4a1ed2435c12302d920c632688310ca11fd633182e288db1ef423684b9868a2c22235c63908d61da42a6856f097113e627684f88f7f1ed45cb8b9b0f7d1f6e3b4856e83db0aa415681ed12c9195623084650f8112ce48284b285e70bcc32a87f48d53195435447638caa1d8a345c9db120a1f6a109c2f313b6241410944cf8caa0bcc435446d85e624144ed8975099e227423688a90d162d22470c65511c103361798655019923a64ed890511d1223632a888c8ebb0bcc3ae400793b624144ba80068ff70bcc3fd45f385e617ca137c90504dd19c6179890513b625d4338443d920a276c21e44a993b624142544753920a276c3a946df920a276c36f4557920a276c2ab46b1920a1ac2305c90513b6182a2f6c90513b617b225dc90513b612ea21ac905086918864ed86208987276c48284c28fa7276c3e9400b93b6002c4f48a008a9b19542a6456f8caa15ba50fc2f31601279e4ed89e693cb276c4f24a1d85e62c0a50bc61110de20c43264a158dea260e2718648879f0f3c4c1488b8f6e1184239879e90071edc3cf880308a916d62da888a805b00b400643af823e0eba4c1c58f08b611c44c14a0f805a02aa44bc1230b1508961ec889707aa08941ec4a0b8f5e0df43fb42238f661edc230879f04460f7225fc9db05e6241421e875d13c212fa46fc65508d6237a504ca2513de1b3a503c6f10d9527fe4ed89050d62065c31049f589ba13524f9c6cf13e31b9425a49eb806a278e08f8167882e059a089c11303a520fe2fa839f8aee20fa026c083009a24da0b7c39f0955045608c811502dd259e3d784170ee11d463db867f12cd1d0e10487430ea21ecc43288be93c30b7456646558caa1ed45f3878b17d1195632a87aa8fa3276c4f387d08e9b284c3a6419f8e161eda0cdc19f033603520f1c5bb03c61eaa4efc49d0bb127760a587a6906b047c41a49db93b606dc4ee469f8f562814508869e93b31edc23482f508a9275e3db82fd08f626924eac7b709320bd42b849a58f6e2694229438d871a1eba025c04b05bd274e59d8994939b24945ce49cb8f6e0ec44e4c7b708f61ee24dcc3871371270e3d98259081d270637c84ca937f1ecc12c846907b926f6087812d03a526e601882b2936f1e5c3de43198a760bbc18c49b59432077c50d49b18f46018c1c380d0931304840b54487920a24b44698486920f12cc482c9050132241a2c3c9f9141a26220dbc1b70b0e1eb24d7c6d701ba16424d6c6f10ca525ee03c897a9357139456c49a988d20ec42b888030f3d269e1528077066126964118458934716042c182d48c331ec436b8618912b0d3c35b8894931b1e8c079898c93432b843468ae2933b2bbc0c28ae115c619b456086631256266e25a8a23147126664b48ae2932f047c476499592a62e2a40cc33110320cca403c6fb100d0aee02282bb0c91264e08f83d481030c3c0408316842725d410988a9113a11b43458b4c896b25d425a44cb92ea132a25ec97509791f964ba87e4887725d421d443d92ea10f23a9c9750ea512fe4ba84be9323011432648a18f4623fc4504895912a0b7a20ec751083a1eba4c7c09501f203a2176c2ed0f27098c124476d8eda10141fe4763972e1ed442e8b9d0ec620a45c5888d170e19845d640ab815600f43c9446788ce12924c6c7a3005e034a449c33b00fa0cc23facac115b606143f68b030fea2c5c3fe8b2b102a2cfc4108785112622324c5c04311452376378851d0dae1b2a354cb13165a203c40a88210f96153446e856f0ed21bdc5d68b9d124a1e1459f87c70d522c7a45bca270e9a1d9c45b46058086035a26dc7af0a52181426d86348e2f106438b887107a9170e2e187a88cdb2b843368ae2931328944f686ce881b10343a887ae90a71ed44298728930f1b5c36847bf97522eac3308b870f7d26165d28ba70e6e1cd24c1c12307a907261c486d70fed04363d5821d039e04340e449818f66103c202897f822a0f724bec1fd0b1525ee10e81c892f3148421c497780f20e6c19845b98f561e042dc85aa92eb291c0fe8a44887f10fc4d989ba85e72be457b82f30d061ec239acba50e6a2e9a4b9c7610f69181e3d9854f0c0e1c6e429871a92e30dd41bf83770f8113ae3d182a5014213aa0a9c7af080a0944154403f82a600fa064c7a3070e00d406445878b0e1ea228ac5150a320b524b7c19503221f024b6c7c30b721ddc2c7449f893e056c102496b88c625741d74787933e1acc4e789d1032e26c435240098f0e002247ccb3b167a1aa458f879690ff0bcc33f87b083472ea431c419b8336068c29d486b8f620d1458586fb15e22c0c58b8b2b167e1e144928b9d175a11ac2a684b90ade1da431c8ba917362e2c4a9883b1602201e57582d10cd51f8e2fa84ac8faf1f8c3eb8a191436284450288071405207e4ae84690f49206e36b867f0da51c8e2dc86a10cae192a2dec0a30aa702642ec45018f56140429685290b7a154c2d787250e4619222b6c7a706820cf442d886a83f707ec2ec425f8ada097a262c56d103512d625a84c4892312444e9443f887e275212fc25f103d217612f8b90899b084c59b8b4c898f131c44e84cd159517ae2638ac689cb131c56242138bd623e2058cb5109c902be05780b083fb) (ReplayFast.packedGroup 6 0x1bfc307cb8714e224945d28ba711c21cdc1f78b8b11e229e22e7c5f50e5516260c88a5a83eb2ae44cf88fb087e279c4f689fb09661e1c4f289f70e9a07c45178a3d097a13943e887d70fca1f9c2c48ab9133e23ec21f89e713da27ec259878713ca27dc3a681f1145e28f425e84e50fa21f5c3f287e70f5e0b443f781f48b132b3456c87ed03eb2a645a38ab9133e23ec21f89e713da27ec259878713ca27dc3a681f1145e28f425e84e50f46246c5eb87a90ece2ed43d389b314ea22ac0cb86b9125a288c4698a390aae12d437c8ac1099606144038a1d152907c63d787a3006a1edc3da820903ea0bf41be8a7b01461e5437f87b3082e259c449820103e20a3c1448463134a08d417e867908ca1e9c0a28a5e83eb2a643da893b0b122a645a387a304122ae44cf88fb087e1f444f389ed13f61f5c259878713ca27dc3a687e50fce1ebc01a891b17ae1edc3d48767172e1ed44b98bb50b9e17342f185e703ea25cc42a41f58f662e1c20b86d9159a22ac36480950e3e24b439e865901660e2433488d30d161c1c37787710d722c241008a23147e12f427281f504f6033425a86e50d9e280c0da89030f220c0c421458995321e8c10487af006a1ea42bb89731546105c36480950712183c3b88aa50f521e8c1048095006a0e24307841713ba059c450812303861624238877b10e20f72552c8550cb21e9c44b814503862282551c7b50dfe1eca550c173040929461cc828314a1210e180884284f72e945d3873304f61f0a0fac7a301ee03d43d98209046607d4247865511fa228454fc3e707b91b663d784170f4600d415486d90d912a7608f82a495331ed43858a98953725744ec4a998f6e274c3d14a9795021be24e9c2030f4d1aa63548b130f8e2e945d38b270f0a0fbc39b89250cbe274c47047078f5e00d420b898d070e1c1c4df896700fe04840e182de904706fc0de846312ba2a5a1e9c3d910460f4a3facae115c619b43fa4a9789da0ce2403cab9100e1eba112c12104492a5650f87fb14f92a2e3d389b3032e155a53ac99f0f4e26cc0cb8a8a82cf08240b3466b943e0b7433549cf95aa2a4a4d3c09903ee12b21a9c6d70d910d2e5998b3506960d4c3e04937959a1cb453a4167806a059a44aca3d09790d561aa889491271ebc01a8a3a809f224c0278936856b273c4f242a9856a0aa242ac8550e790bfe17f89a6826713041fc84b1016204ca543c303150d15ee27b857a95272bac50f4a91806a06ba242c22709090ad615a877089e313fc2784a8f91721444435411590f204540ba817301ce23f41f38510951b1b5c49086c8923b28ec48e82a885730ae415f808895171a943104a8980b2021412e4133924a04cc2b748db96262c9a2bdc57b11b506b65998b3514020d4c1a581ac950f01d419849998252189a179ca37174d033656c87ed0be62ae458f8ac105e62b545998b35019a1aec5708ad90fda17cc55c87af163e2b041798ad5117626640664a73963e23c432f8aef0ffa287440a8b1710422cac5394a8584620502541c62113f109ae0ce83310a8209aa540c6210d9d29fe5998b351176225253ecb970f6a1ecc5c2866114e129ee24e870b0f6d29e63ae83f912a5225635d889494ef1b3c4e04a7595aa0332504c9f9141129ce493888c9413280c49a8a0d141129c658f8b1914cd25565cd8b1317162c9c4aa4a6f947212d2536c33b1126231a535c267066129a603c810c94cf2cac40787c7102a1e144108925173a29965d686f711bd298e5958953101e1f1c3c2825f0ec5040608087c0948f01e43ba433984ce0922035c35100d60ce2057c0af0409182e30584ca814f029c03a80e294872cac59f84c50162208449288919122223251bc3ed07de0b7a25cc92109010fe658a8b2711f212e459d41c98f460fcc1f883f707f20fd43da8a37148e1e9c210842503921b5c53187b50f4e072438686d7148e10942108a370f460fcc1f883f707ea158c38586ff12761c3c5268a49074a1bc404b8a43043203d447b80d700f6011443982d5089e1ea2531ca4d14c21bfc38587b305fa21dc1bf83770736025c4ab8223148625bc47e8219041e05b43ec879910ca22e408f80750f260a92530c51d0de229220e4ca47146e1ed43d183f707ea1ebc51981c91499297e230865514bb25bc52dc20f02d129662f185e712161f0c1e5896e90d701bc3ec4291807a024c148458f8a2a0b5427183d08b1b163c2c681fd10d5295e10c80e694ab06e441a44f989f20a92529c07505490036015800c94a30bf41be80a306e90cce03c87ea809b0e9437580e90a2201341994a4f81c6011432485410c2e0cc2199c1510665293649d86c8949717943d44a498dae1b4a3bcc7790eee1f0a283c5070db9291e3d183f50f4e22c2522c6fd0eb9290e17e839b044625c23c7c2fd06fa20b235ac6b50f1d2906331883094771ebc1be82a8946f1ed438587b6817302e405a82a88d9b1ea43bd86cc946b132c37c81e39432078c50d446b972e2e343df8b9b08d528ce17e837d10ed11ae5d7846a912f0f741ec8471112d143617e850c94631eb42b185d8945b23f406b4a2b836e06d42ec497582a225d2514c1fd079d245641089251229288631c88de942f078c16f4a0191760b7c4f4cb33069e2cd24edc6570da524565ce8b8b03472eb45cd81a311bd197e5998b351176)))) (q (q (ReplayFast.packedGroup 6 0x2cac40787c7098a02b451786f909961bf43ae83f9016224945ce8829127613cc44684f102fe2eb43cc89848b9b1b743d985cd015a07fc44b46dd8f5213dc43887ab0aee25cc49d84f3089e13c4022817f02ea01ec3ec85d5046a23f41e081ff112e0f742f185e708e21c8c2c645d5866200942a083ab0a521932056c0970736137417e82090baa088436e85d70e2605d401e807b10f2118c05680c311fa20b411a813b06611d0e04b8429084623f44a5807b089d137620a846509b91b7645185d50fc11416110820489bb0dfc10884a4845f0ee411741018f4e1eac3da87a90e16043409987a304da0bf44b988230e1e15dc37f87b30bea141444088710e1a1894445851508720d8442684ad107a1cf404b86dd083a0d843d582fd073210a421187dd02021e0c1028173042a06bc0b68971006e047c14983d1054a13744668929000a1d0a36ec4e309aa134441889650e4a1fa2117c95d0366219a099c7a304da1ed411988710e161bfc3db87b305fa1234099847b0f4e08bc0868a61104508be1cd809700f2089c3ec8337033a009407a80f7044a0484117456f8aee1f8a259c14310690f2e01a841706fa23b415942258f6603d407b82250a2108be0f988fd0caa08bc1eb4133933e23ec21f87d113ce27b44fd87d704da1ed438587b7093a28bc21d86ff170e2f5c387870d10461e8c0868b970f522c7c4b98bb50f56280c3b385771422289c51e84bd098e1e9c0cb872d0ade1cf43f18747125a246c25988d30d161e1c36789e50df228242658a39096a17ac56187ef030a28743fd813304da1ed438587b7093a1ea43d5810d0f46208c386870f0aee15bc3f189730e7a1cfc3a380970f4e123411984230dae24ec36985d9095a1bbc37385e3045a1f0c1e5860482672b3456a897b143e2c64595880f0f8e131436b893b0da6176437786e70bc609ec4d988210ea61f2c3ae854d02650f2e1e588fc8adf043439687a913da1e8c411826d0f6a1c2c3db849d0f4e065c4cf88fb087e1f444f389fb0fae28bc21d8a0314221eac3b38a27147a12f4263848d0dfe2e1c3d98bd70e1a08cc5cb8b1f176a10e44d984490a0a12cc4f2892d14ea0e6c04b88d30d9e282437c8a39099612d456185eb030a1fbc50e87fb0ade09b43da870b0f6e1ea43d588230e1a10e43d185050f4e1bfc438823308461b722b7cacd15aa25ec50f8b191656203c3e384c5089e01ec3ec80f501ee183441087cb0a9a1304258856f0ed21bdc5d68b9d124a02c41fc875d12361d4a279c7ab0a0a15dc37f87b30dae24ec22786d309e601ec37787eb045a05cc2ee883d10f2178c2f38035006e18d429485430f021fa23f1c5150fc51b7604b836d0732123417e87b306de113c4ab833900f60a943ec811f01ea03dc47e865508e60f5c117825c87d71ea45d28ba707ca1cdc1f583ed07de23f454787d903fa1f540378735106616dc486845a8a0b141436e48238f6a1c2c3d6826d0f6e12743d187a711611ab605886ac820322244338823110903fe4a080ff020125ee3968aea92db150c325492991021fa417147838f161e0c42148a192da1ea2421c7b705fa269236cc77713b51ab6266876284db04343da826d12760d4a2ffc767140910ce54b84ca86cb017c49442bf974a2e9c2ff83ef07da1ab2154c2bf067109b63da870b0f6e1e8c10187a6821b1ed4385810c84d7184452041f19432286c0efc1df142d04360f887ab0f5e25cc3db847b021a0bf43d1803506fa210c20b896711260aa4100828f05121b641198365085a10cc136826b00ee23b44ae88070f4d210e3da86ff0f65201e0a18a548f23089c07146d98f6e0bf44eb80c190c206ec060460f8f6e06d424e89a4821b2ae44cf88fb087e1f444f389ed13f61f5c3da81f10f6e1b640868a2f08761f9c3d787a3168e2f5c5028b97163e2ed43d389b30892065c4f2869f147a12f427288ab123612cc4968a7511a617b42c384cb147212d4560818515b6201c50e87ed143e1fec58c8a7d1656105c40787c705721e14566825f0dfa1bfc307470780f2089c3f5410d8f5e1eac23d87a3006a25cc0da88ab012a25ec03c821d021a1c1c42a87b312761b240598389009a259a383c5d50f4e02cc0be83a511451b663d189d30f6d07d65ce88e110522e2c5c3866114c907c63da870b153207c40fa86d90f221ebc3d18035082e224c3d487b50aee0d9c2e7893b0bb212b411687070f4d1e4636c897310aa1eca395c785124a238238fc5770bb212b411685f50f4e0e6c383c791028605e439546d98f5e07d43d18973153207c436c87a90e0e105c449828f0f4e15ac4ee837d006a1edc2bb87b506e20d9c49d86250e3e13dc3c885dd0f5215dc1b6844f12ba165c1e74791882e07f448589e302e605d4395c0a711d91c7e3d787a3006a27742bb85f50af620f421c88ff0c2a032c41847078f6a1bfc3d946d98f5e1e8c0fa837d006a0aa43da84170dfe1eca0facab9133e23ec21f89e713da27ec259878713ca27dc3a681f1145e28f425e84e50fa21f5c3f287e712361e8c5eb87a915321d9c0fa86d903ea1ebc3d1841705711b6656688ab15b224b43f688d30d161ae4511899d1472287425a87fb158222ac4968b470f521d9c55c87af172e1ed44f68b1f133e2ed43d389b3032e155c37c84cb100e1bf450f8b191656203c3e3878504be) (q (ReplayFast.packedGroup 6 0x1faa0b5c7b302420f6408c816a942b06dc2c2845292ab25545d444c9940206b426449e785fa279a07fc0ff1285283e25e84c6856700d41594a0b8a82185c4bb4a098a5225924f3c39b1231279637885f5110221ba30ec51d0c3921be294886f09c214b24edcb3b0161104e04a841292b3025c4ac49d38bd62b6202dc1bb00b5274610884668de71bcc004491988f624624d4c1c900b92666411814f14c506e63d5847b037226624cec5770b6a116a4cbc6b90581225e04888968b831ebc1468a0a819b2b643f687af0be6033453985c113e1141649a8a6e882708240a2850482f31ebc209817892f710d4352471395de207a37ec4630e2519b654984f10cda1bf449589c092d71ea44f6876714ed258e1fa805c91cb2adc41a48b185de035419b48a98dd6261a44bc07501d5089611287b29123208c53348878e062482442cb2d167d12d626680b10969218e4ab8962909701e43ec48358df61cb454947e5802e004c4b544c78fca131a21dc43b098d1f9e3f287e68a9b10ec3f344c18a9a13023fdca1d0ff5208e50e8b18903f287458b44918922279a21fc43f13cd12f651f84bc8f1727444f2447f8f6a1e2c23f87aa809b1bc4026480795361eda36ec6dd0f6d1f8e3f187ac8adf15bc3d6478f893a1e3a3f9c81f0f6d1f860db88628b9f173c3d6463593521eda2bdc6810af513761dc880687f3123426e400d81260032176c24b05d9053e1fc883a805b053c016405d8f6a18d449d805c8fa300bc2e5c0f3032600e402a44cb8b96132a1f3c3e707d2144202ec05d0f9202b21e9c3d30f651f2636b88e48ed323f452b87c08e8710e439e422581ea03dc47e82250caa0f9c054471f91fa23da2d3c8a9174d142e3d5850b0b4d0986130824880bb18d43da893b00b914f628880e680bb02b431a87a70f4612043d787b50dfe1ecc20b803514760a24147837d12ce0ae438587b70f521c3443889730e86201c13e8769061223b4050836d0c4a10e4369822700b601cc02e871f0f921a34090853d025a0f623a1c7b30f5e00d4240837d0f6a1eac2bb87430ad6025c3c380cb0dd6223a3e4c84b111e01141d280e28f0f07f410485d88197259c3d782e1082e01fc065883302420592398c28f0e611da60dc81bb11d91d0e44e8509110d1ce60a38143054917b62f684ca8e63051c507472387d20f9c16f42f385e62e92293c731174d0c2618485268df315dc2f045278a4e257440346e5944627c2160c2c10b0d1b7623482f710051b66375888e8da7185c50a46358f6a18d43d187a7040518d638587b68c5b11a43d046198dda29222ffc8211121173631086b88b9727b42f645c98b6a16aa2cbc6ff0f6516360b687d502d5112622489e48acf00dc31a44f38f0e2792278caed143d12d65c5885d11c112a611685de890b14443ec4445932e1f221a7c49d14a10536104814d13d50b062ff8a2285670df4159426d8f4e26cc0cb84be809f013c19d42018f5e105c104889313d623b20bcc2010ee104ce4a180fd128104365eb845d16120332054c7b307ba1fcc1eb402d815200b2056c7b5069e09b417e80ad08f605e43d18097073604cc4b987b5021a1ea422282fd08f625dc04b82c1090a1e9a222c8710e16157c4018471088a01e419b89730d7607cc11387a6888b1a7427d81f3044e1e9a1a7c70b0f6d07ce03c8333008a17520bcc10d14c2208a080c4e30a0102b64cf88fb087e1f444f389ed13f61f5c5018a110f521eac3b38a270fca208c2bb826d0f4604cc4b987b5021a0bf437f87b309ba2e1c5cb8b1f0e1e1c2c3d38101032e24b4438870d0736234c21a888b0f0e27944fb8935147e12f426380ad0e7a05fc566872d0fe212a4086826d0f46208c09982fd12e61ed437f87b309ba1c3c3d381010e1a0e6c056817905aa1cf404b8209028a088438987b3028a082420e8865151e1cfc3a387ab0f521c2c36b893b0da61b9c37785b303e601140ba84f107a107ce1b0846304c6088420e87b310e2222c07388a301f201ec0f98235088a23f40ff83dc83e724ec002801d083a21c43d487ab0aee157c3cf833b14da11c41a7851307b21864091862d08b60f442e584df03e512a65178a39096a17ac56c8aef143a1fec517872d0e7e1d1c3d5870b17ae15dc3b38a03176a1b5c49d86d30dce1bbc25689b30bde13d413d891b0ffa12a43a98ac30eba2b545758a1f16320fe452144f1806e06ba0f9c56705c505fe04b842908461f7447e80e70b9208b449084ac82f304344b987a304da02b439e873f0e8e10743d581010f6a208c04b839b0f4e05e4086826d0f46208c3da8097073605143d484f710e215dc36b893b089e1b4c37386ef00f616cc45183cf02ea178c36c858c82f31ea427b870d0e1e15dc3f186d71276113c36985d9095a01ec2cb86ef0dce178c11687c301c61ddc0ba81790b1902b64cf88fb087e1f444f389ed13f61f5c5018a110f521eac3b38a270fca040449684350f0e27944fb8935147e12f4263813304da0bf43da810d10461e8c37f87b30e1621c4445809707361c343d3857709ba277439c843914ea13dc36786e5096a17ac3a18acd0e5a2b643f78aef143a1fec2e682fd0f6a1bfc3d984dd0f561c2c438888b0e1a10e43a1872d159a13dc39c89dd012e0e6c5eb85770ece2e1c5cb8b1f176a105c0f98ab715822b545758a1f1632) (ReplayFast.packedGroup 6 0x10d456686b30e5a0ad44fb8935097a131c3f881c906c20e6c36087ab146618a414486510c96285c30887250e4e011426f8a510b6a08b41ec85aa83932adc2728ad915de1fec0e4872d159a1eac3b38a03133e23ec21f89ed13f62844513800b0fbe065c49684350d660ad44fb8935097a131c3f884e515b22bbc3fd8b970aee1e1c11685ef0bee1e644d98a7509ea1b3c3fe89f115822b54549882316562cfc2628215136627b40cb899f028a29941798821111a2eb45ce89250162053c51f891b0c15085651784c1147e246c0a786710d590726256884d0442246c53288650f321a2c50082f30d9e1ff44f88ac115aa2a4c4118b2b167e1314410888d175a2e7449280b1029e28fc4d9860a82eb2d1c3d587a714ce1ea4501899f02d625cc448805d0d0219f421c865913da1cf439f87470cee2c7c3b78bd711a62e1c3418bb5032e1ed45cb81c90c4a24ec49680b3086a1acc15a89f7126a05d44b9889100ba1a040b5867d08721e9c53387a90f6a24ec312892d172e1dbc39e873f0e8e19dc58f8bd711a62e1c5da81970c620f44323820082eb2adc0ba8767133e23ec21f89fb1422289c25e84e500161f7c263836111a6065c15482dd142e1fbc517891b14de26cc10a41758f561d9c501899f11f610fc4f689fb1422289c25e8ab709ca002c3ef84c70aee2b3439686e70dde1fc456c85b312361a2c36789f102ea24da10acac1030a001c3fd843c840318a457187ab0ece280c4cf88fb087e27b44fd8a11144e002c3ef84350d660ad44fb8935097a131c2bb8acd0dce1bbc3f885b3136629d4367891b13e2182c2f5857f02eb2e9c13d87210e3a17bc2d741018f5e224c144803511221eac2fa87a714ce1ea42bb87b300ba19f4340851d087220f442684ad13c605d4100406b94ce0174341816b12e622443d585770ede1ecc0e483f90bea1e9c33e86810a3a1bcc3608439012e20f442686590e7a2944312886504461d1c1b089f50202108c21483991486118c3c18205125205ec10a8005075e25c445f82a5057a01aa0e4c7ab0bea19f4340884f0a3a1bcc21c86cb0e7a189437487470e7e27d43d485b30aee17842f187c30eee1e042d789290e421ad20b5c3f102d61ecc37f87b482d705ac53383b10f4e29c40e4868311161ebc21284210ffe0fdc3d187f7006a0e0c1c78a5d0f8105d61048a91037e0ef4550416b94ee1ecc1f98a710f520724341822302d61e8c3d3842707ee0fcc4b988910f5615dc53381c90d061ed433e86810d821b1421c8787012e05d42fa86f313ca178438787e90bc6179c06e878109c625b20bac3f9084a10843ff839b10ee08943ec897106ee01d40c8876902da011408f82b10a82218a0b5cb870f4e109c3968acd0f561ea43b38a03133e23ec21f89ed13f62844513800b0fbe065c48d89070d660ad44fb8935097a131c3f887a307ee0fcc5388bd714ce07243418b970ffe22445a3867711ba2c7c49688d312ae1a2c36789f10bd62b6457787fb143a1e9c213872d159a1eac3d487671406267c47d843f13da27ec5088a2700161f7c0cb891b120e1acc15a89f7126a12f426387f10f46224446e88d3125a1a2c36789f10bd62b6457787fb039219dc58f8b47170e0fdc1f98a7117ae15dc3418b970f6a1ffc01a816b072a0924131851114e628bc26089b315861d4c56a875d15262c540a78823165a254c40787c7171620543c28b9b124a2e74414875908d6237c31c8ba9174a2e9c39b865f0f7a1e5c58486950d2e156c4be8329065a05cc0ba87ea872b1e9c3ff83f30f4600d40b584270e5a2b343d587a90ece280c4cf88fb087e27b44fd8a11144e002c3ef81971236241c35982b513ee24d425e84c70fe2224446e88d3125a1a2c36789f10bd62b6457787fb07ee255c53381c90cfa1a0421c8677163e2d1c5c38a7117ae15dc5cb87b5084a108450b8a2f09822b0c56a8a9310462cac40787c7102a1e144928b9d10520e5404c890f0f0e27aa1cac9b30ea61d740a7895317162e6c3ac88df0c722ea45d28ba70e6e0fb432f8735072a16dc27d8a2911711cd65c387a3172e053c4a98b8b08d62e6c3ac87bd11be1e5c31c8b0917520e1c4e88735044a26c250ecab715822b5454988231656203c3e388150f0a24945ce882914f2082450b8221012a2194124854104c614445478a1d01ad29e63968acd0f5227b40cb899f120e1acc15a89f7126a1eac3b38a030d161b3c4f88ac115aa2a4c33b8b1f145e130451f814f12a611ac4d9846c94ef1bfc3da4a739522088404a817501ad27963d5857713c929c633f81c894cf067c3da4a638f46246c24348918f4e22445314a658036006400e88b893332bbc3fd48918f6e19fc02e44f193821d9c3d4446d8ce211b221ec4bf087a13c44cc457f9586061456a87fb0afe224202ec1c900b9296e3d486df14b5298e3d182028aff2a4c2bf84f094bf1cb455c4a5b8ece270252bca75098124de3d78ab70e5a2b0457787fb126d25f643c890d12f9295624d867f0f6d294636284ac94870a4c19c4a4189a214b251fcacd0e5a291238bc08b0e2d28f641a8890918322443678a9313e2230251cc28d146526560a78994943f27dc49a496b814e0a92260ca0312d61eaa258c4c10961186628e861881d701bc0754a1d874a01141584a1788c6104a24fc29d06e2118c24f43d980f6))) (q (ReplayFast.packedGroup 6 0x1ed41ca83ff0f4604043f085bd029207ec10381e7119605bc4b8417380860ebc3da83bd05fa1b842f2815b1462055c0ad80430ac60e6435e85df0f4608b451980a702e50ef620f83fd08060f243d18959012e0ddc385888b0f3e11dc3b443af8f520e543da437581420df41ba43ad87fa056c51843958f661d143bd854f0e350e3e290895a87071bb428e86c686671bb428e80b286530804526417782be05da15ec7af058e197415cc8a70f5d0ac647e87c1043203b20b9c7af0086096c213839d056204d4112882f02e50ac63d782a50e96057c31980aa82e71ebc21381730f390aa60cb82b48393010c11381c8844b08943d7427b8bde177a11ac0f7075908ce2d485ab108e1eaa112c2c70cba18ea111c4770f810856084805484031ebc42784a701b905be23b816e83ff17944d185d883ef040c29e41a5827e069416341c987420cca0c2c527174905e6128876d02ef055c152417380860e7432e82c682d727b44fb89970f51045642c85da821b025c113807907360092080c5d9106e177a07fc1f70aa503f651184bc80bb01743d440cd9286250407e80fe8197105c2cb405d92e622443d380cb0f6a109c3d5810100ba043424e85770e1e0334341811507321f740bb81470296050c438827514861f8c4b54115822a107413a806a822b1e8c08680cb073222443d387b50dfe1ecc3d5805d0202127424685770e1e033421187dd0d0608cc08a809710e209d452187e3044a225c302822d02e6177c48581fd00522a740b641158ad60372086c9ed112204043d380cb0f6a1c3c066876f17ae1a0c33b867d0d02213c32c893b01ba2c7c37f87b3170e109c4b984390e7a107436583a506c22d1c3d587671406267c47d843f13f62844513800b0fbe15dc5cb87b5176a1f740cb82dd120e0aa450386470d6624b41e882b513ee1e8c48d893505721e1c24388d3097a18c426a8621098e2adc36784e513e21fbc56081850ff604340bb814314a61faa086c767032e267c53289b3057e182c51e40cb819a01744b9889107ea032c3d1810d0f5e1ecc20b805d022a0dbc4494115821a2ae43d587a702021ebc3d984170f521d9c501899f11f610fc4f689fb1422289c0cb805d019a213c48386b3056a27dc49a84bd09ca002c3ef87e7159a2b643f683f512e6224433e868108721cf433b8b1f0cb22e1c3b78bd704661ed408a893b028a123c5488a07032a0894539410d8f4625cc44880cd00ba0fd4086841d04ea01aa086c9731122033402e83f5021a032c3d9410d8f561ea43b38a03133e23ec21f89ed13f62844513800b0fbe25cc44885770e5a0404066805d07ea1dbc5eb8bb5159a08cc3d381970cee19f4340865901962c7c0358439170e1d1c39f810d093a12341b183730d8a294451785cf13be17bc2fb8895125a26cc27a84c711a6246c4dd89ff0ea61fc436f85ed056a161c3ae89f1158617ac0c28ad50ff62a4c3fe8823029e2cac3e380b1098a24944708b8b099a1e5c3388b09156e26fc33481ff044904364b9889100ba0fd406680cb170e1a0433e843900d619dc58f884f0f561ea43b38a03133e23ec21f89ed13f62844513800b0fbe1cb4080876f17ae2b343d38197120e1acc15a89f7126a12f426387f1021a123c08a410d959a1cb43d587a90ece280c4cf88fb087e27b44fd8a11144e002c3ef87a7032e017408080cd120e1acc15a89f7126a12f426387f112e622445a383f501962e1c33b8b1f0ede2f5c119810d0f4e017408080cd109e25cc44883f50cfa01ac0658b870cee2c7c3b78bd7176a08cc0a281f7159a1cb43d587a90ece280c4cf88fb087e27b44fd8a11144e002c3ef8197120e1acc15a89f7126a12f426387f111ba234c4968b470e7e1d1c2bb87b5172e24ec3658201074a2adc1f584e515b2246c577868b0ff62302086ca2f094229bc25185eb085e28bc5da8acd12e62e5c21683e5021904563d587a90ece280c4cf88fb087e27b44fd8a11144e12f45178a6f0bd6241c5a387b512761b2c37386ef0391043652b857e81ff041439180fe8203033433f87b6819b258c02ec05d0cee26a2056c5bb02e9017602e8973112205ac056841d04ea01ae34084390e7901763d18973112205ac02e806b019719f4340843910a901ae03582b90f6a25cc4488a6702d6017403587af006a1dbc56687ab0f4e1ea42bb87b30d0603341fc8893012e1cc41be839b051205e450b867d0d02040436086c508721c3c3c3865914a2176406e8223045a19a447e80cb08ee19443258a4f0c221c9439384df042903365cb87b512e61dbc5eb8ab91406267c47d843f00161eac3b387df0f661ebc4f689fb1422289c3f380350aee2e1c5da8197168e19dc33e8681109e2c7c21c89070e1e1cf432c86b312420ad450380b30f0e27dc1d286e70dde24d425e84e515b21fb40e48145012a08845328865035e1e640ca8a7505e61b3c06689f1161204341c389d1137e08d408a421580f617220e4cb970f6a1eac2bb8bb5145e17645378a750bc6179c260827b0afd05fe47e87c1043203ba0bac5790f5501ae4b9889100ba1a040b5867d08721eac3d38a670f5215dc0ba86c50f0e19dc1cd80970f660fe43b38a03133e23ec21f865913da27ec5088a270d061dbc111873d0e7e1d1c58f8bd711a6002c3ef8b87176a065c3da8b9700d61c3c312892d02fe) (q (ReplayFast.packedGroup 6 0x1e40ce404b90f223fc025412f8a760c42088c337074a1922076c193007618aa06cc53b10b62622063c41508dd014e43887a90f6a03b402982850f520a5c3d787a30dae03642c881c90f561b242f283950aee031c3018641057103b63db867f022903660298297050a1ebc3d487a30bca0a5414d86830cfe19f4340887501b2014c340867d10ea1ea43d185e5052a0a6c2bb80c70292253c2f0849b08c608b404a8209040903663d581c910c2147424d84b703fe08ec0bc40c7874214740218521013221d44908139072601d43c6405380a61edc3d487b50cfe0452029c7a300a6031c3d4857703921eaa063c0c700a606dc21783b1026e109c06c86830a3a0bf43d485e50aee1eac07687af07e610142b1808907fa0b2c16782c90926126c245844b123a12dc015822d09da04a40eb40ed8dae164206cc053036e10bc1d881370f5217942bb858101da1eac28e86e10932126c2458111135e158406c41118f5e0fcc202856301120ccc25b82cb059e0b24116847b03ae049c27480711512073a063c15702be13b40298111018e1ebc09b842f080a022416482cf02ba055c0ad815f00a606dc1d8851d0f5217942bb84b7045a04bc199842f00a61ea41d884990dc104be0f384f882231ea42bb81c90f5503b62bb87ab092611e450a40c782ae057c276815d02b6014c21780c701b21ea42bb81c90f5503661d8851d096e1ea42c0817909321b82063c5e50f51014e3d187a90bca014c04c80951461014e2b180c70f52179421783b1084e044406380530f52179410381fb00861d2c1d081390946036407681f682231ebc20283fd093608e42ec85210c4a1ed2076c6d70086109c49e8327058e0b2411286031242233c1c984ec818f014c0af815709d9014e3d485e5085e0ec421381c10f5e10142b18053013203fc1d6405383821ebc09b842f080a022416782c9084e0ec42b183f30f5217940fd8043090e014c0e087af026e10bc20280890762158c1f987a90bca07ec24383af045a0ca416582cf0592101402183b1084e0e9c15b824902ee03b44c086550332031c0c1405387fa124c24d848b0bbe08b4029811105a6144412482b70945014e165804308c2195415888fd00a613a41fb8199031a0f4a029c053025e1c22169c2910086109c088840f01da021c15240c7821e031c1e940ed8a220b7c03380ec83831ea42f282070382026404a8239085907063d485e5040e07ec0218487085e04dc21383a103820e843d485e503f610bc1d8813702ba0ca20e0c5630272128c20f80f501ee036425081f704ca0b1c0e082d3067611dc32a441f80860ec42138139094603d407b80d90222144420f8265058e07040e1833b07ba11cc23b88c883ef010c21381f6894319dc454411187ee0f5c088818d818e0632194c04306720ca222fc97f07a910b62ec855d01ba128220fc67711510fde08c810f0319081e0fd80430ac60e7404b87a90bca128c10381fb085e158c1ce87a90bca0ec4021813705f60ca2103c13901b20bf421783b10932109c20f80f5012e0e740b789710f6a1c2c4454139914604e20fdc51d03f6126c3d485e5146107ee0fd851d085e0ec421385630f52179421683ad0fc21eac20287af07ee0d4a0fdc51d085e0ec421384990ac60bf43d485e5029210b42de81010fc2178420f87ab03f608b422f820702de0e644b844a784421bf2251c04312a212a407344878ac6121a250c6d70d91121e3d485e5090e126c2ec852104721592243c42f07621dfa21ec9b708d510be3da86ff0f6510b62fa86f88803147441f42fb85f6290a1fbc67f06090fce20082cd01110fc609382de844b010c1d0822487d700fc15243d989ee1b321e4c22902dd0ef62d988c4872b0a1449986d0857b190c1e841738a96267209bc1370f6e1ed433f87a9022b1edc2c28773022904e625480e2826f158c09c8285052e05cc1d887a90f5e1e8c36b85e5026e072428e82bd036e16142c0859102f20c1424d84b6857b0a5c28e83b1050a1ebc36b85910202238c3418a55120504de3d485e5027204dc14b82850f5e1e8c3d58577084e0af402183a10652096c36b82b9079a0e5404a898b00f61ed4350864102ea174c059439587421eac2bb85e50bbe08b42f785f70fd610dc03d812b0f6a16e42a1411d823a04943f24329875e05dc11680750fd50af62bb851d0bea17820b9c7af0f521ecc3bd874f0c0e1ed209cc563084e05cc02183a106520af40d2813909361ea41ca85770f5607243d143958742010c2f284270bbe03fc3d1822d0fd601d40bb81f6857b096c09a825105790ca63d9856302e61ea419485770f5607243d143298272126c3d485e50bb21ed4382888682e7147409c849902e5079e3d5847b00ee143c49f812715120b7a0bcc0b3135e14d443941738de202ca09cc87102e61ea412d8179084e05cc3d4825b0f6a0e540f381b70b0a1b843d0813906060f240bb83fc83cf14742b185e5075a20341e487af06a6238c51887e10d0625820bcc1e70f6a0ca40af815702f213b437041798742010c2b185e5075e08b40bc80750fd61e8a0bcc15f04b6109c0bb8179026a0af2194c25b084e0ff4206880d0f5e1b5c11f8328857b1ebc36b82bc875f056c2ef41e78f520e543da417390e20e6417e87a904b6109c2b18173084e1ea42f282fd0dc214741d6839904b6) (ReplayFast.packedGroup 6 0x89c03c810a827f04fc0d3833a8cf703744c345af912a12f42d78a2e8b4f1ea44f6816b14de169c0da8a2e8cdb1ec406a83108cd329a43d5424985160922286c4990a19199600b88768b6317dc2d943c98f2a1d7c2d84153892a0f2203fc7af06fa054a025c79500fe012a331c34b041e132232fc4690e161eda327c7b510ae1ca2325c7ad0bea177219bca11144d0216566872d139d016602c8085066d14ae2f785e089c304940c54453824e063c0c442938526114c3d88683130d09ce270852a84c309cc328424b84960982321c6cb10a21b22220c4411669011e3d3853b008e00e4212819b11e518b631687b68c831d2c2de4113824e044a31dc7af070e00d44154119880a109c1fe410f8232043c0c4463384a60bea314c24d0f25189e3d180948c431ec430cc46911a912a63d880630951083616f8833005e06ba102c20d0409124656a8a9309222b8a307c9ed0d7217564838a7483c7078c2ea4609973a081e413820683472e740d1460789361eb428e88408c0700841f945ed812e0264363433992ba0a9427682510671176e06e8a8c8bab1d9c49587ab000626d416f45038a061a9c35144e791021fa42738964813f1eac4f285f50fd1004604f802b002106263d381890fba062a2e4c7ad0b7b158c26045b98f5a06dc52581008b6301fc3b582ae87cf0f9c47e45af836a1ea44f68a1e8b5b1e8c07889b08b57051454845298b5a14a22d3c7ab14061d9c4f945978f6e118c2b8458f86f60fca2b0c03901ad0a7e14f89568a4f149c3da4547884210943e044af8f1a12ba295c65b0a59149e29085230c49141e11082ef09360e6c13a88d082e3063c090817089bf103c15284b30a21134e3d982530cc9130e17882a48977196c45944b38f4e051c113803d0ef9128e20e84c1080a165a24fc4d309be0f42248ca930cda198c570442b868a2cea192c22d044207da072c3250fd502ee2b08872816b02d405d830e80af11ec03c8227033a039402b82de87e71e8c28883f305bd088e2398222883304840c7858c876b12444e2843f11f6267c40089c687171ec43d187af070e1b8a1b8c7b308321d5a189c3130f450dae29387a682ef17d40bb4275853e127a020c4390b1d00460088040844b12ec112406b84ea01aa1aec99d0f5103b607687a685f319dc3e4411d801e047214dc38b13a10a662fc86f285271edc2d8845283ef130c3d641b185f2128a033c09100cd023e031808e81370c0c0df809b1199031e10880c682bb08b40ae419f929e1eb209ec2991131040608087ac807f0a6c01f40e38cf6141a060c35d1665005e00b870b0f69005e00b836f13ae1ecc37f87b48047084448840178f4e0d9c1b7836b06e2005c1b08023051e1ebc52387b50f4e03041da870b0f6d03062a3870b0f6d005e0cf87a706ce0dbc1b583710182000400b829302760a2409e87af0362038c38587b481c71edc481847b0f5a038c378851d0f6a1bfc38787b30dba1ec4530868101ba10e427181f6876b1c3c0fc87b108f6157a0fcc0dd14c107de268888281c706c403c822712ee038c02282b10f6906c63b087b481830dbc1b580c10e161ed2060c0c10f6d067e3d3836f06e20a7414f81b1053e0a741b7836b033e21c443041b18f5a06c40fc419f83ee21ec0cf87b483ef1e9c0fb842b0f660ed4259442b8e021ed20fbc28d0f5e0a5c3d3836706d60dc4304836d00ee1e6c2d38073008a1e8c178842b0f621ea42c2877303ee16ac2d785230a561ed22d7c7a7044e206c3e4842f0d7625cc2ea45ab88fe11ec3a845a78de2147440d87b105e21e8a019c7af0066169a2d4c8e50f5d07fe3d6856303fd169e16782ae8b230eac327458b90ea07fa2c3c953087915fe1d8877e83471ecc5c281a28af32e5c5c687bf17362ebc510456d810a01f40e5435d966a22ec1ae41a397161ed45cb8661034515961e38121078a0c4404088c686271ec41bd805f0a7a0344189808311e9154e07887c48a7b1ec41bd805f061d14d63b086d287af094c1eb45318cee1862293c62b031200ec1f844f980621dc2023c189008e10da26ac51d0de202ca261c4b7108a12b2260c8570e7912a61a1831287770eec15244a380be016a250c5f50eca1bca243c7b705fa183a1ecc3d90f5111be00b801109da11ec198444b874a0e6c36544418d561abc3e143358a82185c19a40e981ee0e5c0744225844a29ba217c3a50dd60cda216c0650f9e162a20fc2a504a60f52207c90f054a00f406b43f7808a19221f9c06301a10fae3c683ea86531e9c194853a80cf019c44f43af8f66101c1d6c9930f6503ae07880ea872b017c06841d7824e075a1b2c90f12ae0d941524333845a20f2194c1270ad90c9e3d685e30bde177216dc7a70292109c07642d38f5601e411381390049031e1c580c6858f215c39e40578106015c19b404190920102160c6cb0f46018c48b42a98f9a1e9c4d989bb05510ae64fb869f142622da15bc01f003201bc29d833685631bac30b8648852b07f40db81e90bb1023e1a1806f01e2023a0b6c4190e9605b2112c9070f9a26ec15a89f909860b043d44207975a07ee37b88de83ef019402f869c83cf03c443541c1940a17b20ccc5a7174901ce0398790831b095c4194183956e28fa0bcc2db088105de2bb884c82bb01ec29880e2825b04b408781ca82731eac0938626826f))))) (q (q (q (ReplayFast.packedGroup 6 0x2041ab472f95061dda080c14b028a0402390c001087118ce1db86328ccb1e144a98925034516662a9866489c3063c27043e190421dea0cdc9ed1501062e3ad87410e7903ee1f087c080af1c84249848b05de24641a0833d033614e40c58547024e03ec02b45958f6a16d42cc85950b621cbc32747998c7e1b2a1dcc3b907590c5e3d8825908d20c5a3c9c7870ff11de63d8825908d20c3a2f7c5f70bde1de23c8c627013228c23c6c7a90aee16ec22d43dd8f6625741ee46d187120dec368478b8dfe1ed23bfc41d0e791df6589872a8ef7249c0fd4777941a14323b9cb1308571eec2158b410162131434e472b970e10ac3dd895316822e2c395476f945e1e9c0cb84491506183c286476b880e1062077c53b0a2203ba158c76105611d961d286eb00f2067209bc4b901660e9409b42e3893e0b8a3aec51d06f60e245034055832600ec02a47578c4e25423a9c469100504661d881188cd308843024205891e081230cc7b1080e106430c44858736121208dc6a5097d003e007885f023510ae334842a856b2c4c58a8a4516161b5c55c416182c21e9a137c8d304de0ad444a85af082628ba3a8c9a1102d1d3e3d7828d0c75170e4cc85570b851cd63d782df09d200c61be803088671a5421946658e2619942abc9e115a90b263d782c90aad0ab63d782c904aa0ab2394c49b07620ff22a7c1230a9e1ecc23489c28ac303cc2b04385870a1e2c4d98694842b20cc10a82de8a1b27b43d4899b0a1a1d9c5028a8086af0d5c41947278f620964234853c8e4711d423c88e6806300c415742b5832e0ad20fac85d03e91c861138908869b1ec417588d4868f20cc1a3834d12dd1a8e4f681c08aab1e9c11086a28547096c15187af09ae155234fc4f30d3d1c2624c80b28907010c24146f98dd61a2436346f386ee1da2367c9bf08be231a35cc2f3104e1f2c25887db0dee2eb45cb8b9c8d67283407e433986721e2c4d9897a851f002c27987d70dc60a3a34bc00b09e61f5c34f828e89bf137c3d3426f8df209ba332caf1103d17ae57888228b872bc43fd45b995de208a2acc5eb0d2d154e2f58ada89cb139434b44bd944a12f2286ca2514dd10fe21f89fa89e710fc4fe400b887e002a22cc8e90d7110d647486ce872b23a44fc4385920e1aca19cc4350d65042e049810a841b05141064285802a0e5208cc28502310a061408338815f06fc057434b8ab21e9a14ec811139501fe14e807e858f14343db41538852054a162c2eb0cc90aa62a987a2850f06d42dc4011850e0042105c7b708f606ec1818458835b25cc162416b88b21eda0aac385041504760aa811c82b3090c2e140ab8156241c3e6843f09e60d2c53a86f302d6283a055c7a702b21c243db80ab157206b42b1874b036a189c339849b058e1ed20d6c1ad08021eaa0d6c91b120e1f3421f82a90e4206b437947219236241c3e6843f05520d2c50781ad02d51c7636b80dd0c39056648d843b120e0aa451789070f9a10fc0ac85770baa17942b18100887728bc48387cd087e0aa41a5843b112a06b4379471b81aa09720acc34b02b10ed624c8a38835b26cc3d3892d11a627fa0d5ca2f13660ed43d58a030356241c21d82a903591c2638587b48e0311244d983b50de6241c53a45d593660ed4224834b145e10ec44a85d50de51bf61cd870682b310ec0ac8894851f225421d41ad835a22520acc9fd0d3d02ae05589b3076902ae00589ed13f61f5c3f386fd057100ae0158159051e02aa37ec90705511be621a87cc8de727f44fc874c8dc71eac5018767066d155e12a80888697002c4fe87d682e3105c0b841ad93fa284445b41ab94061eac00587df0fae1d9c4f789fa835306b40d481ab06950fde14783f68383155c0e0418383061eba275cacd15aa19aa1fbc37b051200d4275438d844e0fda067c7a30e120e3406744f18f5e09544ba82ac875f0ebc1f541c189e207020bcc42302f106363d9811f02860eb40c6858c883f1ecc2348419028e257420f46df823e1632366c6cd0f611b7620c85108da70b9436246cd867e247a362c219045619b2255c425095519a63dd88f88ccb0dec33243d787ae1eca10ec7ab00f208743348024821b0bf408646c187c60f9a35ec3c902421fe235ac7ab00f2089c09c84670a2203bc16f46af87360b4a324c9b3076a002c22489fd0fae241c53a89f90e9a225426387f10ff62bbc56c85eb02d629ba097c7b105de04ba215cb0b0f621eec21543958f4602841ca452b8aee178c295426184c21922356c7ab0aee17d4440466b8cd62a4a355c7b705fa12643cf435b928e21fc3db40af802a004c24e80ae86af0d6c1ab896e8d4f0a3424c83fc8ab3010c2ac46a5928624e44a045c3848e170a351c7a70086248a350c25505bd1a76492860883472e5c41081a281df00e407744538f4e0514229445988b2209427e42c5808a0b1432443f78cfe0fdc3f54591874a1bc43f5411382261eaa0b7c42902dd119e3d5807100b2073a220c4530f4d098e131885e81831644060441b88822cca105c20b091e106c23346978fda1fbc4f08ad88b4f27b415c446f920e13cc53a85a684cf0a942768a6a84c70e8403c826708dd069e1318793034e164a34ac9070d491a2e0db88050bb91a0e24684950f8119fe021839d0fd50f1e1e183c70b1912ce078806f01dd042e3d3803d0966) (q (ReplayFast.packedGroup 6 0x6ac2fa82990de2298438e806b09c61d1c28041ab96122b3450187ab0ece267c47d800b0fbe246c1c284f30dc60eac55b87e70f5e1cb43f885f3035605143d182090f6a1bfc3d98a6502aa20343db8b87093a028c0cb8bd7176a2c7c496839b11a609bc20981e7135611bc179871315822cac56a880b15262c4c4d987ef03062e5c21543ab82aa20343db81ab0f4600aa1aac71d0ad6173a121c1fd04850c6638687e284871e8c01a837d082e0cd43af87390ff5084e1448334835306a410941ab945e1ec43da87ab0aee26cc0d585cf0af615ac31241ab963e2c244cf88fb12360e1427986e3112a0a3c0cb8695150614142ac85f3103e2cac40587ab0f6a05543d186ff170e2b343b38a030f6627b454089c1094e1f1c2628b130f6220345eb8bb5125a0e6c04b88d303ce06ac55c872d120a053c3cb80b1124a23845c584cd16662cd435d8985172e10aa109cb33166a1adc20c890d12162804001835c83572c243d88acd163e046c0a78797016224944708b8b099a084c5998b350fee1fd41aa41558f6a1eac2bb880d0f6e05542f285630dfe190420085bd127619640c5852b0bc21ecc3d7841d0e9228c411685f70c4e06ac234825908be1e8c1c38561025e0c6405980650dce22820d5c7b502aa158c49d87ab031616f43a487b1016617942bb85e10dce16c42f785750d31055640687b704861ed40aa87af0dfe1ecc23482ef035605143b087a30412299427586ad09aa1bc43ae83ab10dd13ae56681550f5e1cb450187ab0ece267c47d800b0fbe2adc48d838509e61b8c3f387f10f6a1bfc3d18243101a2e5c5c38345032e2d1c5eb8bb5163e24b453188d3072a283407e89ab13321ff440a89ed11a60e144968395141a1ebc3968ab7168e2b3458f8a810dca2b0456a8a930b722cac59f878503ea254c0a781831366182a1d5c3ab11a9055612181ab02aa1ed2123c145041216ba0aac0cb101a1edc0aa82ef0f460e1c10485ab006a06540c886ff0f66189c234879501ee088c43887a484872c245668a030f561d9c4cf88fb00161f7c3d884d5125a0ce427986e304862adc3f387af0e5a1fc42f987b50dfe2e1c0cb8b47101a2f5c58f87a31236298c4698395141a03f44d587131656202c40a89ed09aa24b419c8395141a1ebc37f872d156e2d1c3b38acd176a2a043728ac115aa2a4c589872b030626cc305424383561eac3da87b10dfe1ecc3138b87133e23ec26a892d067213cc3718221161205140cb8b470ece280c566880d17ae2ed458f87a31236298c05588d30ac205c41ca8a0113da283454080fd0dca156440f85f316561ff459f88150f0a24944708b8b12a62cec5938b13094e26cc30541ab945e267c47d87ab089213cc371889504860d140d58767140620345eb8bb5048e1bfc3da4247970e26cc5178197133e2d1c5668b1f0f46246c34a89ed0ede2a042ac89d313822b0c2538ad50b8617ac3fe8b2b102a2cfc3c2892511c22e2c4a9883b029e135449688d3100a046a121c7ab0f6a26cc517899f11f6065c5a38a03101a2f5c58f87b116121354496833909e60a3c371889512f62a0c2828559103e17cc595880b0f46246c4698a5b158613ac3e3878504be13544968a2f168e1d9c5da86ff1366065c4cf8acd0f46246c4698a5b13da129c589881b0e5505ce2f28243048e05ca219c9b30865207e56689d30fd9206e40287c8902f01c41a1825c898700443d8838705de0a0408e8620874704f431984dd10be130a02ac4e900aa0b7a19ac035082e094451d41e18732099431482fe82230cd408841d9844e1e8c2b0807905be0094409808f03b207841d188d890271e8c2b083f2902313742764207973a2614103469d972e1a72407c00d0501203638587b48f1f246c1c28695150614143d187ab0ece280c49688d30336296c27544a795862b54335402b84120514015878f0512129a0b8c209006a05c2402ca5f120909ee2f1827a900301ec13347ff8f5601c4544826703760732222c7a3006a0df4128812101420f22175c7af082e10643d882590c760dec17588d50a7a111235ec7a30f5e0df401a80170d791fee3d1837d006a105c4f580a10095056650d815914311fd612082430fe91fde00c801b0ea11a8e3518ac2861b0c3405a80b7816e21e23f7c7ab14061d9c3e747ed8e26297c39e419b83362b0a3f4c55b0ec211fc04f47e5956e16a437d85ea84d31e6c0ae82688fc3060c3cb47cf93da182a3e6c51d0c9516be3d882ef070e00d420b831714ca03622d3c4f30b4e16ba3e4c91b0f4609b4469400d828e0032261c0a109851f1637f87b48e8b1d142e447c38f5e00d41c382590c76204c4b347bf8922236a3d6c77b12151e7631c88df0e162f5a358ca03150226cc35846f98a421be217cc92105f107fe11c81fe86130c244d245cd81ba2922286c5cd0a191e6e3d587890fd116160db858513b11dee0a2814b03ed1cbe502872e80631ebc14182cf006115fe09e83088233052408c407389ba01cc152419b8336270225ec56303ed0a5e14b876701f90aae385865913910a5e54184bc83af0a5c24c857e80671ebc20b87ab00660aac16f82cb059a075a1abc7b106f20d5a3bbc1e50151020e041831487c32e5c1f044bd940a28340cd84bc8eb70964234808080bf1ec41c3805f0ef11cf6560859886af1ec412c8469062e) (ReplayFast.packedGroup 6 0xbf43da8761082e009c26e87a3002e055423482590c760acc38786ff0cba05443d187b5019220343db8027002e1d840aa863b082e0964159865d0e1e00d417e847b0aee032c41883190a8218540a580a30832242c027839a81971ed43d180c9101a1edc01381550dfe096423482fd08f6032c150415182a220c42a081850de214b20a8c1510541061602284e310ce18941b6895d0d360a920aac7b10f461ed4064880d0f6e009c17e847b0e1e032c0a8c035002e0bf43b0841708f601e4505809707361cc40ce86b5036e217c0a886f1066a14744c185cc819715dc3d180350ec2105c03c8a0b012e0e6c0ce81510b9e032c2bd872082a312141c6841902421b0c0a5879281b328ac15540c9901a1edc0aa82ef08d21e8c1c380270f6a061406485bf161628141a28a2f133e23ec1c284f313da0ae444a89f7006a02ac5a38761032e2b345eb8bb5163e03644d986950a1a2a042ac881f0be62cac3fe8b3f0f0a097c5cb81f512a620ec25389c103c607c413585ca81b31e8c469880d16160d144cf88fb12360e1427989ed057222544fb80ab168e065c5668bd7176a2c7c4968a630a1a156440f85f316561ff459f878504be2e5c0fa89531076129c4d984ca81931e8c1c382590f6e0bbc01a870f0ec2105c23d807901920cfc3b281110b2602cc13881510cf61dc2064c4d500f2089c3d183870f6e0bbc23d81c3036e24ec3d18035082e02cc2178591061600e406480d902961e1a0e1c2270f461edc26e847b139204e41db890f102506163d18155070e20343db846905de0d14517899f11f6246c1c284f313da0ae444a89f7006a02ac5a387b5082e065c5668bd7176a2c7c3b389b30c1e266c2ac82a9145e267c47d891b070a13cc3d189ed05722254055876713ee1ed4307899b0ab22b344e989b30aee20343db815505de0d145a38761032e009c23d8bd7176a2c7c26a86ff125a2e1c46981c11586129c56a85c30bd61ff45958815167e1e1449288e11716254c59d814f164e2e5c5ce882903f62eb45d28ba7030a0f9439b83ed0e660fbc47881d9148a0ad404c8ab90d921b2c19381c300d50aa658585bf10d2207c2f983ad16561ff44968b3f11a61e140e0825f094e20ec4a98b9703e9070e3a3865682ab28bc4cf88fb070a13cc3d189ed057222544fb80ab0f6a065c4068acd17ae1ec458484d514c614342ac881f0be62e5c0cb899f12360e143d189ed13ee1ec426a8a630a1a234c4968b47176a26cc0e084a707561e2c5c340cb8a3a1e8c2bb85f502ee20f43fd402b86b622ac18083030f461ce436e840e804f009c2b187b50ec2070c0aa880d0f6e032c01587a2838718043d741ab8ac61d2426040cb8f6a1eac01385e50aee012a051c5150c95012e49d8a30804f1ed40e189ed159a280c3d58767133e23ec1c284f30dc620343db87b502aa06ac013804b156e27dc50680fd135606ac1a28b1f101a1edc3d587b502aa009c02587af0e5a2b345018767133e23ec00587df12360e1427986e3156e1f9c3f889990ffa1bfc5c38b97028a1e8c1048a6508d21274051837b032e0bf43b0857717ae2ed420988d3055211bc1798ac115aa2a4c2dc8b2b167e13142ff89250162053c0c189b30fde032c49641c38dfe1eca065c09f0cb211fc3d2404b8f46028c104837b028a27ac01a80cb04b20fdc02582b30dfe070c32c89be804f20340d587b5004e267c1a2819717ae0de44f68b1f0f5e1cb45668a2f14061eac3b388fb00161f7c55b854d0fe20e1427986e3112a26ac4cc87fd0dfe2e1c585871316562cfc2628bb513ee14145608ad5152620ec058892511c22e2c26687970866060a1bcc80d0f6a267c0cb81ab004e0d1458f87af0e5a2b345178a030f561d9c47d800b0fbe2adc2a687f1070a13cc3718895135626643fe86ff170e2f5c4f689f70a0a2b0456a8a930bd62cac59f84c512361e8c3d78ab711a61bfc5c3872d145e15dc3b38acd176a2c7c38789b306aa24b425f8671029e12d2013c80d0f6a06ac0aa802706f21bfc3d9442b899a09b43cb43798f4600d41bc87b705fa1eac20b846904b21b3443486ff05420eb62fa85770f9a14743d642a185fa017c1fc82a10e622572150c097082e1c541d685610da60f2a013c0270f6a1bfc3d94027804e20343db87ab02aa06ac27587a30f6a15dc38783550855009e5da880d17ae2b340aa81ab0f46025c2d68a2f0f561d9c4f6899f1406246c469892d086a27041c289f70a0a129c58f819714c6066c56a88fb09e61b8c44a89d30bd62cac3e382a10aee1ed437f8345015615642e187fd170e1314215872d06f226cc482814f0162249435c8561004e08b449d883c89d717d43d1857714661f3428e81fd0ef627ac1fb442b86de18ea150cacd145e267c48d838513da27dc28287ab0ece280c3d188d3125a10d44e084a7163e06ac0cb8a6303362b5447d84f30dc622544e985eb16561f1c1a280ab0ab2170c3fe8155012e16b440687b7006a1ed45eb8bb5146626cc37f8b87098a13ac55c872d054224140a780b1085513ae5c389b312362b3458f87c9029e02c449287630d7213343fb8670885724942e586b887572c7c595880b102a2c2435487b08533280c3d58acd094e1a9452d426f94ca1ebc45d89e9140229fc41984190cb621e420e856683570eac3d787b10f6a1d843d585770e1e))) (q (ReplayFast.packedGroup 6 0x15642f987fd0f6a006c16e880d17ae2ed45a3878504be26cc3d188d3123624b40cb899f163e27b40038a931076254c5cb81f4804f006c16e899f11f624b419c84f30dc628bc44a828f032e298c54185050ab220343db87ab0aee1ed43d1891b11a6009c02183a1012e03ac37f87b300562adc560855313321ebc38783f9170e1d9c5018bd7176a2c7c4d98a5b0fca16a4595880b00ba11fc2398477172e01ac1d080430f5615dc2b5814b0e1a25e421c85cd089e1bbc373807b02ba252c2ee80f711fa179c4b783c108460ef40c3406b92760c9405386050ac203d407b82f3128a1ce431989ed161209b43b9405d901a1edc00d87ab0aee1ed402183a1012e1bfc3d9802b0f5e1b5c1fc876100ba006c02183a1012e03ac09e880d0f6e0bf40a5870d08720db4227807b0cfe09741338331116a08ac1a3812500d5017632c893b0efe07dc3c3832502ba029c3028561089e189402e873905f6093412d851102421fe401b82bd09b101763d9813d05fa0e8402184190dba099409f8a6d05f601741e98087054901ae16181868057010c1d0809701d60a0c01a84170056052c20c84e90b961a84159402b882e00d41d0804312761e1c19287f9014e047c4074027933e23ec19c84f30dc628bc44a828f0ab2006c16e87ab0ece280c0cb880d17ae2ed458f8b471366296c561855313321bfc5c380270e1e2d1c3b082dd032e267c5da8b1f13da001c54985eb1656202c3e388150f0a24944708b8b12a6053c25f8ab9030a191c06586bf0d0219f406e806b087218c41e84027956e1f942d48b2b10161f1c40a8785124a27b4470826d1329006e406802700361ed407c87a30036025401380790056158c2f287b5101a1edc0da821b08f61bfc3d984870b7a24ec15581ab0e1e062c38687b101660e9437786e70b221dd402280ef0aee16cc1cf859f089e18941e8857308b503e63db81b508f61bfc3d9848709aa0aac3d8402b8f46006c40687b7004e11ec07c87b3090e06d401584d50f6221c44e4402b803620343db802701f21ecc26e8627036a086c085802700f2006c0a2820901f21ecc5328627101a1edc0da86730436081423d84870f6a1c3c26e876102221ecc31380e90f6e125c0a28417006a16ac2c4819512de195409687b3082e00ac2288255153d04b643887a482231ebc0c283a50b221dd40f3898f008a13b40888025043a0cc40f981210a820554326410b8f620bbc4e4846905e21b341db84de81f31bfc3da40c985fa0bbc26a87b08037006c06487af0c821ed2064c01b0bca009c40680c90f6203e43da810b0ac61edc14386ff0f6621c44e4410b8f461edc3d8856308f6089c37f84a30f6621c423482590f72117c09781b701fe158207cc80d0f6e03243d882ef004e11ec2af87b4819303243d986ff0f6903263d187b50036158c40687b701921d8430085e5004e11ec02585bd127619640d5870f036e160c2bb870d096e1894116836101de0bf400b837d06e60da422b86af08ce11c437880410bf217c4271852d054e15cc15789690b8a199a077c47b09aa02cc1d28079037204e438381cf09da00e402c813705bd032600d880d0f6e1ed42f2804b0cb2160c2bb86e10c4a06e41b084ec809f28145668b1f0e5e2a04560849115aa17ac59587c68037006c3d986ff0f69006e3da87a301f2032400d804f156e2b34517899f11f60e1427981970f6a1ebc06489b30d2a2a0c3a68895135603e41a28b1f0e5a19243fe86ff170e20345eb8bb5168e135440a8b0b0e262cac59f8785124a23845c5895310762a4c56a876f1581006e40687b707f21c3c37f846905de009c26e847b044e01e40d88a0b0736279c1628097033a042c19e8341092a03bc4ae82a50036048400083d70a2a04b41f181770de205fc0d6832881931ed437f87a301f220343db802709ba11ec1138079036203241fc810d0736279c162812111ee0d0424a81c3083d032607c8345163e013c3d7872d159a28bc55b899f11f6002c48d838509e61f5c2a687f10f46234c49683950e9a22544d589990ffa20343db802700f2089c3da870f0dfe2e1c177819708f62f5c5da8b47019220545608ad5152617ac59587c70f0a24944708b8b12a620ec0c283a50b220adc01c8b9705e618220e1c41111f9061605985230cf505661aa85690b9d054650c8a1b02b2171c50440f9809e1ebc3da8761161228bc0a887b10e1e03e428e86f114c207e434083610ad6138c52040f98f5e1bfc5c38761159a1cb455b899f11f6002c48d838509e61f5c2a687f10be61e8c40687b705fa065c013847b17ae2ed458f892d14c61bf4086822700f2282c1cd89e711a6025c1ca80450072007c09088f703e61d3432682f301f2090444a8a7f13561ff43898b2b167e13145cb882103f62eb45ce8155124a281439780b113da2b0459d8a810f7d055635d87af0dfe1d842db85130b4a168c27f864f10e21c3451b84390e861dfc311861f07b611c4234868f09f61ea20a8cb47163e2c24566804f0f5e1cb45178ab7133e23ec00587b109aa24b419c84f30fae15343f885f30f46234c48d83950e9a22544d587131656202c53187b50dfe2e1c40a8197101a2f5c5da89ed0a1a2b044d98a8b038212440c1877c81971c3454640c9945e26cc11240a380f2089c23d8139025a04840dd895d07bd013e40687b70192) (q (ReplayFast.packedGroup 6 0x1124279819713661a54541874d112a1ec4177847b102e11a4366883307462d1c1a28b1f00ba2cac59f878500822e941f282f3078e03b453283110852008a035c6e90daa1b2a02ec4dd0f620bbc585873d156e017c4074055803600340e4880d0f6e009c3d8851d05de11a4366847b102e15dc2fa8177107a22e420c84410822105410b8229038e1c6a020cb870d3900be58f806a804f00bc006880d0f6e009c3d1827d09a900be013880d0f6e03243da8027005e1352019c7af082e0b2420c803500aa13a445c80c5055d00be37f87a3003604f4006880d0f6e0e64013851d00ba11ec3d984dd0066024c03884c1005e2adc318870f00822982017c00d101a1edc23d801b07321e8c09e87b309ba017400b8077005e06dc42183730d6900be3d1805d145e1ecc5c3801b101a1edc00683a3161211ec1cc813d09ba1ffc013851d0066267c4d98695002e01dc049807103ee08b42fc85f109821d1c39f84f50892065c3978ac1163e23ec34f88950e7a2cac59f85d50ab217cc04384c5015a00bc0a9841d014e0404061851d0f0e15a42b580710b9a113c297883c8187130420e880d0f6e006c0068017027a137403b883302a611ec0b2812105be098c421836306e617a408381090cb2115c1e281790ca9010633e8040815b28140068197101a2f5c5da8b1f05e607c44f68a81138220d45898b27167602c4492882703f62eb45cb8b9c814f20cc3db844106d6163445c82df0fba108c0b1820f052a196422b8655012b0b5c10a409386da20042274077873211ec13281e1076e0bfa038c56b0c4900ce3db847b073204f426e87ff07f2005c0a987af066a00d41be841710be01dc164877b045a00ca02cc07100b2073203bc0170f5e105c15687b709ba054c1cc847b05021ffc03b81bb106609740e6884302d204c4118848d06c6239c157405d804e003402e880d0f6e1e8c13e84d480bb1ed4013857b00ba1892013c01b001a07243d1400d8f6a003437f87b2801b003437f8b86801b024c5a380950f620d1458f880d0f6e1e8c0068145041216bc55b8b0b133e23ec3d58027089213cc37187671406065c4d986951506283407e82ef014e1b9439e8b2b167e1e1400587df0fce13942f987fd172e1ab45eb8bb5102a1d7445e8925040d029e4cf89b30d2a065c4f68a80812b024c26a8026812700343d1801b004e20343db849d069e04f404987af0f5615ec28e85f50aee1d84378870f0b9a15ac27184d113ea26b430887251251024e3db87b108d20bbc0a2820914ca04f4319837b08c60d34316880710ca0efc29e406b8f8e01ac5954087963e202c3fe8b2b068a2c2439e406b8b72155c2f5405d847608f42b5856e806f1e8c3d78035082e1fec141837d0ebd003600686ff0f6500b6010801f00321e8c04b858e805308dc23988b0801b28bc4cf88fb004e1eac1c284f30dc6225414787a30bea15dc3b38a03032e006c4068bd70f6e2ed458f851d0b9e05dc41e856b1366299434a8a830a0a156400687a30f56009c2fa85770a3a20f40bb801b008620343db802d0f620bbc23486cd00ba20cc45c802910f2037c0498091016a138445640298f4616bc3d882ef08d21b3401480db01c2034c01b821904561ec417784690d9a0e8441988b9024221940b68411082a1b1406a88b104b611cc111863705b2236411a400d8f5e2ae43e182d1082e003401a89eb15822c2420c828113da154c2e18599140202445408b2b0ffa2e5c4e08b3f0df62a4c5898b27167602c412f81f512a62d1c141837d079101763d887ab09520d0c04785bb02ea0dec29982c080530e8402184b3106622e443c812109c2043c01486ff10e218941eb889a805b1eac2bd8624804f1ed401386ff0f65009e016801b0742010c0138627114601d411085510eae203403587a30f620824063805c80d720343db802d00360e8402180270c4e228c03a82210aa21d5c24781eb0f4601763db87b108d20bbc0a280f501ee1b3441986dd10f2104401482230fe500b602e801b0742010c0138627114601d40a28757101a1edc3d1802d0f5e021c04a806b06b624ec1a9406b901a006c3d5802707421d5c021862711461edc0a280750f4600b43d78087012a1bfc5c38b47133e23ec496833909e61b8c005876714061f7c0cb8a631506283414b84c7156e1394209846f1582154c2e180f701ea246c3db81450742010c4518075005a2adc209846f158208840b788d3125a065c4cf8bd7176a26cc03587cf128a1f942d480c7172e0eaa04ac4130f6e08840b780f70742010c4518075028a0bf411783f91112222c41686f312de030c20881ae805b082401689eb0501021e406801b0f56009c1d087570086189c451807b0f6e123c24e84970f4603dc07a8221028a15dc4a2823708e611841f3806b06b60c6c1a984890ba602b2035c7b708c211cc43887a480bb1bfc3d9402b859e1f42013c7b5133e23ec4968339145e0a3c27986e3112a1eac2bb87671406065c4068bd7176a2c7c3d1891b14c6234c54185050ab2009c3d88b0b068a066c2f985990ffa2cac59f805d00d61e8c40687b7003600ac37f87b280d72adc37f8b87098a27b454089c10b5220ec058892511c210ac5c5405d804e1ec41a28b1f133e23ec496833909e61b8c51788951406065c5318a830a0a1eac3b3819b161616645958b3f051e) (ReplayFast.packedGroup 6 0xbcc257878512a6023412f885d0ae220845ce8b090879001e5c28047168e1ec41a28b1f161628bc0cb87a311a6267c496833912360e545318011087623ec279874d112a15642f987fd102a27b43da87b30cc22f5c0e48a030d62066c4e0859916562cfc3c289250346254c41d866b1366001a025c0850aa620ec017866480531ed401486ff0f6500a63db80050916124c0a487a30ed6012c03887af00961ec41a28b1f000a1e8c3db8029145e065c469899f125a0ce4023891b072a298c0088b0b159a23ec279874d112a274c3f68b2b167e1cb421d87f10be61ff45a3878504be2e5c5eb8ab71582021441d895310ba2e7441485790f7a1e5c0c189b300ad01c63d8846905de16bc1c38259041e188433682e50fa100a620381490f620bbc23486cd0dba122c2498043007e0e841d98897054a047c2c68869032a064441983810f8201bc014406b933e24b419c89ed13ee28bc307899a80bb217c14e405793da070202ac339150626cc4bd404b800a05243d1876b080e1edc24584930ece011c5a3899f11f624b419c84f311a62e5c0cb8bd7145e2c7c1fd895700961ebc55c863b015600d458489ed0b1227dc15c889509ca17cc02a87fd00ba1e8c00283fb009618ec58487af01562ae4517899f11f624b419c84f313da0ae444a84e50be62c7c0a487b70926122c20380550ffa27dc01a85890ece011c5a388d3172e1ed45eb83a507420e5c566860d0166246c22c899b0e7a2cac59f878504be208402b8a2f0ece0ce44fb845913362b04545849080af2c4c5938b3b12a621745ce8bad14422ea45cd8b8b00ae2e1a02ec9b30c1e266c560873d16562cfc3c2825f1236070437d866b16262c9c59d895310ba2e7441485790f7a1e5c1368a0303921c1c23d807910222464566803909e2291416f894d06a1015e382888680ab00d40d4404b8f4600141fd89570f6e011c3da804b06b613b41c980ca8097011c36b800502921e8c3b587b70916124c2bb8b4711a624b45cb87b5032e267c5eb8a2f163e012c36b87b51276112a025c04b0132024419383530d9626cc340867d087203fc4d38787064a1c042f3891b0bee132444a82250e5a1bfc3738b87033201541fd83f50916124c412814900860d2c3f5806f10660d1c31481a504ca0ebc221833a80ab2b344e986490ffa2054410800d16121c4c02a404b8f6a24ec00287a30f6e1ed4023857707f6079c37f804b161228bc4cf88fb125a0ce427988d312360e543a6889508762e1c36b81490ed6122c2498825168e2e5c0cb8bd7163e0c9c1a986cb13661a0433e86e70dde089447784390ab207f42f383250be622e426481990ffa18a440a882100ae0fec1fa8493104a0524021860509060d2c0d280f501ee01d40ca8655075d015e40f8054801b2b344d9892d032e267c469891b044a25ec3b38bd70f6e2c7c006878f1406066c0178785124a2e745d68a2117522e6c5c58953029e27b4482405596562cfc3c28925173a2eb45108ba917362e2c4a98b3b164e2c4c351808480970fec0f381490ed6101c4128469031a012c234895704ae0bb40548365054a06842268a86809722e416f81fd0ac208b439d85de808f1ed402386ff0f65011e00281490f6e1e8c3b5804b008e24ec3da404b8f5611ec08640478f6e246c00282fd09320ec437080470e7612b2023c0050f461ed40eb80970736079c0a4876b0ea2065c517822d0ac226cc1798a010dfe0ed424c899f170e27b45cb88fb001624b419c84f30fae2adc2a688d3072a1d3444a84e5159a26ac4cc8b1f0ffa089456087af010a00bc26288210ece1ed40e08183029e02c44928b9d175a1e745d48b9b171613343cb867116120b14501403188fa12aa013cb97124a2e744148b8b08d61d645cd87bd11be1e5c31c8183175227045d283e5019a10d2011c6950f5e1cb45668ab7172e2f5c3d98b87124a27b45ce8a81105227040c1814f12a62e2c2bc8759173611b4510810502660bcc5d4401b80b20b7a008c9ed0a19003611680110b3a168400640118f5611ec03c881905de2464113814908d2101c4e5863500ae00e401e853b10be04d4051400d88f601e440c854105de24640a48469139618d40e2848b00ae011c01e89730242217c42984d2800b1ed437f880d0f6e1e8c011801b001a00143d580f9039100163d986410f5e0d3c3138577080219a402183a1044203cc3f5807b00ea0044261895d0502113c08e8511035616f40028255083a1d04386893b10fa02cc2fb86e70f5215dc2b187a90b6617941e7845b09ee13ec2a582e312bd008e3da800d00461e8c3a280270036008c3d181c9001a147425e822d0c821ebc3a287b30b92107440687b70ac60a1c200847b07320bf400b803100b20b2416f8127022626f428781d307a6045c12887390311009e006801b0392203401387b30f6e158c28e85e501b1009e26a87b0804700343d585770bca012a006c7b500461e8c006801b043620343db847b004e1ec4177881708a6010437f87b2808308243d882ef08d21b3445f40238f6a008c37f87b280471ed437f8a2f133e23ec22487a300aa1a7c44a801b001a072440687b7004e1ec41d187c30a3a01ac2ea8b470f6a26cc1a28b0b032e2f5c5da8b1f170e1a5439785590be61ff440a802302961dec26085f90be21d1c0cc805d16560f82011c99f11f6)))) (q (q (ReplayFast.packedGroup 6 0x1edc1d882fd09320fe4353828d06fa222c2a388d702b21f3404e8242801b001c3d7857702b1001e00287b70f46001c3d581b9044e00343d881b100221f143d940118f620bbc0a484070ed611a436686dd081e094c0978a650326158405e830c801b1ed400686ff0f65003600281490f461dac20387b70762001c3d5847b008e00341488035102216240088a2f133e23ec4968339000e1a7c44a87a30f56072456681970f6e011c002800d0522298c39789d30d2e15644f688d3140a246c21a8149080e00d42c487b50ec21dac03c8227168e2e5c5eb8b1f0926122c1fd8023000a052420380350b121eac14888110ed624ec36b80050916124c3d58079044e11ec0a480b306a6112c37786e70b221d9421786810cfa00e416f8351087201641a483c114b228aa011cab90c762b040278b090b8612443c280871626097c59380231022072403c822708f60e942c88765085e0cc4012804500720b7c2a0809106a2193441c82e70111008e05980990ac203a4500860d1676254c48a8b870e061c3c490401190c21e7c445803105160944232809907fa004421281ec801b011c00281490f461dac20387b70762001c3d581c9159a28bc4cf88fb125a0ce434f8895044e11ec34b8a05168e234c5cb87b5032e2f5c58f87af156e1cb427289ab13321bfc5c380230f5e1e8c00387ab03922adc5178197133e24b419c87b708f6011c00283fb12ae2044531872f1582021456688fb0d3e22544d589ed009e1cb434b84e51332021c5a3878504be234c502891b086a1ed40a4876b172e2f5c4928b9d1052009c03c8227163e16443b2842f007207c4500853b13822c240c1814f0f2e254c00640278e1e0612011c015161227b43898b2b1016205400880990ac2246c5318a01086a1cbc0278ac10f0a02144928b13173a2c9c4148b3b12a62e2c2358b9b0eb21ef451087971752060c51a82f280231b5c3d58079044e1edc23d80b306a624f422585910eca10bc1828331007a00e416f885f0ada04ec0be83fc801b1ef42bc400780462e1400687b1068a2c2c0148047168e267c47d892d067213cc3d188d3032e28bc58f8011004600343b3800680232b3400880ab13da0ae444a8027145e267c47d833909e627b415c889513ee1ed456687b30cc22e143d8834516161d9c5a38bd7163e1cb44d9860f0fe2266c2f9881f0ffa2cac40a8b3f0f0a24940d189531076129c48d81c0804f2ae427285f30ffa20543da87b30cc22e5c4108a2f133e23ec496833909e627b415c889513562e143b388d3032e2f5c58f806b13662b04267891b0381004656687b50f6619845c287b1068a2c2c47d800b067213cc3eb8bd7163e1ebc55b872d0a9a26cc3f8897b0be62a0c00887fd0e9a2b0440a88950095008e3da86ff008e00143d1800d12361ec41a28b1f0f6e0ec4014862d08de2c2c4cf88fb0ece24b419c85a702921dac06382ef0ab611dc0388ab70e7a2cac59f8a2f0c6a0a3c2ac85f30ffa2d1c3c2825f15821ebc20384690d9a1b745018bd7170e008c04c802700860e8444b81e7031a12ba013c0851076254c4f68026804715dc02380050f46003439d891b0f620d1458f87b7076200a4316846f1616267c47d8767125a0ce42d381490ed6031c177855b08ee01c455b873d16562cfc5178635051e15642f987fd168e1e1412f8ac10f5e101c23486cd0dba280c4698197052a12b453288b9136614ec03782c100ee14dc2d48043004500c63db83b10522052426e822700f22044277880310c203a444581bb08ca0a2c2a3876c801b003449d87b4802b1edc177855a801b1ed400686ff0f6500360068b870dfe1ed2006c005005201543d18291006a05242058589001a011c3db80b3074a0054517899f11f624b419c84f313da0ae444a8ab9032e1d9c03580ab09ca046456689ab1582170c0438b4711a620545018acd158228bc47d833909e60ae444a89ab0ece2d1c5cb8b1f1366246c3e48299029e00bc0588925173a20a402b40158f6e0ec42058149044e2044401803110c2222c2328015051609440f6876c80af2b343b38b970f6a2f5c58f811b029e254c5c5846b17361d64236879d0fee1fd415f8ba8801b1ed437f8b87008e015400287b70052046436b86c90cfa1a044d9872d159a1e8c05587f1145e267c47d892d067213cc4f682b9112a065c0a487670aee01ac4e9899901661bbc373844b064e1dac5a388d3172e1ed458f88ef0872246c0fe85e7095a01dc53281991586129c500802f0ffa1e14262892510422e740068bad161225543ce40558f6a015437f87b280ab2adc0cb87670aee00144cf892d0f46234c02a8075008e1ebc0358ac1145e23ec19c84f30e9a225456689d3010a00bc00587d70a9a1cb43f885c3010e2d1c3c2825f00521b5c36486810cfa26cc05986ef0dce112c1938b970f6a05245eb8b1f0dfe23bc21c8b87123607f42f384ad124a015c1378199173a209c0c1800d029e2c242c3407793da070203ac0750f6a1bfc3d94075945e267c47d800b125a0ce427987d7156e15343d181c90dc622542728a030742001402184270f5e00a42bb8767008e2d1c4698b970292065c5eb87b7163e0ec4203876b06a601544d9835b0d0219f4282897b087227b45608a810f0e0c942a985c31382246c53284370fd6021c2d4826d140201bc03a802f029e) (q (ReplayFast.packedGroup 6 0x443d987a3004e13540028407000e08240ad802f000a1edc0eb86f10f5615ec2fa80070a4e101c2bb815b0dae187433e801b0f5615dc00280070f6e126c13a87b503de1d843c1809e80371ca43da8439003612842f0852b0f02179c3878543114a1c72017c7af0b82059c0a6828d0889009e00380050a4e1e8c104815b0f661dac3db849b0c4e104c0de81bf006202cc1d28a8f00821ecc002800702b61e8c3b582090c4e1edc24d8527006202cc1d28a8f082606fc0de891b127a00bc148851b004d00be3db8007000a149c3d1849b082606fc3d98407037a12bc5a38b8702b61dac1048a6514022c7c3d58767133e23ec49683390b4e11bc56689d313da10fc37187d314061f7c26385590c4e02cc1d281e70ea226643fe881505e6234c0cb8ab7158202140178785008e060c4d987ee808f2e1c5eb814f12a62e5c48a40418f5e0a4428d846309da18a2008c7b1048e010431682ef0f5e026c3da81bd03de004425787e8806308240ad876b05fa0e6c547849b08260884104829f04ea009e3148462804b13740d88026800f1ed43858006803725cc213809e801f1ebc36b84da800f1ed400386ff0f65001e3db80050762006c007800701921b82003c00f0a3a001c2f28a308037003c00287b7000e00c43d5801b000a1edc007849909a9006e3d8829d0ac60a1a007c7b7000a0ec400d87b5000e17943d18291008e012402680050f461edc00d80250092015c03c8227076211ec0238291000e179400785770f6a001c2f280010095003e0078860809b06e42778563127628aa024c0070f5615dc3da85e5127628c2023c00500361edc3d18291004a1ed4023847b044e01e402b804f037213b402c87b70f46006c0028291004a011c02b804f037213b40e48079044e11ec1d887b5009206dc2c08139009a000414581a712421c241d28054809b04e43db8291037213b420282a5121e019c1698561074a0b7c3848255124218541fd876101120b8432840498f6e1e8c00d8005052200940238057009e06e427683b100f2089c23d848b09260ed420280070bca08e4026847108c2111c09c81cf00b6000414581a704a201242ae854901fe116c2b081de8093037416a892109ee1b2430d83890091016e2768079044e0a94487805b00ce1584074806500c20b7c30d812304aa076c07d83d2809b00143d187b7000e179400d8025008e0a441d8804f037213b403c822708f610143da820b0a360a940d382510492260404485410a221d843c8804d0576035a02cc70300b206dc2c0813912421c241d2876500a9016600387b50bca08e41ec886c80ab01542c840498092077a02bc291080a0ec43d882ef070e096402e83170ef20a2c127831d0172240405f884a809f001c2bb87b50bca24ec5184047800e1eac2bb87b50bca24ec51840258f6e00141d88025008e1ed400385e50f46013c014c2390051012e11f89211461011e3d580070aee1ed42f282390051009600287b7000e011c02580250f620a742b1828680971edc00284990f46006c023847b044e01e4148804b0f62015c0db85810aee04e40c281b9074a1644276819d00a9015e00387b50bca08e4014405580b2244a025c047000a1edc1d887a300360a44003847b080a0bbc1c382590a9e11a414e805d049206dc000828b034e015400387b7000a126414e81b7047201e4113847b0bca1e8c22d804b0bb6157407f856103be072c04783f080ab06043ad8779063a10b438380390e321b3a023c7b5000e17943d58577047200a200dc7b500aa011c3d1801b0f6e1ebc00283b1009e001c3da85e5047200a202ac6ff0f65013e03c82270f6e11ec00281b70aee1b841638293037213b401e8590801f217c2768129001e0754091878c80371ed4027801b0f62001402380070bca1ed414e81b7047200a2027c6ff0f65006e0238079044e1edc00284990f5e11ec3d1804f036e16042bb8139030a06e41d28591007a00e427687650035013e00382390bca00a43da404b800e1edc0028499047201e411385e50f460a740278079044e1794002859b0b3e116c22785490095013e34585df0a421574025c2d5030a00042c8803d00b900c62bb8030808f1ed43d58577000e179411c8028806317d43034029946214843124027844e0042011c14914ca1862003c0070f8a1eca006c4090535001e0068005000e008c3db800d0f620bbc3d184690d9a00140a4876b000e126428e8545071222f445c80150f560a7439d829480471edc3d882ef0c6a1eac1d886e10e76173a00ac5770bea20f2006c00502921e8c20380070f6a00343d58015006a162401184d5006a1edc26e847b080e0ec40a482fd09321a9c14689d70d561d842108425037619541c8837500fe1a6c12885410796197441840238f6e001400381d709a9005600384d5000a1edc00687ab08f6001c3d78023004a00545848acd0e5a28bc55b899f11f6002c4f6843f0fae15343f885f3076205243da84070ec228143d1876b172e2f5c58f82fd07f2275c370846f10f62b041fe86f1010a108421284bb1626198c0a88b270ffa0cdc59d8895135600bc058825f000a05240cb899f0f4628bc58f851d136623bc37f81fd170e299415f8695122a2a0426689c10fc1009624c84d4804700143db81d709aa001a006c007001a135400281490f46101c01a85890aee) (ReplayFast.packedGroup 6 0x234c49680750e9a023c00d84c7013617cc3d580090f8a1ecc3d88469172e09840cb8b87145e019c28289b3103e1e3c589807913ba00e415f80c1101222142628821011a12c404486f7175a27344ed87bb030601641754079976a025c2bb87b30f621edc2348b0b170e01dc13c8787033e263402682bf101222142628821011a12c404486f7175a27344ed87bb0e2a060a011c05f12761be43db86170dd61d8432882b10d8e1e644a48685071210e43c3802280bf185c37587610ca20ac403c805e800f1ed4000851d0ec200143e287b30f56001c00a81770b5e1eba03cc6f90ad6189202fc93b098209e43cc827f04ee188c1c583a906e1013e3e287b3000a0fe43d585770f6a0004116822b0096013a01ec03d0f61012628e87c50f6600540bb8a64807b018c04180d08053007c3014005800a1c2c3da400580020014376851d00f202743e287b30f621edc014803d09361b1c3448685009206dc14e403d805201e43db87c50f661ec417786348053001420087aa800b00a40e480010dd61eac00085770f6e1f143d987b10bca00f4002822d0442177c11c855d12621b4417788bc800b1eac01e85e5005215dc3c88004807b1edc3d882ef0f5615dc2f2803d045a08842b185de807b1eac01e85770bca1e4401c403d80f21edc0148043084e1f143d987b108d2022c3e287b10f661edc23480790052010c02f8001007a01e43d585770bca058407f815702be1f143d980290f621c440288482807b00f40b5408b82061b3416f405f800200a402180790f8a1ecc3d8855b007b0e8419787ea80531ec43db82ef00f21edc01e87c50f661ec423483b11006126c3da89cb036e00a201ec7b70f620bbc01e80790f6e126c3d5857700521ed201ec0010dd61ed43db87c50f6601e43d884690ae200f43d7838704b2020402f403d8f8a1ecc3db80790f62156c0008469007a094c1918310807b1f1403c87b50f661ec42ad809f0b2e00f4045409f8f6a1eac2bb802881171eac2bb80010dd6185c195832f0fd608b402587610ca1017e3d987b108d2270c045805e80531794014405f8f660ec43d88469070e101412c831700be146c367888f05d226e203cc7b10f6e0bbc3e287b30f621ed432087af070e158c3db8001062e01e43e187b30f5e09641c384690c2e1d84375865110e2128c22f86cf0d1a13e204ec0970f6a1ec43db87c50f66158c04e83b113aa12642c2870d127607fc14a8506813b158c3d882f506f61f143d984690c821ebc12c807900be02743d784a310e219ba04ec36f11da130438b867881372b343f88a5f09c9024e49288268017002c3ef408f80161f5a046cbd70f9502265eb87da80cb01942eb4087928a1e9a018c62b006102162bb827a80ff05140b840798eb61ec2004c5f7001101de203877e8027004c142400d8916003203ac385072901c637a87610c2e189428c84e309a2194a037c00101c614d4312406b81c614d4312403981e600e406b4067945e1eac3b38a03138227b454089b312f501863d5878904d1009e3d987af04b211a431d8417004d01763bb891e80b7025c3d880f100c61f6403e88ea800f1bd413987ab0aee1e240034027804e23b202cc7b30f6211a417a84170e4e096401386eb0796197444740578f5e137419a80a080ab0db426e83070549014e04e813d0f620bd41bd84dd08d2257405081b30496094c05a8081061e20cc05b404f8f5e1ec417a863b082e017c1ab828911da1ce436f404d8bc6179c20d404b8f561e243cd8528809308e42c5404187061a240208382808f08b41a5402f805e173a020c6850872173a018c1870a7204ac11688ae805f147437685690ad624c4363402787721eca00dc7ab14061d9c359401186121eda007c7b705ea1d4a000c8710f6a1bfc00040078bea139a000c0010f6900161d08043096500063858001000e1edc0da80050936189c33987a280031eac00884010f46001400387b709361ecc313815b044200043d8845d0c5a11a4177847308ee07a40de81bf0d9a003c07a80f70a22232422f825308c600f408184210a8e2364252400f8f62103c1298311063e0c843ec40018f661eac3d18011005e003c000801b0dae0f343da85e50aee158c3a5823f0196061433e86810d7e0374373887d0176135c24f863f0c8a18f42ca825b0d260f3a000c005000e1edc24d87b50ec2006c2bb823f08260a4402987b30c4e08842b087b70936056c0f481bd037e118c276851b0eda000431482510492222c2108425014a02242a080b3074a079c16f898108e211944618a2d12d22642007c7b30f5600443d1801b0f6a1ebc0b985770e9608fc065800f004e230a017c7b30f561e8c008801b000a05cc2f28577080a10343aa87af001e0914461835d0a92009c06587b4804f1a44100401b800a001c11087b70936189c0ad82fd076a0e6c44587af0036009c43b872906ee0dfc3da8421084a1da438f893b008a01ec05d844f0c49009e00287b7076a1ebc36b800705fa05cc110857704ea07a44b0847111861d2c26d401b800a1edc1da87af0dae001c24d82fd11160e6c0b982210bca15dc313840d08060ffc3aa84db048a230c1ae84710a921e8435581e9037a06fc23b82750e3e23f4516887700f60cb4207803d089e0eec00082a305a900463d187ab0aee001400387b709361ecc0ad876b080e))) (q (ReplayFast.packedGroup 6 0x1a439a81270a3a100425e822d0a1d002635e8033002a083c3bd8723045a00440e881dd0d05001e0018001000a14c43d7851d0f8a1ecc3d58577080217d40bb883d042600dc03587b4800b00240008003000a02642404005800e079c1d080048013001c0028097073a079a002c0010006002c00080030cee1bac2f6800701e2001403685fd008a0ac43da40058002000c33b86eb0bda001c078801f0f5615dc2be87b50562185c3b0870f0db20114130800501ae00243d7822d0f3610c2005c48112761ed2003c0030002001c33b81150f69001e00080030f6a001c0e482b10e1e011437e870d0971001e3da80070f560004001870f000a1ebc015800b0002000c00287af006a1f143d98417071e15dc14182c905be1c34090807f0872227449082390f25002e49d8480800f00043d58789000619dc15886eb0c2e1d8438780450db2140c13080050f5e25a400380098002000c00287af006a1f143d986770f561e2437586170a0617b41c7857704261cc41be82af06de0d9c50b80610e1a147c21c892102ba07da003c70d0971001638682f8800721c43da80050f621f143d98001000e003428e86ed001e052433a81d70016000c321801907121862001c00f000a052400387b10f8a1ecc3b58001001a1bb428e800308d2002c00482db05bd003e000800d0dda14743d887c50f66001c3e187b50cea11a4005800f0036004c00787b1001a147400086ed000a1f143d980070f6a19d4005800306f6014c01e401b86860b02009c00300021ed433a87c50f66003c3d8800d0a3a1bb400387c3001611a4009814709ba1ec4234837b0102094c42f80a100d21ce2009c3430581003e3e280050f661ec400087b50cea11a4006851d0dda001c00580090006004c34383830d121a1421c84c1083a003c00680010f621f143d980070f86004c3da83830d121a1421c814700e1003e20c88b905be08343ea820f04220a5401d81f7001e13f4116847908ea021a009c7c50f661ec43da8675000e0e8c001400f85be00ec04a400d8006072400340038f56000c0008007001a1ed43c487c50f6615dc285812b0aaa19d40eb802e801b1ec43e287b30f5615dc00187b50002197c28e86ed0cea002c0048015001e018c078802d001a0102007c0030a3a1eac0bb87b5000215dc33a87c5000a012400387890a1604ac41982df0312006c110868900460102006c6430c4e033a005c2f51291000e3da870b000a001c3e287b30f6e000c203803f00161ecc3d88469004200240c682f680171ed449d80050f6e1f143d980070006075c3d880010f5615dc00684690c860e2400580190052024417787b100c6101c0a4804301020c54129807d06be0d641f5811f0b1a25bc1d3822b0fd5002e0a4876b117220cc023883c80071ed449d800b0f621f143d98007001e1edc2348003001e000400287b10f8a1ecc00387c30c86002c3d587b708d2010c3da87890aee04840c78419083a13042b4856b12621b1c1d2801b0a12019401880130b760bbc1c4830f122e0f0c0a0817b01c9000e001801d04ae04ba001c7b10f6e0bbc00287b10f8a1ecc3e180010f56144432186db0daa1ed43c48577004a15a42b589310d8e0e943ab8003071222f43d9400385be22e4419800303fa20f440e807b0026165430985b4804b00143d587b10f8a1ecc1c487b708d215dc3c38a6511a9006e3d98419083a13042b58624802708cc0ba812b045a0622005c7b512762c2c002899f11f624b419c84f30dc6234c3d887c50f66001c3e18001001e246c03a801b14061eac3b3800b098e051451785050ab217cc3da819700ce2b0c2cc814b09821cfc3a38085168e2ed42bb8b870ef6190c2ec85f70daa18bc02681990b5220245898815110a1e14049808d0962022437b8bad172e2732007c7b70f6a1eac2bb80250f8a00143d987b10f6e11a417a800907f2025c1bd80070f6a052c0a2814309821074007822d04560c942ef852507e6048420f853f0d82004a012c93b0f8a1ecc3d882f5000e0e7402d800508d200244198097008615dc01280050f8a1ecc3da8419083a130400085690ad624c400387b500461892012c51111720ccc0734023800a1f143d98419082204843d882f507f2025c09e837b08d2010c3da80010f1215dc1b6892f0a120194183803111d6034418782a5085223f41e181251509003e3db82f5012e0e743d98469008619fc07380f501ee1444090841f0a7e01441f483e30d061152004c7b10f66095c02e40078f6a1c2c3da8001001214d415880450f6e001c01187b70f6a1ec43e287b30002003c1b788670e1a18944d180550a2d008e37c862480131ed438580050f6a000430b86eb0ec2194415880450f621f143d987b70012008c3db87b103621ecc234837b05ea0fe404b800f004e0dbc1b484950cba219c2fd87d100e6094c05483e70aca087c1ea4023804a017a004c0050f6a00043e287b30f5615dc01187c50f661ec43db84690f6a000430b86eb0ec2194400282f5005a025c0048149080e1dac3a7829f0cba1f4416f831304ae247c0f283dc80131ed43db80090f6a000430b86eb0ec219440278097000a1ec41bd87ab0aee1f143d98469028a08244c680af004e012c2e8807708320d32004c93b0f6a1d845da80010c2e1bac32887b7009e025c5858005133e23ec48d838509e6) (q (ReplayFast.packedGroup 2 0x1c2c3da40018406000c00284d50006000400285310f5e14743e287b306fa001c20b803504261ed433a870b002e13741fc80570ebe0abc03782cd027a15fc16582a510be01a439a81270012001c0018001000a14c43e287b30f5e105c1be80350f6a19d400b875f04fa01bc2bf8213027a217c02b84dd054a) (ReplayFast.packedGroup 0 0xf521e8c3d380010f6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080808008400000040001000000000000040008000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080808008400000040001000000000000040008000000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080808008400000040001000000000000040008000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 87, 102, 156, 174, 202, 207, 219, 227, 235, 250] 0x400080808008400000040001000000000000040008000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)

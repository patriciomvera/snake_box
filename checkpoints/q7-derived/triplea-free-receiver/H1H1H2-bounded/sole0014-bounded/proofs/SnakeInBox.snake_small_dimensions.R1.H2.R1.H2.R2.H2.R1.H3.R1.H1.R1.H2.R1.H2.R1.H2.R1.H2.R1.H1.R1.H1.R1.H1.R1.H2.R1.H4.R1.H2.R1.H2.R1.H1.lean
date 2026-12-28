import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1b633c668cb)) (.fork (leaf 0x1f21e43a869) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15623c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10a20c02803)) (.fork (leaf 0x17a2d459835) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c895) (leaf 0x104e02262))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43d86d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a2644a893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf21a42c849)) (.fork (leaf 0x16e29c4b837) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd214424845) (leaf 0x2023f4788e1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xb7d68236)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf21041c835) (leaf 0x1f23dc74879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23c4748e7)) (.fork (leaf 0x11518d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x16e25c1b817)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x14621c42883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2944682d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x13a26c4681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x19a31446885)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15226444887) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x64048)) (.fork (leaf 0x1e22c454831) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xbcd722e2)) (leaf 0x3883906a0cc19031461044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e434839) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1f7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x12c828))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c23644c859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x13624c4581b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa2043e875) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225442815) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x1d638c35863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c4f85f)) (.fork (leaf 0x14e23c44887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1c230450899) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11c888)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [73, 69, 13] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1131a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x14624c43883) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc688b1)) (.fork (leaf 0x13a2544681d) (leaf 0x133836))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xb4d622c2)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1762ac5182b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15226444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16a2cc51893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141f5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xbfd7823a)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [67, 73, 81] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 1 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 4 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1b63346588b)) (.fork (leaf 0x1021e434839) (leaf 0xc458123c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea394718c5)) (.fork (leaf 0x15a23445885) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215429815) (leaf 0x3a05406805)) (.fork (leaf 0x1ea2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1c236464899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1622b45288d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x2023c4708d1)) (.fork (leaf 0x1fa3045e8ad) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1e238468851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x16a2744c895) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4708c1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1c22844e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xb956b2d4)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 94 [96, 86, 126] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 2 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d474879)) (.fork (leaf 0x1ce2dc53887) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22844888f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x720d414825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3846e8db)) (.fork (leaf 0x11621441803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2f45682d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1422744681d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11a884)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1d62b45588b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2644b817) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x1c236450899)) (.fork (leaf 0x1f62ec5983b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x13222442809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf3)) (.fork (leaf 0x16e2d459833) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11d88a)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e2a453887) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1de39c718c7)) (.fork (leaf 0x15a2344280d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ea2d452835) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc3c841) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1da2c45682d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xb0559232)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba35469895)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161fb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13225444885)) (.fork (leaf 0x17a2ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x18e23c43883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456831) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0xbbd70238)) (leaf 0x1ca35462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 3 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1c2344678cd)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a626c49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1021e420839)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18a22442883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xb6d662ca)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1622b45588d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c4688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213424811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1762dc59833) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15a2a452885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11e80c)) (leaf 0x3a06c0d019231844048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 1 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19e3346584b)) (.fork (leaf 0x1f21e43a859) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b452885) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1d2394718a5)) (.fork (leaf 0x19626c4788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x9211404805)) (.fork (leaf 0x16a2cc52835) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x105603404))) (.fork (.fork (leaf 0xd219424829) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa2043e87b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22a444829) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a454869)) (.fork (leaf 0x16a2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023e4788e1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xb85692d0)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 2 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x2023e47a879)) (.fork (leaf 0x16e29c51827) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224447889) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c42883) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1da2f45688d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x114a27)) (.fork (leaf 0x1ba2744d81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3d877) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225c43817) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc5589b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c23746c8a1)) (.fork (leaf 0x15226444885) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x78070)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xbdd742e6)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1d636c6584b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a27446885) (leaf 0xf35df258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12223c0880f)) (.fork (leaf 0x1ea2d452895) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1da2c45688d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x119802)) (.fork (leaf 0x1121bd) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1151df)) (.fork (leaf 0x12e23c43883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x5a034)) (.fork (leaf 0x1e2304588ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c629c528a3) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xbb56f238)) (leaf 0x1ca33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(bitC h 29 1 2 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 3 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1d22a4538a5) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625c49883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf21d41c835)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3846e85d)) (.fork (leaf 0x14624c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xb5d642c6)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe2043f85f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1622b4558a5) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x115197) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639471863)) (.fork (leaf 0x110189) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16a29451885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xc0d7a2f2)) (leaf 0x1d232462849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 1 5 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1d63346588b)) (.fork (leaf 0x1f22043c859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x15a29442825) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e21c07807)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23846c899)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1622b45282d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x106605408))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x2023e4788e9)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa34c49853)) (.fork (leaf 0x1021f43a86d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1161e9)) (.fork (leaf 0x16a2644a885) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1ca38c32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x11e22443883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x42004)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1c22844e891) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xba56d2d8)) (leaf 0x1ca32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 2 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a626c4a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x15229c14827)) (.fork (leaf 0x17e2dc59897) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12621441803) (leaf 0x12781e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0xb4561234)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x1d62b45582b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e25c49887) (leaf 0x130830))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1c23745089d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c2364688a1)) (.fork (leaf 0x15226448889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e07c)) (.fork (leaf 0x1762d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10e1f5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0xbed7623a)) (leaf 0x19231c43847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(inc h 4 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x19a32c6284d)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e2a453827) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1a624c29813)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043e841) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2f4568a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422744d88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xb155b2b4)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea35469895)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762b4558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x19231444885)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3185309611021c41006) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x43)) (.fork (leaf 0x1822c454831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac538a3) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xbc571238)) (leaf 0x1aa31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 3 4 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1e2384688cf)) (.fork (leaf 0x10817b) (leaf 0x122894))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a62cc49883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xa213424845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x18a29444885) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424847) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1622bc5388f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4688b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x11b886)) (leaf 0x1822fc50841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1ec3783f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x820e418821) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b45686d)) (.fork (leaf 0x1422644b889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d638c51863)) (.fork (leaf 0x19623c4688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1201c02803)) (.fork (leaf 0x17a2d459895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2a452825) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21d434859) (leaf 0xc1d7c23c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 5 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21d42c839) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1ca2a452885) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d2394718c5)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x5209404805)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1b235464899)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18220420839) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x17a2b45582d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1e2384688cd)) (.fork (leaf 0x1021f43d85d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22a452829) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a413825) (leaf 0x1e23a464869)) (.fork (leaf 0x13225449885) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x3105209411821441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x19216424809) (leaf 0x2023f4708c1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xb8569236)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 28] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc6c879)) (.fork (leaf 0x16e29c51887) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422444788d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f636c6989b)) (.fork (leaf 0x10e21441803) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45282d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1131ef)) (.fork (leaf 0x17a2744d81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1d232454889)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8a1)) (.fork (leaf 0x13224444885) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x6604c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c62cc558a3) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xbd5732e4)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1d636c6588b)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1111f7)) (.fork (leaf 0x15229c51827) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f236464899)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x17a2c45682d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x17626c4981b) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x3783f0600bd1742d04e03c) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b235469895)) (.fork (leaf 0x1fa2043e85d) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1021f43c875)) (.fork (leaf 0x17e2f45d89b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x18e23c44887) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x54028)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1822844c821) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xbad6e238)) (leaf 0x1aa33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(low h 94 [93, 96, 90, 78, 126, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 3 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c4b893) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x14624c45883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xb55632c4)) (leaf 0x37c3f8600bf1742b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ce39471863)) (.fork (leaf 0x3103205409011221842008) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2cc51833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1161f5)) (.fork (leaf 0x15a29451885) (leaf 0x13683c))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xc057923a)) (leaf 0x1d2324638c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 1 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 4 5 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1b63346584b)) (.fork (leaf 0x1f22043c869) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1ca2b452885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x6a0940a805)) (.fork (leaf 0x17a2d452895) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c236464859)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1762744d81b) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x2023f4708dd)) (.fork (leaf 0x17a2d45689d) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ae35469853)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1131e9)) (.fork (leaf 0x13a2644a815) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6785f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622bc568a9) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744c821) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xb9d6c2d6)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 2 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e29c43827) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0x1a625c4a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x720dc14827)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14624c42883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1da2b44682d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1e23bc768d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xb3d60234)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe2043f87b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b817) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1822f45089d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1922a444885) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7c078)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15a2a4528a3) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xbe57523a)) (leaf 0x1ce32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 1 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 4 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1131cb)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x120810))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43c841) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x17a2b45288d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc5786f)) (.fork (leaf 0x1422744d895) (leaf 0x108609264))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822fc5d83f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1ea354698c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1181fb)) (.fork (leaf 0x15e2b45582b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13225c49817) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x15229444885)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x14e25c47887) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x60040)) (.fork (leaf 0x1e2304588a9) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23d45a875)) (.fork (leaf 0x1c629451883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xbbd702de)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e2344678c9)) (.fork (leaf 0x104a07) (leaf 0x122814))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1d22a453829) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1021fc2083f)) (.fork (leaf 0x17e2dc53837) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x14a25444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212423845) (leaf 0x2023fc788e1)) (.fork (leaf 0x1622bc5588f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11b806)) (leaf 0x1822fc5e841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12589a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644b895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce38c51863)) (.fork (leaf 0x15623c4688b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2cc51893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x11e88c)) (leaf 0x3a06c0c918c31044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f21e43a839) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11221404805)) (.fork (leaf 0x1ea2d459895) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762744d893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1822f45689d) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1e238468891)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4648a9)) (.fork (leaf 0x13a2644a885) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023e478881)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1822844e899) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xb8d6a2d2)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 2 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622844888f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1c628c31823)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c42883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1422744a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11a804)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1762b45582b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda19431825) (leaf 0x1422744c895)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c2374688a1)) (.fork (leaf 0x19226444885) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x73)) (.fork (leaf 0x16e2d459893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1c62cc51883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11d80a)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x1d632c4584b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1161f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a2b446885) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16a2944a835) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021fc3e841) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1622b44682d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3c47786f)) (.fork (leaf 0x17626c4581b) (leaf 0x132834))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x119882)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1141fb)) (.fork (leaf 0x1762bc568ab) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13225c49887) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x14e23c43883) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x1e22c456891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62ac528a3) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xbb56f2dc)) (leaf 0x19a31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(up h 101 [117, 69, 37] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 3 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61ac2d83b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x820fc1c837)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11a22442883) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x108a0f) (leaf 0xb65652c8)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c64899)) (.fork (leaf 0x1fe2043f83f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1422644b895) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca38c51863)) (.fork (leaf 0x11e23445883) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xc157b2f4)) (leaf 0x3a06c0d019231044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 1 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 4 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1d63346584b)) (.fork (leaf 0x1f22043c839) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x15a24446885) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd212414809)) (.fork (leaf 0x17a2d452835) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23846c859)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x17a2c45688d) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17626c4988b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x2023fc788ef)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f43a85d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1aa2644a885) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1ce38c33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12e23c44887) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4c018)) (.fork (leaf 0x1e22c4578a9) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1c22844c891) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11c808)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1de3446788f)) (.fork (leaf 0x1f61f43d83b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1a625449883) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x820e418829)) (.fork (leaf 0x17e2dc59837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x14621441803) (leaf 0x12789e))) (.fork (.fork (leaf 0xae12423807) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10c16d) (leaf 0xb45612c0)) (leaf 0x1fe2fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1fe2043f877) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762ac5188b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e25c49817) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1622b4548a5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1922a44c889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7f07e)) (.fork (leaf 0x1762d459833) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1111f5)) (.fork (leaf 0x15229451885) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xbf57723a)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(prev h 1 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ba3346588d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xc958b240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1ce2a453827) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12621c42883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x17a2b45282d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1822fc5b83f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15a2ac5188b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13e2644b817) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x15a29446885)) (.fork (leaf 0x1f62f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x13222443885) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc3)) (.fork (leaf 0x1e22c454891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xbc5712e0)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 3 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021f43d875) (leaf 0xd0599244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1622a452829) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23c474869)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x19231c24847)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1151dd)) (.fork (leaf 0x18a2944a885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xb214424845) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xb7567236)) (leaf 0x1822f450841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17a2b45588d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13623c45883) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2a04c02803)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2a452885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf21d434839) (leaf 0xc257d23c)) (leaf 0x3a06c0d019231862088))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 2 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(inc h 5 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x29f2000cea50003000475340c19aba03060608d5e801f02f4007cc8d001f003c07340bd815602f605e80c2801f02f4007c00f18c502ae07780ab8156310a05ec0ab017b02f462340ef987603be61e8091812203be56880ef8a962b3a048c09101df2b34077c551159d030e62f80c398d231ca055c0ab018703a461940ab8156030e05c8c22815700e4055c0ab182500e605b80398072300205bcbf9016f2fec031c063016f1474568406380c602de28c8acc801b02d4006c00d19c102d666980b581863352006c00f001b02f4006cc69001b003405acc75016b318405acc63016b314c05acc45016b30f405ac577159d0036072800d801a02d601c80b5815602d605c80b5817a02d607480b5999e02d663480b599a202d665c80b581da02d665280b5991602d605b80b5980202d660980b5816a03be61180ef9866311a076ccbd01db324c076cb25192902d601c80b5815602d605c80b581d202d665e80b5991602d664680b598f202d663d80b598e602d662f80b5816e02d660080b5982602d661180b5986602d662180b5987602d661e80b5816a03b62cd8ad0816f31ec05bcc79016f32f405bcbf9016f2fec05bc0b701db1674568400d81ca00360068cba81cb32b4072c0bf195d003600680e5817a039600780e59952039665580e59926039664a80e581ca03b662280ed98c603b607380ed991603ae63c80eb964631ea073cc6918e9039664a80e59926039661d80e5963e30f2007c0bd001f003c62540bd817a03960748c34817b02f4072c0b9184902f605580bd81ca3052006c039001902ae01c80ab8156300a01cc039017b02b45f74039807202f600f80bd81c202f65ec80bd97b602f65e780bd97a202f65e080bd975a02f65d380bd960e2ea2006c00d017b02ac05ec0e5017b003c05ec0e9017b02e405ecc91017b31a405ecc75017b323c05ecc7b017b31e405ecc03017b305405ecc25017b30d405ecc4b017b318c05ecc45017b311c05ecc3b017b30f405ecc33017b308c05ecc13017b300405ecbf9017b2fec05ec0bd01cf167c568400f801e039e0748c36801f003c073c0b9184d003e072800f801e305a072c0ab01cb03b460340ab815603960568bf0815700e4055c0eb17bd00e600f803981ce2f0a00fcbbb003f02ac5de400d801a007e6348c76801b007c006c0ed001b003c006c0e9001b02e4006c0ad001b039c006cc65001b319c006cc51001b314c006c039001b2fc4006cc07001b305c006cc27001b30dc006cc49001b312c006cc3d001b30d4006cc25001b3054006cc03001b2fbc006c00d01cb2f0c072cbd901cb2f44072c579159d00365dd800d801a2ef201cc0eb0073039c01ccbdd00732f7c01ccbd100732f0c01cc0391779007e072801f81d2007e05c801f801e007e076801f815a007e075801f81ce007e070801f989a007e627801f9876007e61b801f984e007e60b801f980a007e603801f97f2007e5f8801f97ba007e5ef801f979e007e5e2801f803e03be5d38bac81db02b4076c0ef17e502b65f380ad815a2fa2072c0e901cb039461c40e9985603a60018c2c81cb02e4072c0e5185102e660d80b981723072072c00f01cb039460c400f81e6003e077800f9812003e605800f97f2003e5f9800f97ce003e0078be881cb0394074c0f31819039607480e581ca2fda074c0ed01d303a45f240ed81e203b60768bcc81e303d4078c0f1177103d67ce80f59f362e92079c0e501e703bc5fa40e581d203960728be281d303b4074c0e9179503b607880ed81da2eda078cf9b01e33e645d140ef81ca03be0758be081cb03a4072c0e5179103a607680e981d22ed2076cf9901db3e5c5d040eb81ca03ae0738bc681cb03a4072c0e5176503a67cb80e99f2a2e7a073c0e501cf03845d840e59f2a03967c98b9c81c33e4c070cf911735036e7a880db95ce3d32005c00b1c6903660058e3281af002c71840d5801638ba068ce2d00172b7471440098012002e5a8800a819b0024066cb4f0015001e0048007969a002a002c005000f2d2c00340c7800a031e5a48006818b0014062cb47000d030e00480c3964e002a001c00500072c7400340018002000e58d800281830004060cb19000502fe00080bf962e000a05cc00101732c5400140ad800202b6588800281570004055cb0d0005028e57480a395be2bea04fcae7013f2b7457c409b95be026e5748af681332b7404ccae715e902564ad800a8127255c005408d923e002a045c91b0015021e48b800a810b245400540839226002a040c911001501fe487800a80fb242c005407b9202002a03cc00b00f323f40044077801601de47d800880eb002c03ac8f9001101ce005807391ea0022038c00b00e323cc004406f9142001a036c899000d01ae436800680d321a4003405d90ca001a02dc861000d016642b800680af214c00340558bc6002a029c5e1001501462ef800a809f1774005404d8bb2002a025c5d7001501262ea800a808f14ec003403f8a6e001a01ec533000d00ee27e80028073133c00140378736002201ac399001100ce1c8800880630ddc004402b86d20022014c3630011009619b800480470cc40024021861a001200ec3090009006e18380048033001400cc2ff000d005e002801785fa001a00ac0ed0011004e0408004802301d4002400f80960002006c03b0001) (q (ReplayFast.packedGroup 6 0x7460d58aa8829324fc0a4c14915d5073e05680b6839b271c57241cb9c6e072e3eb8e38839339340e4ce4f03930aac0e4c2b715e106c60d88ae4838f15640e3c5670135071655281c596fe2aaa0dcc9c315c906de0dc81b6837f1d3456b41bd814a06f60578098825f25ec097c8431385048e09781238246027a0ddc1c30e4d06e613481b98f362b620dbc79f15ad032e03380ca835706ac0dbca0b15ad06d64e481b596ee27020d9cae5036706040d9c9c10367270c0d9c92102cf25a40514031908600c6424803185d22b8a00acacd002b00b400ac167002b0054018c031013d06c64e381b1970a270a09fc8b3027d06be51c81af92ca2a020d6c2eb15c506ae4fd81ab87be2baa069c0d315a106a65158aea834b25140d2c93d0343105457541998bee1ab20cbc24715b106564218ae283270a64174419195d6064649d8a2a831f032c568418d95ae0636371818d8f461d320c5c25d0317093c0c5c25f03172b640c5ca3d1551061e5728978830b0b14570418389360a2a0c0c98d03032614051414b8c22052a0aec15d15a5053656b814d829a1d3207acaeb01eb2adc07a417b82f63b520bec17b1dad05e60bc8f2282f73b3c0bdc0c71da105e678e8179819a3c7a02ec66500b9055e0ab8ee882e7055c775416b8ee22b620afc15f15a5059e1658ae082cb1e5c3e1415991520566457809a82af3b8c0abc0051dc9054e569815389ca054e2f78650829f278c56a4149871205264a28ad2827728c45754137916204de4c18a7880d72b54035c9d10e4501a603580698ace01a6034813795ae04de12e8aa680bb1974051405b945e016e5c88a2a80af093c02bc05700b72abc02dc9d100b72b5c02dc9f900b72b9402dc92f00b728dc02dc88d159d015e12b8057849e015e12a8057829e015e09d805780ae016e569805b80b6017649e8ae480b72b5c02dc9f900b72b4c02dc13700b72abc02dc05b00bb028c02eca3900bb2aa402ec98515c9016e557805b93a2016e56b805b93f2016e51b805b95a6016e30d805b80b601763a6805d8dce0176557805d90fa052202bcaaf00af274402bcad700af27e402bc15700af059402bca3b00af054c02bc0a300af015c02ec92b00bb0e1c02eca3700bb221c570405782ae015e0b280579476015e0a980578146015e112805795ae015e02b805d8dce01760ac805c82a32704572405d955e01764e8805d95ae01764fc805d8136017602d805d946e017603f805d810a01760a88aa280b72b5c02dc05d00b7016c0b3c74702cf022c551415995ae05660b28159947605660ab815982a605660518159955e05664e8815993f2056643e8159946e05664908ae481c7038c0acc5cb15a1015e557805793a2015e56b805793f2015e3a680578e96015e04580578c36015e3168057810a015e551805782c6015e51b805780d2015e304805782b2015e04d80578f1a015e02b872882a708940a9caaf02a727440a9cad702a727e40a9c13702a71b940a9c15302cf1d340b3c74b02cf01240b3c15902cf059c0b5c16302d705740b5cb0302d72b340b5c78d02d71ca40b5c54d159d059e1c48167870e059e51b816795c2059e02e81679102026a0b2c15702cb2abc0b2c9d102cb2b5c0b2c9f902cb2aa40b2c16502cf028c0b3c13702cf1b940b3c15302cf1d340b3c04902cf059c0b5c38902d70e1c0b5ca3702d7221c5704167844a059e0b1816782ba059e5818167959a059e3c681678e52059e2a68ace82cb263457241598ab22b3a0abcaaf02af2b5c0abc9f902af28e40abcaa902af2614572415195ae05463a681518e8e0546373815180d2026a09dcaaf02772b5c09dc9f90277054409dc19f027706a409dcae502771e3409dc979027704ec0abc15702b328e40acc9851551055e0ab8ad682a32abc0a8c9d102a32b5c0a8c9f902a32b4c0a8c13702a305640a8c15102cb028c0b2ca3702cb2b940b2c98d02cb1b840b2c9c102cb23745514159947205665548159930a2b920a7caaf029f27440a7cad7029f27e40a7c14f1461055e0a181578146055e35a81578dca055e027874c82ab230404d415395ae054e37281538c4a1d320a8c13702a324a4051414f911a2b3a0a6c1370297186c051414981360526460814994762a9a0a3cae5028f250c0a3c845137d051627786468287181c0a1c5f1014505064e88a80827f2b4409fc8b5027f22c409fc0cf027f019c571413b95ca04ee4c6813b9242271a09cc661027317c435a413795ae04de30881378dca1d3209ac845026b03c409ac32515c104ce2a6871c82572b5c095c219025704bc106412995d604a65188129971a28ba093cf8d1f3d00060008eae824b0004756412180023aaa060c0c11ad5047e0608d68823b03046b3411b8182359208cc0c11ac500360068cf4816b02d466f4117816a337208ac0b519b5044e05a8cd881cb039465c411181ca32da085c0e5196904260728cb2801f003c6534107801e329205ec0bd1911041605e8c86815702ac62e41038156316a077c0ef188103a60748c30817302e461040398072304205bc0b717fd02b60568bec803f007c5e040e181c22eba080c0e1175903fe7c88b9881fb0f5456b40fb841a2b5a07bc5f70e3903d64fc8a2c81e70a3c56d40f195c203c642180f1909203c657180f185320b12073c8b301cf1e4453c40c3947a) (ReplayFast.packedGroup 6 0x2c724420584763922101c203040909366c98dac83e7364c6d740c19a8603020bdcd4303e500360068d28822300346934105820a044205ec0bd02f500e601c8c6c84933dfc7c2415782ae3c0a123c1571df900e601c8c56815700e405541f59ed207d206dcf4b01b505e6786817882e73af40b942439d7605ca000cea3000109067508000824b3a7c092423f9d3a0492090ce9b024108f674c81208017389c005423b9c4a002a06cce2301b108e671080d881af387406b40d59c320352068ce1501a108166f78204836f37ac0db411f9bd2047a11bcde7023d04766f2811c846b378c08e411b9bbe046a101cdc7049108066e1824c83ff36fc12841fd9b7609820fdcdb704c503066ac80c083e7356c06041199aae04620f8cd55023103be6a980ee839f354407740e99a9e03a20becd4d01d102e66a480b8822f332408b4115998a0452089ccc102250446651811082f73284088410b993e042a084cc9d021502b664c8108815702ac0564103820602b200fc01f039d049e7c5812681b707c406dc0db03e505e60fd817983fa05e60bc817b9e2607fa0b9c1730471055e0ab820082e705f40b9415782f6055a0bec17d1dc105ee0bd8ede82fb08d40be417b840605ea11acec30475080e7608202840b090411a41b7848608f208fc247047d047612d82588237097c0db40c1818208da08cc11f04a503be08e825681d3046c13240b98232081201cc0ef007303a401cc03901710b1e4458ae0845308a4572412f825e2b920c1c18315b503c642280f0858b05244a442c380c6147a01fca3f007d06d60da8ae48497092c56c4245848a2b62160c9c915c90afe3b78ad882c7058c569416182c22b4a0adc15b15a50af63a38ad685771dcc56c42b98e422b5215bc74f15ad0ad63a48ad685671c9456a42b18e462b52002c00511490abe00489628007000c29f40dd818e21ba05fc0bf01b90a4e1498ada855b193c56942ab883a2baa154c41715d50a9e20d8aea80b7016c575428b85162b6a147c28f15b50a7e3248ad2853b194456942978c8e2b4a148c64b15a5033e0678ad0851b1c7c56a42878e3a2b52141c2ed15c50a061778ae2805f00bc5664027804e2b3213ecad904fb013c13ec0510ee509ee2748ace84ef126c13bcaeb04ef27d4516421195ca084655d8211937e084610889c284e3031442f426f849e09be56c8a3c84db2b94136c84504db25044df426b95a609ae0a5864e84cf2b04073401f803e2f52102c2051ae509961028d7484c7372c6e742619b96374212fcdf31bed096e6f98df8836f06dc7034259836e382212bc2051aed094e1028d7884a3372c6e9424d9b963752124cdcb1bad091e6f98dfa848737cc6fe42419be637fa11fc1b71c1508f60db8e0c8407080c765423b84063b32100c2011de508e61008ef483ff07fc78d41fd83fa3caa0fdc1fb1e6508de1028d7a846b06dc70741f583ea3dca007c00f19e107ce0f98f5883e307c47b0400d801a343a0a2c14515a508ce33682338cc2028a118caeb04632234518422f837a091a116c22915c908ae20c8aea82930524572422992f208a607f89be844f26fc57242238302075a110c08b0145087e56a821f8dce087e2a28726842f277c38e421595aa08560c082158412084e3728726812b025405142119266060207bcad501ef1e3407b41ed95aa07b637381ec807f06ac01fc47b155500f601e803f807e05aa107c843041f2b8c107c0610415083637187268417210c105c03104170a6457142098c0208262f68180840f097c103c7af15ad041e5758107844a041e1c3841282030894080cad50203274457540ff8db22b92076c8b101db2acc53e40e585a2039616b8af0805b2b34016c027005b2bfc01640e1828e2b8205bc65d0d6902d60598098815b31a4638400d801a003e05a800f801e02b605580ad81de02b607480ad817202b601c80ad816e02b605680e1803e03865ea80e197a2038607080e595a6039607280ed959a03b60218bce81cb003c072c0ab01cb03bc072c0e901cb02e4072c03901cb02dc072c0ad01cb007c072cbd501cb2f44072cacf01cb13a45e740e1801e038605580e181de038607480e18172038601c80e1816e038605680e1803e03865ea80e197a203865e780e189e22b3a007c00f01c302f4070cc6918e1003e00780e1999a038608880e1999603860768ca0803f007c070c0e101cb03fc072cb9701cb2e54072c10101cb2e9c072cb011751003e072800f801e041e082810798f6041e63c8107820e081e649820796463252102cae5040b35bc102c6d91ad906de10281b795b206de0db820795b6081e701820784ae3802102ce03040b1ea470041b79c0606de0db8e0084073b14101c0c51d8d0806100820395c6080e4588eee84030804101cad104073bbc101c3491dd90806777820191763bb20ffcf1503ff001c78b41fd9e4e07f657281fd82923c920fdcf2d03f7002479741f59ede07d651f8f6c83e73d4c0f9c14f1ea907c67ad81f19eba06aa0f7ce3703df1f2471c415d824605720f6c5450e4507ae3a58ad683d32b640f4c59303d31bb40b541e7851a2b6a0f2c6e903cb070c56b41e38e4e2b520f0c9e303c3115454041df84922b620eec585159d076e0dc81d996e627220ebcae503af24f40e641d599ee075630e8cf883a72b940e9c1490399))) (q (ReplayFast.packedGroup 6 0x2cc00ec2eb003b026400ec01d031d0cb6103828e86570e1c0ad40e381c62b3a007c00f1a490c7e0078d22815702ac18f41c383860a32194c60915a9038e2e980e381c62b6a04ac78101290bd617a8ad084472dbc1114319814e0c620c4c0ff031105760ae8ad2856b089415a431386262b52130cab504c1045e520811682ab0554569432383ca077a135c98504d50a46398829185222b4a190cac515c90b6e57589d083df0a6c0f7c1ef15c508c60a78231889608c651f8a8082af172456841418ba22b6a092c23115d501b60a0806d80da29e2090c0630243019c35640b5814e02d2027c125009f055c027ceb7009f08f4027c121009f076474040498092013e02786b4812b290c04a42bb95b20aee51e82ba82671814099408385b6020e051808394722a0203dc08300f701ec051431b916629f2180c19f05150bce03182f380ce0bce03082f38d5a0bce3058acc85072b44141c18f0507034c141c3430379047611a811d823a0a0e6ed828383f60a0e1598282822b045419042b39a5a0ace3338d2a82af3ae40abc1570567091c15942b792f22b9215acaeb056b086415acad7056b08c456742a58086056a14dc2a505370a6c56642b39e1205ca0c9ca3d05bd025656a8095812a028a0b0cd7d02c335fc0b0c16103271bbc56c40958286025637582b280d32b5c034c2b700d32dfc15a403d956600f6103803d84de00f6127803d80d200f656c803d8f0200f6178803d807a0562043c087012b0254552417b85e6026a08bc8ab022f201c002408d94fa023653c808d947202364ef808c81832124572400d801a0302087c00d02f5007e0c9801e8207064c08140ad821e02b2055c0ab022d07d60c981f482af0c6c0ab4113821e044a0b9c30102e5090e18d8242848f0c6c1234321821e33b218fc10f19dd003e0078d0a863b015c147414b8bee2b52046c207011b052c046c08d15ad0bb657282ed92f20bb2189c549056104a6575812990f204a65008128822327e4551410595d604160838105864e0c4a075ca4514f90036007800d82220036689800d9a22003600680eb99ee03ae5968cf88157064c055c0ab01d73254075cc9301d703ac08241d99d2207660ec8e9286373b6418dc31b063b2b8418ec2591db50c6e76c831b91163b6a180cf3706030c3479a400f801e043e18d810f959a043e180810f95a6043e672810f821e338a18dcce506371834671430199c60c062fe8ce483272b3c0c9cbd103272f3c0c9c193060313c4569400d9a120032082c1f502090a6e14d830186022b8218cc0b30633164c18cc099062f031c0ac423193f208c218acb41054d025e6288097812e314a0a9c14b02a50c4e1928098862338dc188c2a11c7108be1178ad88507095c05c4027959a009e14c8026835b06b4141cb3d0505011e15f8047808e0aea13bcae504ef126c13bcaeb04ef248413b430f95b20c3e02e82ba861b25f457240fb87b603ea185c51506171814356408d84de0236127808c854b38dc152c2a51c710c2656d830989320c2612e828e85ff093c147427d95aa09f617f8ad2844302740e2408d8442023613e808d8316023604680a283b7076c57241d99cfa07665a18e7a80f32b9403cc07903b326140ecc1d904210c1e051830783020c1e5038aa8860b02740434303930a0742180ce3706031f3c71c42dd95ca0b7605182dd83020b7649182c081871df406142d59cfa0b5673d82d585ba0b5616a8af0810f021c55242cf859e2b62043c087154d0bfe13582ff83c60bfe37282fa85fb236455542fb924a0bee49980a285f3021c0c642f783020bde5028aaa85eb0bac17ac1bd019d0bce06381bc85e31e0406142ef91b2071214ec0a3053b060414ec92503990a4614e829196e60a42176c1810399032e45a80cb9162032e45980cb81962b8a175c33d05d70d0404c422184fa0882174c60105d317b4051418983120ba603082e98c0a2b32173c0c701350b963c082e5947a2a02171cef705c7233c77c418980c606260c486ac85c309bc170c24f05c32a04170c78115b10b7e04e8aa685b725ac16dc97f01450b6631682d885af0b5c04d42d98c4a028a16bc09d05af27dc5534179852605e659d828a81b7036c0bc429b9c6e0a6e14d8e3882db34b40b6c16d1a550b4e116828a82bb2c0c0aec10d02b9064e5e7819380862f420b0cd7d02c307946bf413199f204c60988cf682ab056c0aacb2b02c102764628154812f027404bc09701310196571806580ca064a131c6b504c702dc13142d198f60b460588c788327064c57142238bf6088e2f58222853f052c14f42cf81460b3e37582cf8cba0aea09dc1a90277020409d42cd93062a12165caeb0597224c0c842c980aa1ad213dcf3f04f7265c79e426583022a92131c66501450986490826193ea28da12fc0411599010e021825f84f62b3212dc08904b7023c04c4259865209664478aea823738f472b40d1823603420fdcd9d03f502e605c8d8284af345c69842539a2e34da089cce919f902b66748d02807302b4089401f803e00e2081c01f020502ae00f80aa83eb007c0fa40bd91ae1482055c0ab017907d60558c828207040c0fa4039807231fa0fac039190905e60fa8f7a81b73d0c06d417382f23cea0abc17302ad090e1218f0080033a3c00042419d1e0902128ce631ced08ee7308e768017) (q (ReplayFast.packedGroup 6 0x260a180098be200261118009959a00260048175930a05d65848175808205d60ba81b2836b2b5416d41b395ca06ce0da81b395c206ce56681b38366082e0e9820b825e082e060820b82be082e571820b868a082e14c820b84160c161d1801484472b94111c3290447088c182c143060b1814182c985060b2b34182c1b5060b2b84182c041060b009c182cae3060b04bc182c843060b03fc182c2c1060b05240ad41d795ca25e20b3cacf02cf05040b3c88d02cf0c840b3c11f02cf09dc0b3cae502cf2b4c0b3c93d02cf1b4c0b3cad502cf075c0b3c5f702cf01440b34027959a009e0308026859f2b54167c5f7050d090651c81d9838a076646c8a7c80030904000c00103b307647444047859e011e023830486ab2b641aac1bb06ab1ad41a9c23303bd0a76572829d908a0a764988226816f1ad405bcae5016f02dc14ec66505390d4617d81cc869f2b941a7c1810361075e57281d795aa075e1a581d795a6075e2fb81d7927a075e0eb834f80a206020dac93b036b21140da415195ca0546422815082830504567434d840e0a4a19dca39067726140e2432389360c8e1908323830e0b920b4ca3f02d3111454040a9815205a60b4824a86432b0457242958f020a5651e8a8482eb03fc0ad411f823e2b520b7c16f02eb05d414ac1c901a10546491815084a7042408a417d852a00c208fc0d5159d03ae45480ea8237046c575411d813a0c82068c25301a305f4068c33b01a33684068c1fd01a3047c068c11d01a3035c0684321954a0c86551832194760bde504809a859b22d4478429b91620b3211ec23d05350a8e01c811284af010407840b58b3202d617380b48323064404d424d86462b62002c815000903563c680d482f703fc0bdc6db03cd03562a680d5959a035606a817b95c605ee030817b8a9205ee048817b82f609361a2824d81c6063a0bdc0e302f72b940bdc24d02f715340bdcacd02f703540bdcae302f701840bdc54902f7154c0bdc54502f702440bdc18f02f72b340bdc97902f701840bdc8b502f70d040bdca7d02f705ec069424d95822b920d0c65d03430bdc02e4197866e093200dc2a70037006c0d0418595c206161518185864e061201bc03715c903560cb8ae481a30acc068c0d501a33964068c32101a339bc068ce5501a33a2c06841939566064a068ce6b01a103a619d80e982fa03a607482579a8a095e0b68256809f3a2c027c001009d072e0e58ad6843b035c159415d95a6057610e815c86233144188c56b18a50ab606a832083f707ec63c424d8292089a0e5c09b0397071c0e5ca0903d506665758199927a09ea0b0c6d3033104561888114823b058408e4039862200e2005c1cb0015090e1568242840b072c102400d801a09360b0824c83e705840f9c00d03e50cee0b08d868643072c72040ab8156341a007c00f1a7d0c7e0b08d8a862b05846c742b38396390a154c1cb1c890a6e1568eb684570ab475c410d8156341201bcf47006d03e607c810d821a027a114c315045507ee63d81fb85a20cea0bdc0c302f728ec0bdc17b15b101fe07f807f80fe08a20cbc8b1032f210c0cbc553032f15140cbcac1032f02740cbc58111e1041e44481079122041e0838ae083231e840c8ca090551059e4ba81668237221c0c840d19e0a0346171804f855a013a05cc0ab01730c4405cc1610173072c05cc2ad0173341405ccd1f017334e405cc1cf0173362c05ccda5017307fc05cc1030173042405cc1150173340405ccd1b017334d405cc17d0173361c05ccda1017307f405cc11f0173035c05cce4301732b6405ccddb01730b4405cc2350173007c05cc0d5017300e405cce410173044c05cce5b0173095c05cce6f017302e4068ce8b01a307ec068c00101a3034408dc11b032f39ac027ce87009d029656c80a5814a065a0f7c781064107564bc81d59582043e3c8831a801b003c006c10f001b00340eac2b315b10036007800d821e003600681d582da3512007c0ab001f003c0eacd0503ab07540f7cad703df0c7c0f7c1311a21075605581d5801e075668281d5863e07560ea8d1282c3058456a41cb83de072e57081cb8536072e0e58ae2821f34f4087434b8c0e0d2e4eb8286815702ac188c0e31979042e081810b8212042e085831199260c46168801e8397072c188c31115990a4614881dc86931b8c1a4c77d05610d1e56a83478f1e0d1e2a48286828b05145724343948629f2109cad5042717b4109433b8b322b6219ccd45067305b469a4145844a0516567814595aa051656981459282051636981458bee0512156ceb3055b03047584051855a014602881e2866f0e1c19b40e181fe03861c380e0866f2b9419bc84515c10cae0d5832b82920cae51082a6864301f4190cb5f04c501f6358807d8d5a01f603e805c85ff03fc17fc6d505150ae617f8ada84bf0ac412fcb710571009e12f802684f72bac13dc32104d322340d4424984d2092656b87ae826704cc56a40db95a6036e020832a806f092401bc27b01b500ce5718033806600de01b81ac866b25d435a42a9954e0aa65c78aa0806b092c01ac035032d00fe01f82a88667089c03fc07f03710cc61ee8331864a0aa2043ca3d010f030c043c65d010f236c043403d838e00f601e8ad6865f22a4197ca3b14f9029e56c80a780ea029e521830e803b2b4400ec0a7003b) (ReplayFast.packedGroup 6 0x2e01d800b80ee002e03a800b80e2002e066800b931a002e1a7800b85da002e17d800b8372002e097800b95c2002e040800b8182002e571800b8662002e0c5800b80b6002e56c800b95aa002e00580238652008e3028023804e008e56680239612008e04480238082008e14c8023811e008e12d802381b6008e175802382be008e0de8023850a008e0ce8023834e008e1408023825a008e0168023804600d605d80e480170504005c00900172bac005c49b0017061c005c32100171264005cb390017065c005c14f00172b5c005cae5001700ec005c98d001701c4005c07700170bb4005c0810017062c005c1b90017016c005cad500171e34005cad900170d3c005cae100170cc4005c12f00172b8c005c0c100170334005c11f00171ad4005c1bb00170484005c0830017002c016cad9005b2b84016cacd005b0104016c299005b0614016c1bd005b08bc016c035005b28fc016c0f9005b043c016c02d05e9002e0a0800b8012002e575800b8936002e0c3800b8642002e56b800b95ca002e24c800b8076002e4c6800b80e2002e03b800b85da002e040800b8372002e02d800b95aa002e3c6800b869e002e733800b80ea002e03d800b9c9e002e6d9800b9bb6002e6a2800b8262002e086800b85f6002e689800b9a3e002e007800b83e2002e18a800b83e6002e101800b9b2e002e6d4800b8402002e0db800b8016032611d80c9959e032619780c993c203260d980c995b2032616880c983ea032609380c99eca03267ba80c9806e032618580c9992a032608480c9822a032668080c99a36032669d80c9839e032618f80c99b4a03260ff80c9846e032606c80c98552032672e80c99ce6032600080c98192034601c80d18226034606880f78ba23842064c2d1019331a400f40839b2e020e56780838282020e004808395d6020e24d8083830e020e19080838932020e56b808395ca020e01d8083931a020e038808380ee020e17680838102020e0c580838372020e02d808395aa020e3c68083865e020e4f080838366020e097808395c6020e03a808380f6020e7278083869e020e733808395c2020e17d80838512020e70880828077053c01dcad70077050401dc00900772bac01dc18700770c8401dc19700772b9401dc49b00772ce401dc11f00772b5401dc78d0077277c01dc03b01932b64064c07d019302f4064c12f019306c4064cae301932b84064c331019300fc064c329019317dc064c6050193050c064c02701932b34064ca3901932c24064c0890193023c064c0db0193043c05fc28505e900fe004803f95d600fe0a0803f967200fe0c3803f864200fe0d8803f95c200fe198803f837200fe56c803f849e00fe24d803f8f1a00fe08f803f8d6a00fe0dd803f86aa00fe119803f947e00fe125803f94fa00fe0de803f91b200fe193803e817b261405ec143017b046c0f1407d8f1a01f60c3807d864201f608f807d85da01f62f8807d8d6a01f602a81e28077277c01dc78d00772b9401dca3d007707bc01dc07d0077017401dc2630077043c01dc0ed007717dc01dc143007717c401dc98500770abc01dc34f00770bb401dc1b9007700ec05ec2c5017b211c05ec2c3017b02f44a640bb83ee02fa041cdb301073514041cad7010704c4041c10d0107344c041cd1f0107003c041c1f101070c54041c1f30107376c041c20301070814041c23b010736a4041c201010706dc041c23901070aa4041ce5d010739cc041c00101070504041cad901070b44041c00901072bac041c18701070c84041c1970107049c041cf6501071264041c49b01073dd4041c03701072b94041c285010731a4041c10b0107007c041c11501073404041cd1b010734ec041c1cf01070c7c041cda5010707fc041c0d10107044c041c03901073254041c1d501070c2c041c0c9010702ec041ca3f01072b34041c02701070914041c17702b9016e51e805b85fa0bc2004c11f00130c84004c1410013002402dc49b00b703dc02dc05b01072b3c041c88d01072b94041c261010727e4041ca37010724bc041cad50107097c041c78d01071b94041405b81ee016e567805b911a016e572805b84c2016e0a0805b8012016e0c3805b8936016e190805b81ee016e56b805b85c2016e572805b9672016e02d812581fe049636a812581c60a4a02dc14100b7002402dc18700b7126c02dc32100b703dc02dcad700b70b8402dc11f00b503de4e88ad4801305d4004c00901ef2b5c07bcacf01ef0c84092400982ea002656780098642002608f8009801203de56a80f78f1a03de07b813b850e04ee099813b959a04ee572813b95a604ee194813b81fe04ee165813b95c204ee020813b82aa04ee0a4813b911a06a202dcad500b71e3402dc34b03ad00265678009911a00260ba800980b600261908009827600260a080098012082e15b820b85c2082e08f820b95ca082e497820b95aa075e19081d785ca075e3c681d782d2075e04181d78be20d520dac0c5036731440d9cc5303670c440d9c55b013505d64e88ad4801300240bac78d15a9059e35a816784c60d4a08dc9af02370b240c0400982ce0026567800982820026446800995ca00261908009823e002656a800984ee00261a5800983ae00260da8009859e002608d800980b6002615a8009850e0026099800995c200260a480098652)))) (q (q (ReplayFast.packedGroup 6 0x1b4c004c18700130c84004cad500131e34004c9df00130024005cad70017002c015c149005709ac0e94009830e0026003800995a600263c6800995ca002636980098d6a002608f8009801200ae02a81e28013061c004c3210013001c004cad300131e34004cae500131b4c004c0b700130bb4004c18100130524004c925007d001e0a080078012001e575800795ca001e24d8007830e001e59c80078642001e003802b81fe00ae369802b95aa00ae3c6802b805600ce5408033947200ce0198035865200d630280358c0e00d62f88035959a00d606d803595c200d642282dc80672b54019c78d006700ac019c11f050d00ae0a0802b801200ae575802b893600ae0c3802b864200ae56a802b8f1a00ae197802b95ca00ae003802b8daa00ae369802b81fe00ae59c802b959e00ae08f802b93c200ae4ef802b805600ce19480338c0a00ce2f88033959a00ce0c0803381b600ce5708033911200ce4228033858200ce0a4803382b600ce021803381c600ce0ee8033807a0a4a015c00900572bac015cad500570504015c49b0057277c015c9e10057061c015c32100571264015c78d00570cbc015cae50057001c015c6d5005703fc015cb3900572b3c015c11f005700ac019c1e30067087c019c6e50067026c019c09d00670604019ca0900672a8c019c0e3069900c66ed803195b200c60858031822a00c605580319a3e00c6007803183e200c618a803183e600c61018031840a00c673380319a0200c668d80319a7600c60e78031863e00c66d58031840200c60db8031847200c6154803184a200c66d2803183fe00c611b803181ae00c615980319cbe00c67398031800200c61688031803e00c6570803185c600c67828031807200c605c8031822600c6696803182de34aa015c007005703fc015c14100570024015caeb00572ce4015c02b00632b64018cae500631b54018cad70063093c018c0e3052500ae56a802b8f1a00ae08f802b841a00ae0a0802b801200ae575802b95ca00ae003802b893600ae0c3802b864200ae24c802b95aa00ae36a802b81fe00ae59c802b95ae00ae178802b947a00ae4ef802b93c200ae3c6802b81c600ae46d802b852600ae103802b849e00ae043802b954a00ae4c28046800f0504003c009000f2bac003cae5000f126c003c187000f0c84003c00700572b54015c78d005729e4015c02b0063181c018c5f100630604018c8e7037100ae3c6802b823e0a1a014cb6903b9008e546802396d223c2003c00700472df456a40078282001e004800795d6001e24d8007830e001e19080078932001e1978007959e001e003802395aa008e4f08023838e008e4ef8023832e008e57280239672008e00580238652008e38180238bee008e30280238be2008e5668023869e008e0c0802395c2008e0dc8023825e008e0ec80238082008e06d80238182008e5718023947e008e51c8023947a008e09a8023830a008e0af802384ea008e0518023845e008e316802383f201a2005c14100170024005caeb0017126c005c18700170c84005c32f00172b3c005c9e10017071c005c9df0017002c011c077004701d4011ca0700470bb4011c07b0047087c011c09b00470274011c87501b9002e0a0800b8012002e575800b830e002e24d800b8642002e197800b959e002e4f0800b838e002e4ef800b829e002e572800b823e002e00580238372008e11380bc80170504005c00900172bac005cae500171264005c49b0017061c005c3210017008c005c6e50017060400540238282008e004802395d6008e0c380238d6a008e02e80238932008e24d80238642008e0118029807e00a60ec802980d200a651c80298092028a011cae5004726b403e400b8482028a003c141000f0024003caeb000f061c003c321000f065c003cae5000f126c003c11f000f002c003cad5000f1e34003ca81000f28e4003c007004700ec011c3f9004700d4011cae10047008c014c6050053050c014cacd00532634014c041005303c40dc40238012008e5758023800e008e01d802387d2008e00580238282008e24d80238642008e56a80238f1a008e09b802395c6008e0c3802394f2008e45a802382d2008e191802395b2008e56b802385c2008e5728023823e008e0e180238d6a008e090802382ce008e0ef80238256008e0bb802382e2008e4c68023813e008e0dc80238056008e0148030800f002c003c141000f0024003caeb000f126c003c321000f2b54003c78d000f04dc003cae3000f061c003ca79000f22d4003c169000f0c8c003cad9000f2b5c003c2e1000f2b94003cb39000f047c003c0070047181c011c29d00470cd4011c2f30047070c011cae10047077c011c033004705c4011403b864200ee004803b828200ee575803b967200ee0c3803b832e00ee56b803b801600ee191803b893600ee56c803b95aa00ee3c6803b826e00ee571803b81ce00ee08f803b806a00ee570803b866200ee01d805b8652016e2fb805b8c0a016e013805b959a016e584805b8112016e047805b817e036a01dc11f0077002c01dcad500771e34143403595ca00b6422802d869e00b60d8802d844e00b62f8802d82360a32011cad70047048c011c0fb013d002e56b800b8282002e004800b95d6002e0c3800b8642002e0cb800b95ca002e24c800b8936002e59c800b829e) (q (ReplayFast.packedGroup 6 0x1604380058202001656980058bee0016043800593a2001657580058436001656b800581f6001656780058212001610f8005800a004e4bb80138202004e569801381c6004e044801393be004e4f080139086004e009802f94ca00be017804582f6011613e80458126076a017cad7005f03ec017c207005f0234017ca3b005f0af417b4013800a004e4218013821a004e0438013959e004e08480138b92004e4e8801395d6004e10d801395ae004e07d801380b6004e56c8013843e004e080801395a6004e0ee801389ca004e5668013821e004e4bb8013805e004e07180138112004e4f0801394fa004e04f8013818e004e04d801380260116058804580de011616680ce80270434009c08700272b3c009c1090027043c009c0fb00270404009cad300270774009c4e500272b34009c005002725dc009c013005f018c017c05f02c1004e07d8013800a004e4bb80138112004e53e8013821a004e0438013959e004e08480138b92004e4e8801395d6004e10d801395ae004e02d801395b2004e080801395a6004e087801383ba004e2728013959a004e0718013813e004e3698013810e004e4f0801381f6004e567801393a2004e57580138436004e56b8013843e004e06380138136004e084801393be004e080801384fa004e08b809c800b03ec002c087000b0404002cad3000b2b3c002c109000b2744002caeb000b086c002cad7000b043c002c10d000b0774002c4e5000b2b34002c0e3000b0224002c145000b2b84002c9df000b2784002cae3000b0184002c299000b004c002c5c9000b063c002c0cf000b023c002c02f000b016c002c21f000b2b64002c6d3000b06f4002c0b1000b09f4002c0c7000b2594002c09b000b2904002c079000b0304002c8e1000b0014140402f810e00be080802f8bee2b4a009c08700272b3c009c10100272b4c009c10d00270424009c1dd00271394009cacd00272744009caeb00270514009cae100272b8c009c2990027043c009c0610027038c009c04500270cf4009c5c90027042c009c32500270bac009c25b002700bc009c01301a5042e043810b8202042e569810b95c6042e2fb810b821e042e1a2810b8682042e043810b959e042e080810b95a6042e084810b8112042e4e8810b95d6042e10d810b95ae042e4ef810b93c2042e07d810b80b6042e0f1810b843e042e374810b8da6042e13e810b8216044e4b2811394fa044e51f81139482044e173822e821f2b3c087c5c915a10226044810f91662b42044c087011329bc044c8b501130434044c9d101132bac044c21b01132b5c044c9e101132b3c044c10901130404044cad3011303ec044c8b3011322a4044c8b10113071c044cae301130774044c0e30113239c044c4e501132b34044c0610113043c044c05b0113087c044cad901130564044c18f0113031c044c0890227023c17a410f8c7a043e3208226821b2da4567410b810e042e4e8810b95d6042e10d810b95ae042e07d810b959e042e084810b80b6042e56c810b92ca042e4ef810b8202042e569810b829e042e041810b8556042e10a81d282132b5405fc549017d021e043810995aa0426112810995a6042656781098bee03f656a80fd81f603f61a380fd817e0a1a078cad501e303ec078c06b01e30c4c05fc0d515a1021e567808781c6021e0788087810e02fe56980bf965e02fe56880bf95aa02fe2a480bf95d602fe2e380be810f2bac043cabd010f24f404340f181c603c657580f181f603c656a80f181aa03c607880fd95a60b3a078cb2f01e102de10c80b795ae02de05b8ace8047008c0ed409f8506027e047809f84b6027e0de809f867e033a01acad3006b139401ac035013d019657180658752019207dc78d15a9010e02180fb829203ee322815a81f31b5457240099cba002672a80099ce6002207bcad501ef180410b40bb829e02ea078cad501e3034405f40ef95ca03be4ba829c81cf1744567403380662b62022c4e5008b011456640e5829e0a1a04bcc69012f2b3c04bc1f5012f025c072c10301cb07ec0da40a595b202960e080a481bb06ac06ec6ed01bb1b8c06ec0fd0325036e4c6815081b31b9c06bc32903c500ce37580338dda00ca05bc129016d03462e88ace819b060408e40c983ca2b6205fcadb017f274405fc28b017f079c05fc057017f2cdc05fcad9017f0d2456b40bd8dc60ac205dc8b50177115c53c40b9940202de373809a813f2b4c04fc153013d02ce55882e4815b2b6c056cab105c100de01b80ad8642049a007cd39001d02ae3c0826281530c6415f40a7807a029e15380a7828e2b8204bc1f5012f040c04bcc7b012f31e404bc0b3012d027e569809f85f60a7a043c26915d5020e12a80838492020e51c830280fb09641634077848605ca007c00f00ed01ee0558d1e807300e4056407782320c5203ac0ef063d01ce0e7831e80e3269c08d4035806a2b4a02dc20d15a901561988aea809f01cc0534047861a0782014c029159d00fe0548ad8807b08a4575403b95a600ee444803b90fe00ee570803b838e00ee1c3803b854a00a201ac933006b180c14b4033813a0992015c23f0455002e11c82a8801339ac0274007823e001e003800995a60026004800b95aa002e3c6800b8bee0a1a004c00700132b4c004c14b0013053c004cae50013001c004cad30013) (ReplayFast.packedGroup 6 0x27e56a809f93a2027e575809f8436027e145809f829e027e042809592f22b92049c02715c901f6025828e80b7039c14740578dde0322027cad5009f02fc143404b84ba012e12a80298052012e56a804b95ae012e56c804b8dc6012e3bd804b959e012e05f81e2805f03fc017c19f005f09b45694027804e00be0688ada80532b54014cae5005300a4017c02f00970c84025c00700971a34025c6a300970ccc025c1b90097050c4c2402f95ca00be560802f81c600be572802f81a200be56d802f800a00be014802f95aa00be56b802f95b200be371802f81e600be017804b85a6012e02d804b809e050a017c797065900a6572802995b200a656b8029805200be56d802f971200be07c802e8053038c014cae500532b54014c029009701f4025c84500972b84025c04b00af027c5754043868a0652014cae500532e24014c043005300a402bcad500af025402bc0a700af2b4c02bc22500af02a402bc0ff00af2b3c02bc057012717441474057840e015e303805796e2015e56c805795ae015e371805795ca015e4bc8057839a015e02b80938286024e049830e8153039c14540a78bee2b5204fc5f7013f181404fcad3013f2b3404fc38704ad0256575809583522742040c08115c9023e07d80ba811b22cc044402f805e2b52045c0fb1501022607d8a78810f03ec53e408581fe029a040cabb01b501e6446810680df03ec14d406d8b2602d2035c0fb01ed013e07d804e80cf03ec15d406383122b52030c5f715a9011e07d804680bf03ec542405981f608c2025c88d159d010e56b804395ca010e021804b9356012e025805989360166575802680970c84025cad500972b64025c6e3009703ec025c02700972bac025c49900971e84025c2bb009728f4025c9850097012c02cca8100b3277c18340438642010e014804395b2010e56b804395ca010e56a804380860166013805992f2016657580598932016651e805985de030a021c3210087126c021c49700872bac021c7a1008703d4021c8dd022100a656c802995ae00a6572802995aa00a64dd8029936a00a64de802980be00a601780298052010e5698043927a010e492804385d2010e57580438932010e24d804381f6010e1a1804391b20cea017cadb005f1ddc0b2402995ae00a6014802f967200be575802e80530ca4014c0070053067c014cacf00532b54014c11f0053010c014c02700532bac014c49b005303ec014c0eb005300a402cca3d00b3030c02cc1c700b30164540405f81c6017e073805f95b6017e572805f800a017e56c805f95aa017e3bd805f95aa017e56d805f95ae017e56c805f8dc6017e147805f80b6017e103805f8286013a02dc08500b702040c6405781160be2017c0d1005f2b6c013c027005f22cc017cad5005f2744017c02f00af001402bc0e300af01ac02bcad900af25e402bcabd0529009e071802795aa009e4e88027805e009e0028027957a009e013805781f6015e4bc8057950a015e035805795b228f2013cad5004f2744013c02f004f0014013cabd004f009c02bc0e300af22c402bcae300af2b4402bc06700af22a402bc8af00af22d402bcad500af274402bc0fb00af01ac02bc05700b7032c02dcad900b72b5c02dc0910179009e56a802793a2009e0178027800a009e013805b81c60bfa013c0e3004f03ec013cabd004f2b44013cad5004f2744013c8b5004f22c4013cae3004f25e4013c8a9004f22bc013c02f004f0014013c06b004f2b64013c02700b71ab402dc60500b72b3402dc06100b7015c02dcad700b72b3c02dc6e301e1015e035805781a2015e56a805781f6015e1478057819e015e103805784de015e12e805a804f018c013cad1004f2b54013c9d1004f00bc013c005004f01ac013cad9004f03ec013c8b5004f22c4013cae3004f25e4013c057004f0344013c05f004f24bc013c921004f24ec013cae1004f02ac013c05d004f0254013c329004f1814013c02700db2b34036c28f00db033c036c08f00db081c054406b81a201ae18e8ad480bf22a402fc8af00bf2b5402fc9d100bf00bc02fc00500bf034402fcabd00bf03ec02fcacf00bf035402fc06b00bf223402fca3700bf02e402fcad700bf017c036c2b915b1017e56a805f8dda017e04d89f680af2b4402bcad500af2b4c02bc2cf00af0354567402f805e015e56880578b922b3a026cad9009b04e4026c143009b070c0ef4045850e011602682b0805f2af4017c0fb005f2b54017c007005f0114017c02f00af081c02bc27900af015c02fcad900bf28f402fc05f00db25e4542405f95b2017e51e805f81f6017e457805f9152017e09f805b83d20b5a022c499008b011402dc199159d011659d8045892e011624c8045800e011608f804581a2011656a8045957a011607d804595a601160cf804592f20116036804594f20116457804581c601161498045816e0ac2017c007005f0344017cabd005f00bc022cad3008b067c022c2b5008b038c149402f823e00be56a802f957a00be07d802f805e011624d8045835e01165678045911a0116130804585d20a1a017c93d005f09ec567401384fe001656a800595820016043800593a2001657580058436001656b8005959e001608480058202001607d8005821a00160028013802600be0f1802f8afa0a42009c08700270404009c5f715a5))) (q (q (ReplayFast.packedGroup 6 0x3e03a800f849e003e04f800f80e6003e56c800f80ce003e04d800f940a0172001c0e3000703ec001c0d100072b6c001cad500072744001caeb000700f4001c49900070254001c49b00070034001c3210007021c001c00700070024001cad30007067c001c32f00072b94001cb390007047c001c9df00072784001c293000704fc001c207000701d4001c00f0007000c567400f807a003e003800f81a2003e56d800f8012003e569800f833e003e56a800f93a2003e575800f9672003e149800f801a003e190800f812a003e24c800f8936003e07d800f865e003e572800f93c2003e127800f813e003e56c800f813a0642001c1c7000700a4001c1cb000701a4001c0b10007000c007c053001f0604007c8db0389003601e800d800e0036068800d95b60036004800d95a600360cf800d8642003604a800d95aa00364e8800d95d6003624d800d81f60036197800d9672003608f800d93be00364f0800d94c2003651c800d959e0036006800f838e003e007801f803e00ae071802b852600ae103802b80ea00ae034802b81ae00ae0f5802b85b200ae544802b82c600ae19b88f0803f21d400fc03b003f036404d400f807a003e068800f95b6003e56a800f93a2003e575800f800e003e51e800f95b2003e004800f95a6003e0cf800f9672003e127800f81c60a4a006c0d1001b2b6c006cad5001b2744006caeb001b00f4006ca3d001b2b64006c007001b0024006cad3001b067c006cb39001b2b5c006c24f001b038c149400995aa00264e8800995d60026068800995b6002601e8009800e002659c8009823e0026190800993be00260a78009812a002607d800980c2002607f800984ea00260178009833e002657080098012003651f800d94c2003651c800d947a0036567800d80460036005800d95ae003607f800d95ca003656a800d801a003e0c0800f8412003e4d68050801b0294006cae5001b210c006cae3001b018c006cad9001b03fc006cad5001b074c006c1cd001b0154006c925001b0bac006c2e9001b078c006c1bb001b0934006c22f001b05fc0be400b95ca002e10a800b84260d42004c0d100132b6c004c03d00132b54004c9d100132bac004cae500131264004c11f00130c84004c9df00132784004c0fb00130024005cad70017002c006c5f703c5002e373800b842a0882004cad500132784004c9df00130344004cadb00132744004caeb001300f4004c49900132b94004c0a30013029c004cdb30013365c004c0570013126c004c095001303ec004c32100130c6c004cc95001303b4004ce9300132b8c004c00700130184004c2850013021c004c13f0013067c004cd11001300bc004ce6700132b84004c19b0013068c004c275001303fc004c32f00133d94004cf75001300dc004c2e300133c14004ce1100132b3c004cc690013025c004c1b30013094c004c00100131bac004c8e70421000603d8001801a000656c80019bb6000601f800185a200060b680018142000610180018392000600f80019a7200060078001840a000611d8001807200066d480019a36000610080019a6a00060388001836e00066d28001801600060ff80019cba000611b80019ce6000610e80018002002672c80099cde00267458009801200ae0158077855a01de03b80a9846a02a678480a983fa02a612380a99b4202a611e80a981d202a674280a9854602a616a80a999f202a609e8cf6814f1b9c053c6e5014f1cbc02440a381f6028e08f80a383c6028e2fb8ad480c32b54030c9d100c32bac030c0d100c32b6c030c03d00c32ce4030c0e300c30a4c030c06100eb2b5403acae500eb028c03acad700eb1b9403ac6e700e9028e06880a395b6028e10380a395aa028e4e880a395d6028e01e80a395ca028e24c80a38642028e4ef80a393c2028e12780a384de00ca030c0fb00c3047c030c06103c5027e068809f95b6027e103809f95aa027e4e8809f95d6027e01e809f800e027e24d809f8642027e04a809f81f6027e127809f84de027e0f4809f827e021a03acad500eb277c03ac9e100eb034403acadb00eb081c03ac04b009101ce55982de80e301cc038c33900e900f6068803d95b600f6572803d800a00f601e807181fe01c6071828a807b038c01e40499582033201ecae5007b2b0401ecad5007b274401ec14f007b034401ecadb007b001401ec071007b2b8401ec03d009306ac024c09f009300a4024c9df00930254024c0fb00930a3c024c2070093012c024c08300930124051c181014706e4051c8e11545012656d8049851e01261038049807a01260d5804995ae012656a80498dca01260a6804995a601261808049809206fa038c0d100e32b6c038cae500e30014038c09f00e300a4038cad500e32744038caeb00e3277c038c14f00e30254038c0fb00e32b04038c84500e3038c038c28b00e30a3c038c2d300e303fc038c08500e300bc038c20700e3020c038c32b00e3248c038c1b100e3028c038c14300e301c4053c049037d027e56a809f93a2027e575809f81a2027e56d809f8436027e04f80a781c60c2204fcab3013f038c04fc0d1013f2b6c04fcad5013f274404fcaeb013f086c04fc9df013f278404fc2b9013f0a3c04fcad9013f081c04fc26f013f027c053c1d1014f0374053c067014f1974053c18115c9027e068809f95b6) (ReplayFast.packedGroup 6 0x3e133800f8112003e09b800f95c6003e031800f819e003e0c7800f8022003e057800f8042003e04c800f83da0c5a006c005001b2b4c006c0d1001b2b6c006c093001b2bac006c225001b0004006c007001b0034007c0e300b50036000800d95aa0036005800d8006003607d800d82660036566800d81fa0036303800d8652003605f800d808a00360f6800d800a0036569800d81260036003800d81a2003656d800d95d60036112800d812a0036572800d95820036070800d854e003603c800d80120036014800d81fe0036103800d80960036041800d809200360a1800d915e0036138800d869e00360c0800d80fe0036044800d95c20036097800d81820036021800d841e0036020800d85420036571800d873a00361d1800d82be0036031801480130014004cad300130344004cadb0013024c004caeb00132b54004c00b00130894004c0010013001c004c003001303ec004c009001b2b64006c0e30571002e56b800b800a002e569800b81a2002e56d800b95ca002e049800b95d6002e112800b8002002e003800b8006002e560800b80160036571800d80de0036137800d81c6016a005c09500170014005cad300170344005cadb0017024c005cae500172b04005cd97001703fc005cad5001702fc005c0010017001c005c003001703ec005c0630017002c006c017001b0064006c341001b0034007c105001f2b84007c29d0059003656b800d800a0036569800d81260036575800d81a2003656d800d844a003604a800d95ca0036560800d81c20036000800d800e003600d800d87aa0036062800d826200366d9800d834e003607f800d9eca0036689800d95aa003605f800d9a8a0036001800d9c22003607d800d80b200361dd800d804200367ba800d84ce0036170800d81660036197800d835e00360c7800d806e003664a800d8366003606f800d98d20036018800d853a0036422800d8102003602682dc801703ec005c0950017018c005c00500172b4c005c0d100172b6c005cae500172b04005cad7001703fc005c09300172bac005c22500170004005c0070017000c005cad50017002c006c207001b012c006c26f001b09cc006c0ad001b093c006c05f001b01bc006c345001b2b64006c8af001b22cc006c18f001b033c006c011001b07a4006c06d001b0564006c09d001b01cc006c2bf001b031c006c1a1001b06ac006c099001b03bc006c085001b0094006cae1001b011c0d6400b800a002e569800b81a2002e56d800b8126002e575800b844a002e000800b800e002e071805a801302fc004c6e30561001656a80058bee001607d80058006013a000c0e300030344000cadb00030014000c19f00032b4c000cacf000331a4000c00d00030024000cf05000303fc000c09500032b94000cac1000309b4000ce6700032b84000c02700033d94000caeb0003004c000cd110003066c000c1a30003000c000ce11000303ec000c00f00033dd4000c08900030234000c8af000322a4000c8b1000304fc000cc95000306cc000cae300033a4c000c01d0003016c000c499000300dc000c2e3000328f4000c00b00032b5c000cdb30003040c000c25300032b54000cd9700030ac4000c0570001002e004800b81a2002e56d800b800a002e572800b812a002e560800b9472002e0cf800b95a6002e006800b81fe002e07d800a803b034400ecadb003b001400ec19f003b2b4c00ec00d003b002400ecae5003b2b0400ec0ff003b025400ec0fb003b09bc00eca39003b2b5c005c00b00d5003e567800f8012003e002800f81fe003e04a800f81a2003e56d800f833e003e569800f95ca003e560800f84da003e570800f804e003e575800f8026003e24d800f94d6003e147800f84de003e51c800f95ae003e01a800f8046003e566800f8182003e421800f80860192006cad5001b02fc5674009800a002604a800995ca002656080098006002602f800980120036473822c8013038c004c0d100132b6c004c00500132b94004c19f00132b4c004c933001303ec004c09500132b04004c0030013017c004c8b100132b8c004c063001322cc004c8af0013009c004caeb0013022c004c49b001303fc004c26d00132b84004c01300132b54004c07d001304fc004c28f0013081c004c009001b0c94006c327001b0074006c1bd001b00cc0b5400981a2002656d8009800a00265728009804e00265758009800600265608009812a00260458009893600260098009851e0026103800980be002606580098122002603e8009833e0026569800992660026457800995aa002607d8009834a00260d5800983a20026158800980e600263788180800b038c002c0d1000b000c002c095000b024c002caeb000b0014004c009001b060c006c321001b22bc044400581a2001656d8005967200160028ae480130344004cadb0013000c004c09500132b54004c0fb001305e4004c29300130c84004c11f0013081c004c09300132bac004c18300132b94004c08b00132b3c004c26f00132b5c004c287001307b4004c0450013181c0244003812a000e068800395b6000e56a800381f6000e4e8800393c2000e4ef800395d6000e01e80038642000e00380039672000e24c80038936000e19780038012000e5698003833e000e00680038006003e56b800f81c6003e149800f840e)) (q (ReplayFast.packedGroup 2 0x2b54001cae5000703fc001c0bf0007000c004c095001303ec004cac100130034004c08f00130024005c0e500171154005c045001704cc005c60700172b34005c34f00170604005cae10017083c0dc400981c6002604a800995ca00265608009801a002604780098012002e014800b8016003e001800f81f6) (ReplayFast.packedGroup 1 0x159e00060ab8001959e00060008003800e000e068800395b6000e002800395a6000e049800395d6000e112800380060026071828a8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0xa000000200000000010020020000000000010001000000001010000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa000000200000000010020020000000000010001000000001010000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0xa000000200000000010020020000000000010001000000001010000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 52, 60, 96, 112, 161, 173, 184, 225, 253, 255] 0xa000000200000000010020020000000000010001000000001010000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

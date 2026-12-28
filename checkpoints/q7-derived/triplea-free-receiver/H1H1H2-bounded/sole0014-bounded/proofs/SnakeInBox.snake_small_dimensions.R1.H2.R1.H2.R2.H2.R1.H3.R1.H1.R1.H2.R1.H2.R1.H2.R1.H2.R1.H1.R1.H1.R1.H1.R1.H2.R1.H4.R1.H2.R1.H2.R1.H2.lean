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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de05b83098b3a2b42007c303001f003c65d4303995a0c0e1438cae801f003c181c30106070044181cca9060732ac181cc9306073254181c30306133114184cc6306130c14184cc8b060f31e4183cb2318f50c166348c7486073254181cc93060730ec181cb1f1879004618080118022312a180c30106070bfc61a430186020c0e1418c2486030bf4180c3011829003e17d800e85fb0bec17ec2fd18050bee17d830384fe2fba17dc2fb0607007c181c2f906072f64181cbdb06072f3c181cbd106072f04181cbad06072e9c181cb071751003e007830385fa0c0e180830380220c0e17f830385060c0e648830398d20c0e63a8303991e0c0e63d830398f20c0e6018303982a0c0e6128303986a0c0e625830398c60c0e6228303988e0c0e61d8303987a0c0e619830398460c0e609830398020c0e5fc830397f60c0e05e83038b3e2b42008c01106070bfc61b401180220c0e1418c2680230c04008c011182d0c0617e83018606301a17ec2fd060309fc5f842fd85f60bf61808bde85f7007c17dc2fd1785007e5dd801f84fa2ef2007c00f003f31a463b400f803e003e181800f8022003e17f800f8506003e13f800f85fa003e632800f98ce003e628800f98a6003e17d800f97e2003e603800f982e003e613800f986e003e624800f9896003e61e800f986a003e612800f982a003e601800f97de003e007830597860c165ec830597a20c162bc8ace801f2eec007c00f17790bee18082fb85fa0bee5ee82fb97be0bee5e882fb97860bee0518bbc803f0bec00fc2ff003f0a0c00fc011003f0c0c00fc27f003f0c0400fc2fd003f0be400fcc4d003f313c00fcc3b003f30dc00fcc27003f305c00fcc05003f301c00fcbf9003f2fc400fcbdd003f2f7c00fcbcf003f2f1400fc01f060b2e9c5d6430384fe0c0e1828bf284ff2f9c13fc27f17d10bee17f82fb85f630e217fcc2b05ff000c61642fb85060bee17d8c288507306c141c28318390bee00882fb85f63062008c30900230c14008cc090023302c008cbf900232fcc008cbe7002300445f442fb85f60bfe1848c0c85f70bfc17dc2fb17ed0bfe18182ff85fe2f92181c30706070c0c5e6430786160c1e1838bb886173e74185cf9b17490c2617d8309860a2fd217dc2ff05f70bec5f142ff86060bfe17f8bca86070c1c181c303176d0c1e7cd83079f322e8a182c2fb060b0c045f042fb85fe0bee17d8bc885ff0c0c17fc2ff17690c0e7cc83039f2e2e82180c2fb06030bf45e342fb85fe0bee17d8bb285ff3e5c17fcf95173d0bf617d82fd85f22ec217dcf9505f73e4c5ce42f99f260be67c88b9a85e70bcc7a842f59e9e0bce5738f4c8017002c71a42f1801638ca173c00b1c610b960058e2e85af002c71642d39c56002e56e8e2880130024005cb5100150b4600482d1969e002a003c009000f2d340054005800a001e5a58006857f001415fcb49000d0ab600282ad968e001a151c00905472c9c0054003800a000e58e800680030004001cb1b00050a7e000829f9632000a143c001050f2c5c001428380020a0e58a800284ff000413fcb11000509f6000827d961a000a13dcae904f72b7c57d427795ce09de56e8af884e32b7c138cae915ed09be56e826f95ce2bd2136c95f001509ae4ae800a84cf256c005426392ae002a130c955001509064a7800a847f247c00542379236002a119c919001508c648b800a8437245400542079226002a101c91100150806487800a83ff242c00541fd9212002a0fbc907001507c6482800a83af240c00541c99202002a0e3c00b038f23f400441c58016071647d80088383002c0e0c8f9001106fe00581bf91ee00220d7c00b035f23d400441a38016068e47980088337227c00341999136001a0cbc86d000d06564358006832721a4003418f90ca001a0c3c861000d060e42e80068303216c003417f90b2001a0bdc857000d05e6429800682d3001c0b4c84f0009059e0038167909600120acc8370005055e41a800282ab20c4001414b905e000a0a4c6bf0005050e35e8002827b1aec00141358bce002a099c5e5001504ae2f1800a824b178400541218bbe002a086c5dd001504162ed800a8207176400541018bae002a07cc5d5001503d62de800281e714f400340f18a76001a077c539000d03b629b800681d714d400340e98a66001a073c531000d0396297800681bb14b400340db8a4e000a06cc5030005035e2808002818713f400140c189f6000a05dc4f7000502b626c80028157135c00140a3899e000a04fc4cd000502261cd8008810f0e640044085872e0022041c391001102061c7800880ff0e34004407d86ee002203dc375001101e61b5800880ef0d9c004407586c20022039c35f001101c6004807186ba002a037c00900df0d64005406d801201b61ab800a80d70ce40024069866e001202bc33500090156197800480a70c8c002405186420012027c31f0009013618b800480970c5400240498626001201ec309000900ee002803b860a001a01cc00500730c0c0034037800a00de1808006806b001401ac2ff000d00ce1798000806303bc004402f81d60022016c0e9001100ae073800880530394004402581ae0002011c0830009008603e8004803b01cc002401b80e2000200cc06f0001005602980008023012c000400f80760002006c0390001) (ReplayFast.packedGroup 6 0x5e60c38178831f1b845724187955e061e4e8818795ae061e4fc818795ca061e4978187946e061e4468ace82f3095c0bcc24f02f309540bcc3e502f306a40bcc179030f2b4c0c3c187031f24f4572418795ae061e4fc818795a6061e1cc8187955e061e0c3818f84f6063e51c818f9552063e4c28ae4830f2abc0c3c9d1030f2b5c0c3c9f9030f28dc0c3cad3030f186c0c3c187031f1d340c7c6e7031f2abc0c7c87d07ad05e6557817993a205e656b817993f205e61ff8179880a05e651d8179880e05e613d817982f2063e495818f870e063e51b818f910e2b820bcc3ff02f310140bcca3b02f3101c0bcc27b02f308940bccad702f305e40c7c6e7031f100c0c743eb93822b920c7caaf031f27440c7cad7031f27e40c7c271031f061c0c7ca37031f08040c7c21b031f0fac551418795ae061e0c78187830e10463a38411846e2a8a201cad708071014201ca3b08070ffc201c407080709ec201caaf08072744201c9f9080721f4201ca370807248457240e381c6100e2e58ad082f32abc0bcc9d102f32b5c0bcc9f902f31d340bcc74b02f308dc0bcc61b02f318b40bcc21b02f32a8c0bcc16302f328dc0bcc19302f318240bcc40302f309c40bcc78d02f305e43944407844a101e557840793a2101e56b840793f2101e1cc84078dca101e1f684078e9a101e3a5840781f2101e2018407880e10460b1841182ba10465818411959a10463c684118e5210462a68ace880f0e24203c387080f28dc203cae1080f063c203c88104e110161ff8405955e10164e8840595ae10164fc840595521016202840784f6101e1cc84078dca101e1f684078e9a101e07c8407880e10461c48411870e104651b8411910e2b82203c225080f058c203c15d080f2c0c203cacd080f1e34203c729080f15345674405931a2b92201c559159d0ffe55783ff95ae0ffe4fc83ff94720ffe55483ff930a2b921f5cad707d71d341f5c74707d71b9c1f5c19304e106a655781a995ae06a64fc81a987d606a60cf81a983520ffe57283ff8f1a0ffe4bc83ff873e0ffe1ff84039472100e4c28aa887ff0ffc56b43eb955e0fae4e883eb95ae0fae4fc83eb95a60fae1cc83eb88060fae1f5840584f6101651b840595ca10164c684058dc210164e0840591ba2a8a201ca3908072aa4201c98515c90f9655783e593a20f9656b83e593f20f961f28a3087ff0edc1ffc27b07ff1ad41ffc6e507ff04343a643fd918209c21f6cad707db1b941f6c6250e990fae1cc83eb925209ea1f2c88d159d0f8e1cc83e18c3609ea1ebc27107af23041eaca3b154d0f3e32f83cf8cd209ea1e3cae5078f250c1e3c845137d0efe27786468773146c57143b78c0e0ede2f8827a876b0ef41dac3c515010ebe2fd83af8bd609ea1d6cad9075b29141d6c5990ee10eae56883ab916a0eae45883ab819e0eae0338ae2874b0b4413b439f95ca0e7e4c6839f9242271a1cdc661073717c435a439995ae0e6630883998dca1d321cbcad7072f08641cbc12f04190e56575839594620e565c68a2e859f0b3c57043939f1e3e7a1c8cf8d1f3d00060008eae871f0004756438d80023aaa1c5c0011d510c161828d6a86ef0c146b44375860a359a1b9c3051ac90dc61828d6286df0c146b0400f801e33d205bc0b719bd0dae05b8cdc86d302dc66d4367816e33621b2c0b719ad0c0e1818cb886c70c0c65b4361860632d21afc30319650d761818cb080230044653435b80223292180c30119110d661808c8685fb0bf462e435785fa316a188c31118810d561888c3e85ff0bfc618435185fe30ba141c28318410d3e1418c1e85f70bec608430986122ffa1a6c30917f909fe13f8bec869709fc5f5401f803e2f021a3c01f177d0be617c8bae86730be45d643379f222e6219acae9141d0cce57489e886632b7c40c432f95be1f82009cadd00250cb63e18ada8657083456b4323849e08320b2c16515a50c86575831f93f228b218ec28f15b50c6e309831b8c3e09ea18ccae10633210c18cc84906332b8c18cc29905890c5e45983178f2229e218acae5062b210c18ac97b137d0c4e4e8831393a6079a186ca3d14f90006752800180023a9a182cd5d060b0a7c6af401186020046646801180220c12180c2fd06030c041864011860200460088c6285fb0c4417ec2fd18850c0617e83018602311a188cc3b062330f4048c09106232b44188c54b159d02460488311959a0c462a88ace861b317c186cc6918e50bf617e830d85fe30ca17ec2fd061b0a0c61142fd85f60bf617e8c1285f70c2417dc2fb18010c265fc830997f6018e03183098a3a2b42031c06306131464566400f816e003e0078ce0816f334c05bc2a319a9003e008800f8602003e634800f801e02de63a80b798c202de63180b798a602de62280b7987a02de2bb8ace801f0c0c007c00f016f0bec05bc2fd016f0a0c05bc301016f0bfc05bcccf016f31a405bccd1016f32e405bc30b016f329405bcc8b016f02dc184cc010613304c184c309061b308c186cc33188d0c2e65e830b99260c2e5928c9486130bec184c2fd06130a0c184c2ff061332f4184cc8b06133234184cc79061331ec184cc730613317c184c0b706133004184cc130613308c184cc330613310c184cc3b061330f4184c0b50613166c56840b798f602de63c80b7997a02de5fc80b797f6)) (q (ReplayFast.packedGroup 6 0x10c5e7430380220c0e17e830386220c0e17f830385060c0e17d830386120c0e13f8303803e0c0e5ea830397a20c0e567830389d22f3a17cc01105f30bf417cc31105f30bfc17cc28305f30bec17cc30905f309fc17cc01f05f32f5417ccbd105f32f3c17cc4f1159d004600882f986020be66348c708023004417ccccd05f30d8c17ccccb05f30c2c650401f803e0be617c8303866e0c0e5cb8303972a0c0e19c8303974e0c0e5808ba880230c0c008c01106b70d641adcc7b06b731e41adc35b0b7b324c2decb23192916ee57285bb9ade16ee36c8d6c897716ec25dcad9097712ec2decadb0b7b380c2dec2571c0116ee70185bb8f52380225dce03097712ec70045b99d8a16e61568ec686930d242dccae30b7322c477743498b720d2656883499dde0d261a48eec8b733bbc2dcc8bb1dd916c678a85b1800e3c5a2d6cf270b5b2b942d6c3891e4916ae79685ab80123cba2d4cf6f0b5328fc7b645a59ea616962d285a995d616a61e28f548b4b3d4c2d2cf5513a5168e7ad85a39eba0f7a2cfc1e70b3f2ca40f2459d842a16760d881e68b37035c57945958a8609c22c7c0d70b1f02ac57945838c562bca2bace370aeb1f2471c403b9c9a00ee727803b8fda00ee3f48af2807317dc3234035807600d601c8035806a13f22b9c74b15ad15c656c85718b2615c63768422851b0a3456d456f800a09c20e1c6e90387070c56b456d95d615b610e856d87b6105a124c24915b1158e011826e8aab16145674505959a141626585058b0a1416075850485670acc5784137824e04de09b82768aa313e42a5cb73139114f60da826e8a772b9429dc93d0a3914e662885398ad2314a29bccf70a6f187467c45358c322bca299cae50a670e2428e453195e614c630c853189c21942260c4c1159914be048852f811a14be567852f959a14b62b0852d89be1612295c2550a57093c295c2570a572b5c294c9f91551149e1ef8aa88a4b24f45694523843e148e56985238442148e49e8aea8a430b1c290cb05059d0e2649f838987122baa157c2a7055f0abc578451f84fe0c2228ec9c715c913fe56884ff80be13fa096c1b1025b0854096451981fe146610a81e8856f38dc15bc7d71c710aae72682ab9c9e0aae15582b7856e2bc224ac49515c9090e568824395b2090e269824389fa090e21682428a2706c4289c21503d513f656884fd89a613f613784fd8116034227bc4fd09ed144656c851183761446052824a8a172b44285c4710a17033c285c09309a5141e2ac85058ace09c2281c9f91559140603084ff811a11c20d2c1b9034b03dc0f24197834a065e0cb8ada89fb2b8c27ecb61105513ee55284fb96fe2aaa27cc9c315c913de4138ae289eb11c4279c08d159913ae56884eb811613ae05380d0897b2dac3e144bb897a12ea26dc79909b71e7426dcad909b706c456b44d98e9a2b5a26bc3cd09af10040d444d595a6135627784d5928e191a269c0a509a702bc13744d195d6134644684d193f628c2267c97b099f210c4e144cd825e13360918276899306c40f444bf900612fe4068af2897b09a425ec79b15b112ee3cf8ad68197019c06544b995d612e655a84b993ee28d2096c0ff03d504a6094812d825a2bc225bcacd096f132c25bcb5d09850f7e1ef84b794162b5a25ac9c9096b2ddc4e044b395a212ce03080cc89632b94258c45f09632704258c9c309632484258c96904f51276421849d90920ba61748ae2892b271c24acb8513850eae45983aa827f04fc13b44939472124e4b28a8089230bac571448f94662baa1efc9fb07bf0f7c57540d381a62b42246ca2b15d5082e1058ad6882b1054575448b8bee1ab2244c24715b112164218ae2822b2b4c08ac111022b0454242cacd09071394323448185320ba223fc02d04ed11f643d847d90e209c223dcaeb08f724ec515447181962b42236c5f508db1bac394446995ae11a637184698f461d32233c25d08cf093c233c25f08cf2b64233ca3d155111965728978858b0b14570446189360a2a22fc98d08bf261413d420984122b5a22ec99d08bb267c13d43e18c220f8222dc51b08b3260c3564455892e112612a828e888f19943b9444392762b920aec15d15a50f8e56b83e387c61d3220fc93d083f107c569444195d6110655a8320863f2bac18fcab7063d10f6569843d8c2a10f6365864e886310c4769442f885e3c8221cc4311da910d62188ed6886710bc79144319d9e10c615f8ed0885f3c74217c2d11e3d0f5e33283d684cb0974132cad704cb0974132c25504cb0994217cad9085f1b8c3a54405880a3b9a214c4051dd1109e2028eea884b2744212c9d303c50db6003836c88471dc456c420f841e2b5a1ddc2ad07770eec18742618d5a098635b826184c20f5a166c2cd15c1057e0af8ad285970b2c57042c985922b82210c7970f85107e49e841f927e057a20ec395083b28ac20ec203083b24bc13d41398c3a04e609c8ad6882322a4208c8af04e1101e10b8407836207aa202cee3080b0014772440395a6100e27284038bde19420b5c16b15b10e261c48403928a2b4a1ffca3115d50f9645883e5930629e20d0c8c704e1065e0d081978dba2b4a0c9c1970327159c0c9c19307cb2b5c1f2c25d154d0f5e32e827a835328bc0d4cb911455066e55b819b911a28c20c3caa3030f066c5544179849e) (q (ReplayFast.packedGroup 6 0x320205bc2fd016d0d5e1ab80b685f70bec635443598de0bee17d8c5488670bec62c401f803e147a1c8cf89072110c67c58390866f2e5419b442f972e0cda179c2f30c810bd617a85a285e70bcc32f42f585ea1692214c4290ce5109e21385aa885310a433e4427884e16b2214c4290865109e213842e88533c4c34044279e2216c2202c4270d090dde202868886930ddc1a44427886a109a202c43108510dde1bb8404886b10d4770443188623b7a1bbc3771db910d62dc8434886312ec21c437786ee10c22dccec30d1512ee760869086ef3afc2dc42d39c260b4a1bac69d0cdd0dce350869886e31a9434d436f8d861afa1b2c6c509750d7635e835d9bba1b021aacdb50d8d0c16182867086a30ddc35c434f86ea1aea1a6c3730db90d2e1b886e0868f16ec1a3cd4706dd0c4665f836485ff325c1ae428385060c4217dc2fb06a90a0e14182fe85f70d1c1a8428385f60a0a1a3c34f068f303c1a3c34d068f2f4c1a54337868e0cde19b8baa8e6f222c57043939f0e0e4e1c987379f061cde7bf873787221cde7c5873796ae3e22282c505159d08361bd820c8c6b182c31a46218c422b9220ec41d15d518f631e8ad289eb146c27a460f8a92183a12bc25504ad045607f811489af0e2426b44cf899e2b92230c46115b51cd62e88ada8337066c5754319908a0c62399c3891291027e04f8ad28b1f05242c744b5896a2b9225ec4bd15b5115622a8ada8677001419d424b84962b62122c24515b11b263ba8ad8853f0a7c364473193922b92397c76d15b11cb63b78ad8858f0b1c570441388262baa0b1c16315a505860b08ad282b7056c569472b8e8e2b5a393ca2d15d51c9651a8aea8e471dcc56c47218e9e2b5a38fc74d15ad1c763a48ad68bd300244b1453f854617a2001c0030a7d137615f886e84fb09f426e471590522b8a388c82b15c51c363fe8ae08e17001c48644c389862b32149c29315b5193e3278ad2882f105c575441b88362baa0d4c1a915d50a2e1458ada851f0a3c56d46498c922b4a328c65115a5191e3238ad28c97192c56944cb89962b32263c4c71599033e0678ad08c9b193456940d181a22b42176c2ed15c50c3e156830e85df0bbc571433587be0cd2066c0cd15a1009e0138acc8e0f1fe457046e98fee2b82133c2670dd11be60db86f98df22b5a381cad90e070434381c1210ee51c0653e8701951a23c230fc19f0c3d1bfe2748ace891f24bc24746fd931e2bca37dc82515c51bd642289ca8157126c055caeb015727d4516409f813e02ae055864c8bc32b942f0cabb0bc326fc2f0c5e1138511fe156885e87df093c1f7cad91479083656b820d870208361f7820d88fe0832379c9930de7265457946f195ca1bc642286f1928226fa374c2370bc90de616883788dcb2b0418b401f803e2f522ddc5bb1ae11b862dd8d728dbb16ec6ba46d99b96373a365cdcb1ba11b1e6e58dcc8d8b37cc6fb46c39be637e2360cdf31be912ee25d8e068d7f12ec70446bd897638122dcc5b91d910d261a48ef08b6316c478c45ad8b5a3ca22d5c5ab1e6116962d28f568b47168c7af45a98b523dc235dc5bb1aed1ae62dd8d788d6f372c6e946ab9b963752354cdcb1bad1a966f98dfa8d4337cc6fe469d9be637fa34dc4bb1c151a6625d8e0c8d2316e4765468b8b723b32344c3491de51a161a48ef48d0316c478d467d8b5a3caa339c5ab1e6519c62dd8d7a8cdf12ec70746698b523dca008c01119e1197e2d28f588c83168c7b0400f801e343a1dfc3bf15a518fe336863f8cc209ea31ec37d0c7b04bc0b1463781ee18de084827687672bac1d9c88d14610ec61d883b3876609da31ac7cd0c6b25d44864633894e18ce2508af2848f134c1234631879a18c61de8a2a8c5f1884572462b8126079a20cc41915d50e261c48ae48c532b4c314c6490c5303e4323462192f218862e189be8a4b2b94292c1970a4b067c292c525137d187e569861f832e187e572861f927a191a30ec9bf15c9185e35686178d62185e08085e289eb2b4427ac06309eb145c27a460f8122183e2a3860f8baa078a304c45f0a7517fe2728acc8beb13b42fac4e115e5179e11b827a86470c8c56b429184260a46127829084af093c12bc2570bcf2b5c2f3c9f9154d1796086827a8bc7099c13d45e19266117a2efc875082111e623c85df8b96149a073c0e70845177607485dd81da108a2edcad70bb71bdc2edc5590e9517662fc85d98a2a1ab2160c2c115c5175e2418ad28b13210c2c4cae30b1301842c442eb811609ba160c2ed05830b041754021804209ba2c4c8430b1312742c4c29915c5161e2c385898b1209c22e6c1b90b9917560888acc8b9b03ec0f444c5898a2b322e5c25f0b971ebc56b45c795d6171e11285c7870e104a2e1c6d915c917062fe85c18bee078a2dfc8b10b7f2acc53e45bd8a1216f635885bd8d5a16f630583ce86171394185c4e906172b4c185c0ff061516165a084eb878e2b821adcacf06b716141adc09106b7038c1adcb6708e10ce632e86b48617067c0ad430995a20c26275830981a20c0e059826e85f306c417cc1bd05f32b5c17cc9f904ff0f843a640b798d231c2007c00f002302dc008c01104ff0bf413fc31104ff0bfc13fc28304ff0bec13fc30904ff09fc17cc01f05f32f5417ccbd105f30be4181cad306070c0c185cacd0617) (ReplayFast.packedGroup 6 0x141c3dac2710f6b1bdc390436d852e0db2012c323004b082c012c00d004b009457841f795d607de35681f784c207de49b81f783ee1232187c295061d1ece10984c88a431484570479b8c8e1e6e314879a80930b2c024c0490589014e69680538c7e34aa00ecad7003b085400ec42d003b06c400ec4c9003b07ac00ec3c9003b0f2c00ec4cd003b083c00ec32b003b0074029c05304dd1206021848189ca05721fecbcf07fb010c5e842b399f20ace0988cf682c3056c0b0cb2b02c104fe15482b2813b23141fe4097813a025e04b826e827304e409f406595c6019603284808e9b1ad43a6c3390e991ec656987b195d61ec649487b18e4e1ec611f864e8a1b14343d8c3cf0d651e8e63d87a3816231e215ace4f056b0ad4726448189022b8a3cfc029027d07960f181e5966207923cec5f90f3b17f43cecacd0f3b02340f2479b83fe117a3cac5f30f2b182c22f46098bf618262f586088207040c3cac0f90e3d1d4e3a9851c8ce719cc5664793927611023c7c1210e551e2e566878b898a1e2e5b084ca8f0f27e42b9478587c219223c1c21509911dfe3e3876e8eeb03443bac23b0b3d1dce27a86ac836706cc0f5477195a21dc6045877181a21dc6011859e8edf02443b7c08d098116562a785948edb1b6c569476b8c66117a1dfcad3077f25041df471589821c5638a876b89861dae26f876b81b22bca3b4c96704f5117679f845d88ba3cf23b0c0630ec3019c3b0c05f0ec1116628b84588ecb09ec3b2c6eb0ecb19743914763891a1d8e10183fe8ec313043b0c7c715c51d7e09586b48ebb014c1074759870a1d661bf82768eaf3cfc3abc9971e791d560928755894e1d56099875589421d5631987558de60a7a3a9cb8707d51d4622f8aa48e9f099c26c467395c219ce449867395c219ce3e38673927619ce27386728e9b199413d474b842a07b237fce5f0dff396c37fc73b0dfd15962b28af28e9324843a4c9f5146d1bfe73986ff9cde1bfe74486ff9d0a1bfe35f86ff8d7a1bfe75c86ff9d6e1bfe39e86ff8d8e1bfe7848428843b2b4c10ec4cd043b08740b146e988be2aa235cc041159919ce42086e88087010c339c6ff159919be194866f911e2baa32fce691d0519067348e7e8c6b38f472842d385a6395a1aece3d1cad0b961ae82e485f70d7417d45ab9b3a19ca1aacd9d06a90d2e1a58d82868f0d1c6c1436786ce34c22d2cd171a61168e68b8d3686cb33a467e431199d2340a148c29106210bfe17f831085af1ae4169c2d305af0b5c1b2c3650a3f19bc28fc65f0a3f19041a5c34b081316ac1b3c5a506bf0d7c2d1420d881208321afc51f06bf0a441b342fd926218d2148c2fd06bd0a0e1488ada803f007c1414357803e0d5a05bc01f016d1d1600f87448d73007c35c42d3803e0b4a16bc01f05ad0d9600f83648cdf007c337465f803e197a320c01f0c810d2e00f834a8b57007c2d545a5803e16922d1c01f0b45147e00f851e86cf007c1b3435f803e0d7a219c01f086510d600f843485fb007c17e474791ae1f9a21dc9a512950d4e4d2881a802f0d4c00b411d88760472180ca53142102de05b83008e8b02dc641435786ae1d12219c43318fd10d621a8c7e85070a0c63f47458506321217ec28305f91b0e3618f7c8cd319a47bd46cb8d863dea179cf4305e510a62148f3a880b1014365473d880a3c02000ce8f00011b0674786c08e773a3436047399cc639da370ce611ced1ade7318e788017002c72446918d6e39221bac69106e91a8634886a08d171a2c35046dd9b2636b22ddcd931b5d0c166a183048977350c2dd400f801e34a21b1c00f1a4d0d661ac836286030c0425d4433886631b2141c28318d910d614184348db33dfc7c24337974e0cda217cba7085d1b165d4842e884f109c79c437786ee1b12365c3771e051b1e1bb8efc86930d2477d46c586923bfa141c28318ad02de14180b688670a0c21946699ed619a2361cf690cd116a67b385a885e73d2c17942f59e920bd2214cf0d0851101675e840480033a8c00046c19d4200021c7ce9f071d1afe74e838e871b3a6c1c646bd9d320e321c5ce9707151aee74a838a8d731ae472942d385a638fa35cc2d31c75002e713800a8d6f389400542f19c460bc2355ce2105e10b9e70f82e68d53387417342e59c360b92352ce1905c90b5e35282d685f7385416b42d385f60b4a352c2fb1c2d0dd66f883748d4337bc1ba43739bda0dca34ecdeb06e50dc66f483708d37379c1b8436f9bca0dba34ccde306dd0d9634c836486bb377c1b242fb85f60d7234cc2fb1bc11a466e486a88d17371c35446899b8a1aaa342cdc30d551a066e086b68cfb36fc35b46739b7a1b2a338cdbb0d9519be33786d886ab36dc36c42fb85f60d52337cdb905f70bec6cd465f9b3e0bee17d8d808c830bec6c243059ab20c122ddcd5b06090d466ab83508b7335541a8434f9aa60d3a2d8cd51069d0d366a7834c8b5b35341a6434b8b5a0d2a1a3cd4906950bee17d83468b5b352c17dc2fb1a5d16ae69982fb85f634522d2cd1905f70bec67d45a399fe0bee17d8ce68a3f0bec675436b99920daa1b4ccc506d10d9e28f8366862333041b342fb85f60c4228fc2fb19850d8e6518362897732841b14361993e0d8221ccc9d06c10d7e21c835e85ff32641af42fb85f60bfa21ccc9b05f70bec63e42fd85f6)))) (q (q (ReplayFast.packedGroup 6 0x23d63f188f58bfa23d2123c24715b123de1f78ad691eb2b34479c06111d51d0e3a188f390360caa254cb7914fd025604a84a9813609ba1c2c42f070b12a419b436d82120db61c2836c81d7132c075c4c101d703ac479c181013923be2d2834691db02340f145d580ce175627285d58baa23ae27788eb95c223ae27288eb959a23ae04688e491d3014416348e589e223962728491959a124614c802685db1244176cb3d05d9238e1098ad691bf281c13d47dd98f61f762c98c7881e70f5c078c72d01e303c439140ef81de03ce07984228f771eec3ee48d78df2235e37181ea81572b94055c49b01572bac055c9210155234e4698ad891ab019c0c848d387ae1c8a468c6fd0e3d23364be8ae4836703dc0d948cb92fe232e13088cb8be61fea0dbc1b711971c240f348c787d2231e0e6832a917f0d1457148bd8dee15ca45dc8cd15e522e654a88f0916f0f6c19548a795d6229e4ff8726914b1454452c6050d5921c630588718be621d21c1c38310e101ee03d827691471bc4451c6d315c903f60dc80fd81fa07aa42ccad310b3216432748978bde117a3dcc17704ed0b6e72f82db9ce60b6e36082db90120b6e78282db9cb60b6e44b82db9cde0b6e73e82db9cf60b6e74582db85b61ee635f87b984ee1ee675c87b9856a1ee23f5c93711451cf672f873d9ce61cf6744873d8d7e1cf6360873d9d721cf639e87eb8dfe1fae21487eb9c821fae78487eb8d4a1fae36387eb8d321fae75b87eb8ce21fae35e87eb9b421fae74287eb9b0e1fae73787eb8b5a1fae72c87eb9a6a1fae72787eb9c9a1fae3f580528e070fbc381c24f0e05225e7828896914727e4451c9cd146d1d563aa88a38f5618ca450c2c5113f0a6c385489b874e226a29fc0c10a7d2276727889d967e3932152ce37054b0a9471c489995b6226624c889984ba0a3a44ac24f051d21b66be886d8df235fa3dcce550f731cf43dcce6b0f7310a43dcce870f71162e63d858b8b1631e23efc6990fbf34d43efc7df0ce120be67c882f903633da3efc7df1b411c0e41787038e0621b6233886d847e09ea15cc809057321b415ccf050573397c15cce7305731b0415cc89905730ae444ace7d112b225473d489b8702226e1e0889b82260db244ccf05113321b444bc8090dfd225616d82768aa31544572488f9cfa223e5a18e7a8a972b942a5c1c70a9726142a5c54b0bc1221613d888588be22165038aa8910702741184881896e220609986ae90fb041c0f147c795c61f1e28b87c690ef261429347cf9c6e1f3e3e78e3890eb2b9443ac27b10eb117c43ac9230e611df6498877d8f9a1c2a164c2c705932cf4164401380260cda186c77d061911f604e847d88fa23c2439ce7d10e739ec439c2dd10e70b54578487186fa09da437c0ff03c521b6759886d90923ac2435ca3909f508c61188aa48ecb1d9456c423184622a9a434c8d91555219e1ee820a90cb2494432c93304f5218e118846890c3117c430ca0515550ac672782b18562393242fc2bf09a52176031885d916a16da42dc6d315c91c3e387885b8e3229e242ccb630ca117663c885d890af1e0418648559caa39aa429c8d909f50c3e1e1830e895f10bc257c4af066d21463c088518f22214656c884f89a620fa426c807109b1ab42dbc5b708e1212e54688f0908311c4420cb2301a9008e069802388e2008e011833c907f034c41fcb1301a120ee2f7883b8c0620e613d883988be20e6492851c906f2b4c41bc651106f191c41bc93307c120d6328883596e6192a419c45f0a3920c617b82ce8fd322d43f4c8b10fd322cc3f4c0cb15c50cf619e87e9868209ba12fc3ef04bf097c3f4482f8e06179a415c97715c920a630088298bda09ea413ce7d104f0b6c73d4825800a09ba411c97915c9208653c882197022a0a40fcd8b1b491f1e57187c7907e1f1a40dc31b1037002409c4819900e206603088198c0a2b3240ac2bf04e1204616886369003042c400c10710032004356480d954620364d888f085fb001c17e47cb8f9611fa405c781101728f454048099dee20264678ef881030204177480780c6201e0c486ac900b099c359480387de200e12788039502200e3c08ad89003145456647fd813a2a9a3fdc96b0ff725fc13d472593ea1c923f8cad90fe31e043f8c9f70fe327d43f8c4110fe30f5c3f8c5930e591bf631687f089572b4c255c3e10fc50b6673e82d985b239ea252c4ab094b129437ec49f0dfb1bf413d47f9947209ea3f7c7ef04e11fde67c87f7826e33da15cce5b057339bc15cce8b05731afc15cceb905731cf415cc42905733c2415cc6c705733adc15cc6bd05733a1415cce87057339f415cce7b057339ac15cc2d90573395415cc26f0573393c15cc2b91c991fc6312827a8f8f1f1c37d47ef813a1fbe4fb8aa68fdb06dc3f6c1b10e5d1fa60db87e98362108a1d8cf3f07630ec479e47e7950e2a0a3f2c8430a491f8e56987e38c9e1f8e5ad86488fc30a6c26247df8b5a361a3eec5cb05251f5e17986ca8fa307a43e8c17d04911efe57187bf9d261efe3df87c99c6e1f2614d8e3882db34b40b6c16d1a551b7e57286df8dbe1f26423861c8f8718bc14545358c2a14d23dfce410f7f1afc3dfce5b0f7f3ae43dfce6f0f7f1cf43dfce850f7f10a43dcc6bd0f733c243dcceb70d8d1ede56887b789a603423dacad70f6b) (q (ReplayFast.packedGroup 6 0x174456d49918b922b3a3e3cae30f8f22c43e3498f8c7e1aca482c90515d5262e6be898b837a35fa427c84f15a1192e3258ad287eb0f7c1fac3f507fd26264e9898993a207a23bfc08d0efd261e7328987913a18d24c0cad71303141c38e477f959a1dfe273877e92ff018c4bfc0670d59043e087897f842a07a2440ceb708091dfe046877f959a1dfe28b877e8f1f2b5c3c7c9f90f1f1e3c396476180c61d8656687618ec222024becad112fb02344bec06108e1039e06e80e6833308c40cccaa703330f5c0ccc9f703310c0e053830292df0b4431f496d871e25b6202896d9d6e25a635e8969871a25a64478e808f631ec43a648ab95ae22ae45589698ece245a085c1070217042c4b4c0ff12d3116456640f981f225a608686b492c7141c39048ab91560d8a4b0c57712c315f4265495f82e20e923c3c5070e551cb63c38ad683331cb40ccc0f10331257656c895d947a1c8a4adcacd12b72b844adc2cf12b70b1c4adc29b12b713a426045018a022b424acc1c712b306fc4accad712b327e44acc6fd09b1255e5668957820e255e03089578082255e14c8957811a009a4aac7fb12ab09ec4aaca3915011e763ce895595a62556087878286532bac194c22306530ca4209495395d6254e1118858860f0f141834951840e25460e4827a929f346c4a7cd1d129f34444a7c2b306c925360ff894d81f209ea4a5c8b314f9252610f8949833e0a2a4a3c88d159d2516031894580ce251603089458d5a25163058acc92872b444a1c4711287034c4a1c34309a5216620988598096106a2f2cad30bcb13bc2f2c5e510b124764bc8ae483f70f7c0fdc1fb0e39025e04b820a874b014c1d2c765074923be34c88ef86de23be6ed88ef86aa23be40f88ee90db3c1c213c4271e810da61b4891c903f34b440fc6671a5510a634e842986e610a66ed84298cfa10a6436881e880b3ae4202c40508531b1c214464b8c92192e5b7864a927f25e4572493995d624e610c893995ae24e64828ace865f2b84197cae3065f0a6c19747c9820e23b2152c2a50f931f245664377880a0dde1bb84299e1210a249bccf9126f1bf467b47fd947a1ff249ac34508c51d9669687659a561d96333876582ee2b6230acad70c2b1c8430acb7f0e39177655985dd8b9617761f785dd849e17760c985dd95b217763c085dd90ae17762ee84108bc708c42f1c5e31549111e3c684478b96111e1f78447849e111e3b28447888e2b6225fc615097f186425fc4bf07c1217e42f8270925b04e467b45e58c8e179635a85e592721796496814984da17920a1c1430293052435a48f78b9623de49588f7915223de20888f78a0e23de47b8192925729f4495ca79125728e4495c9df0e05063e146818f851e063e0c7892b965e191a2b7c55b0add249e56c89278dc60eb238bc3c50e2f0ef453c45fd812217f62fe87178e2e078a2b7c56b0adf15bc04b491f908a2b92445c84915c91f3e04887cf8bfa1f3e38b81ea8f7f1cfc393440187121006200848c8907120c569473d947a2a9a37fc9790dff2af437fc45f0dff2734405451f822223b216dc88b05b71f3c16d44f18f9e13c644586fe8977222c25dc7cf0e790ae63e782b991160ae21fec7cf07fb222c3df437791160dda16bc4f105af0ff416b440989e210261fe851e86bf0ff41afc4f108110c16278830587fa0d7a007c00f060910d600784ba803f0ff400f435787fa0d5a219c3fd08650dae1fe8434862313c4188429187fa0a4205bc0b706d51d161fe874485a713c4169c3fd05a51016445840486cb13c41b244298f9e10a2213c7cf084d1b1e44586c68693222c1a4436787fa0d9e278836686970ff41a5c4f1069524762788cec923713c467740118022342a48cc179051d1c0e2e5870387c21c0e3818ad681d303a40ccc19904e10ca61948736922f141c2b943c593a60f161e28aea922b0f7c48ac3f30e4d043e306810f821e2b32489cae5122724f418a483395ca20ce4bc883292230f84488c31b0645243e2e48ace921b2334486c3a911fb170c35a48bf813a22fe13888bf949a2a9a331c663117f195c579486f80c221be1a28470901f018c407c517101f22fc23846f993f22a8a320c3bd0c8308840f442658a0e09961388265940209922e3ce7d0b8f203c73d438b8d760e2e1c585c7911e19022d7caeb0b5f171c2d7c32711f9033604880cd80c603362d780cc86c7291453e435984261322183c091060f1c6c43741bd837a0c1e37c8ad8801f0044007c363001f344c007cd11001f003c183ccf7060f2cb467c40b787fa02de05b8307992a0c1e6498307860e0d62447ce91111f223c749488b9db2222e445890d95c224363378eda91173b64445c88b1db51f3e79b87cf919a3cd2008c01109e31f3c278cacd09e313c4486cad3121b3394486c10f19c51f3e67287cf8c1a338a278cce309e317f467243fd959e0ff65e883fd979e0ff61fe84f189e22b4a007cd09001d0d663a283588c4b33e4312c62519ed1f263e487cf8f9e2b821b6c3c906d916de03185b692172b4c485c4e5121717e4323490982c6242658781648b2702cc2c9c593121309bc484c2bf0821241e4fb8726920b27e41d949039682106a480cc511203025c62948ff87c2100a47ec32504dd23ee2fc88fb89e6170247cce3711f30a8471c48f595a623d632788f58c92) (ReplayFast.packedGroup 6 0x1c24441c71311071c0c441cad9110728f4469482b8b260eaa3dec5d1159d1dce2e88ace888f111c3b9c5d1159d1d6e4bf84708e072b44381c50b0e070cf4381c3410e07022c42744478712111e1e2844793a2111e57584478446111e20d844787be111e0e4844781c6111e38c84478e12111e389844795b6111e18e84479382111e1f184478e06111e38f8447888e1d6e4c6875b9576119a381c28b0e07170c381c21b0e071c0c3adc8ab0eb723f43adc0f90eb71d343adc27b0eb72b643adc26d0eb711243adc52715611c0e4d3870384ce23f22e9c5c9159d0f8e07183e38f7a0eb62e5828e832f277c0cbcad9032f172c0cbc423032f29740cbc3ef032f14740cbc26708d10156071805593a2015657580558e32015638480558e2601564f080559056015602a8197959a065e0cb83ad88b20eb62e183ad938a0eb62e88ace832f01540cbcacd032f22c40cbc3c5032f1c4c0cbc709032f1c640cbc9d1032f27840cbc9df032f20ac0cbc0e3032f2bac0cbc3ad032f2b6c0cbc9c5032f27040cbc221032f260c0cbc5c3032f2b4c0cbc28f032f2b940cbc5cb032f210c0cbcac1032f1f0c0cbc551032f0e240cbc41b032f2b3c0cbc3df032f13940cbc651032f1c0c0cbc92b032f099c0cbca39032f065c39143ad8ba22b3a02ac3c500ab1c4c02ac70900ab1c6402ac9d100ab278402ac82b00ab038c02acaeb00ab243c02ac3e300ab2b5c02ac21700ab01541d6c111075b07b41d6c9c9075b0a3c1d6cae5075b07cc1d6cab3075b210c1d6c41b075b0e243e1405595d6015610b8055921e0156458805581c601564c180558eb6015656d8055938a015614780558ba601562e18055900e01562e5805587de0156127805588b601560698055956601561d680548eb7174456743e387c61d6e2e88ace87c70f141f1c71307c71c241f1c71907c727441f1c9e107c7277c1f1c82b07c70f8c3adc8830eb7260c3adc90f0eb722c43adc0e30eb72bac3adcadb0eb727143adc2210eb7170c3adc8fd0eb7201c3adc28f0eb7174c3adc45b0eb7034c3adc5cb0eb71d6c3b9c2290ee707b43b9cab30ee7042c3b9cad30ee71dcc47bca6511ef28ec47bcacf11ef24ac4b1477394fa1dce4a1877390b21dce1c483148eb7260c3adc8b10eb7277c3adcad90eb70f5c3adc75b0ee72b04572475b81a61d6e493875b95b21d6e4f0875b80aa1d6e532875b959e1d6e283875b8eb61dce11f872080ab034c02ac0550ee72b443b9ca7d0ee715c43b9c3430ee709c43b9c2bf0ee5220e4c18883921e220e071888395d6220e10b888391ee220e56d8883938a220e44c8883851e220e2e18883900e220e2e5888387de220e1278883888e220e22d888381a6220e55988838ae2220a47bc5d1159d0f8e48783e390560f8e07183e395d60f8e08883e387c623de10b88f783da23de0fa88f7851e23de2e88ace87c7243c1f1c82b07c7038c1f1caeb07c7271c1f1c9c907c72b6c1f1c9c107c708841f1c98307c72b4c1f1c28f07c72b941f1c5cb07c7210c1f1cac107c718741f1c6f107c70e241f1cae107c7106c1f1c41307c721641f1cacf07c70f7c1f1c32707c717241f1c57307c71c7c1f1c3e311ef2b4447bc55911ef141c47bc8f7139728e44e5c05f139700143b949c98ba22b3a4e3c0e3138f2bac4e3c5c3138f27144e3c5d1159d271656d89c584420a2a1f6cad707db15cc1f6c3ed138b141c4e2c45f030d261e569898789ce261e274898795c2245e1c3815a90572bac415c9c5105722c4415c0e310572b6c415c49b10570884415c987105720ac48bcae5122f2b6448bc5bf122f210c48bcac1122f28ec48bcacf122f2da448bc8f1122f1c0448bca89122f2a4448bc4f9122f170c48bc293122f093c48bc91715ad27162e88ace86131edc184c309138b267c56c49c395a6270e32389c38b86270e36d828a81c7038c567477381a61dce568877392861dce1378773814e108a2e9c5d30ee70a2c3b9c5c30ee5270656d89c18ba625222c3cad90b0f0f5c2c3c58713831b244e0cb830e5d09860cf82618b860986130880f8a2a203a4dfc3d70d5d1dae4c9876a936f1bcc4dbcaf3136f2324551490f811a243e4878ad093671eac37c491b9276187225dc575097522ae4bc8ae48333066456c475b8eb622aa426c8b5109900460088d248c1b004469140b7816e246a2e9c0e3159d04663068119959a0462071c5d301c7038c56d474387be1d0a41dc83b15c90076215801c8c132dbc30447538ea62b924c3c49b130d231e59a88c68b27029c2c9480f901e2b42400c0ff100120662e188188893112456d4939844a24e20dbc3c5036d21be4378ad091471194451430f864e0c3a3a4cab50e91064e2e581928803274c200436d87460db2484c90915a512a62548a82900f170c403483f907e2b420b0c16115a512be2578acc8fcb26843f2c9830fcb1f9457249a9838609224d2c93d134b27e451b4835906a2b4a4d1c6bd11010e663798550832f2b6c0cbc461032f0a3c0cbc1970733172c1ccc24f07330e643a949a1958a2b924b3c93d03511da64b987688ea7210c3a9c5e10ea725cc3a9c9670ea7117c3a9c8650ea5267e51e8422930f2b944c3cac1130f25dc18648c39cd6230e73688c3930e399a0d0c8c3034115d615285758aea2b8a4cec5c915a1266e2e88ada9333))) (q (ReplayFast.packedGroup 6 0x3d611080f581c603d642d80f58b8603d63e080f5852603d62e580f5919a03d62c880f5831a03d633d80f58d2e03d61f880f592ba03d656680f5849e03d656780f595ae03d65b480f5930e1412059cae5016702cc07ac91d01eb216c07ac71301eb0f1407ac71901eb1c6c07ac9d101eb2bac07ac05501eb029c07ac6c901eb2b8c07acad101eb1b5407acadb01eb2b0407ac49901eb164407ac5c301eb038c07ac3bf01eb0a4c07ac5cb01eb036c07ac9df01eb278407ac70901eb174c07ac06301eb019c07ac06101eb1abc07ac13d01471cbc051cad90147093c051cad70147028c07aca3901eb2b3c07ac3ed01eb185407ac57301eb043446f40a39582028e53e80a391b6028e55280a38462028e2f180a39326028e13380a3879e028e09980a38c2a028e26580a381ea028e0518af28e5f28f4397c30d0e5f1974397c8db0bc5174e2c885d395b6174e07185d38526174e2e585d395a2174e2e9872f83ba1cbe41f872f88e21cbe56785dd916a17761f685dd94fa177618685dd87de177651c85dd95b2177656b85dd8c2a17762b985dd8162177650485dd940e177613885dd84f6177609280028ba7038c29fc3f10a7f2b3429fcacf0a7f2da429fc3ed0a7f261c2aa43f195a20fc604683f18a020fc641f83f183da0fc645a83f184520fc61868ad887db141c1f6c5dd15ad0efe11083bf84460efe3b68ada81672b94059c3c501671c4c059c71901671c6c059c9d101672bac059c0550167029c059c9df01672784059c709016725e4059c0b3077f08841dfc5d315b502ce57180b395d602ce36480b381660b1e56882c781c60b1e4bf82c788e20b1e45a82c795ca0b1e56082c794fa0b1e41f82c7861a0b1e2c882c795b20b1e38182c781620b1e15f82c784e20b1e56782c794720b1e57282c795820b1e07182c78ba20b1e1df82c795ae0b1e28382c780060b1e1638614877f2b6c1dfcad9077f28e41dfca3f077f2b941dfc1b1077f0fbc1dfc1ed077f09241dfc293077f05f41dfc6b5077f0e6c1dfc833077f05dc1dfc63f077f21941dfc2d1077f18dc56942c795ca0b1e09282c788be0b1e13d813184361472059cae301672b44059c97f01672b94059caeb01671b24059c1d301670774059c08d01672b3c059cacd016702cc098c8b5026302fc098c5d102632b04098cb6902632b6c098ca7d026328fc098c30d02631644098c489026309d4098c3ef02632b5c098c50702631554098c8eb130d02ce56880b3811a02ce56680b3959e02ce0e980b395c602ce4bf80b395ca02ce57580b38d9202ce07180b3819e02ce2e880b395b602ce56080b38b9e02ce5b480b38b8a02ce2c880b3816604c615f8131858e04c6138813187e204c61928131809a04c65708131877e04c624a813189ce04c622f8131930a04c64ca8131894a04c61ad813192c204c628381318aae04c656b8131841204c63798131826214fa059cae501672b04059c0e301672b8c059cad1016725fc059c0cf0167024c059c08b01671c0c059c26f01672b64059c0b307db28f41f6c30d07db1cbc1f6c8e707db13e41f6c65d08bd0b1e57582c789320b1e57282c795820b1e2c882c7959e0b1e5b482c783a60b1e4bf82c7857e0b1e16383ed84e20fb61f6884986b6212628388498ab6212656b884987ba21262ee820a87db02341f6cacd07db2b3c1f6c1dd07db2bac1f6c4e907db23ac1f6c4e707db2b4c1f6cae107db0e1c1f6c41707db057c1f6c3df07db0f741f645919152164651d8a7c858f0afc163cacf058f1714163cb69058f173c163cae5058f2b04163c08d058f2b34163c97f058f2bac163c8ab058f105c163c3dd058f013c163cad7058f14bc163c7ab058f220c163c2c70b2313e42c8c45f0b231c042c8c9930b231bcc2c8c6330b2322a42c8c4110b23141c2c8c59100050b1e56682c7970a0b1e42482c7893a0b1e41e82c795c20b1e16388f792b623de14d88f795e623de27488f781761312441cae511072b04441c61d1107220c28e48ab95ca22ae56088ab871222ae29988ab8c3a220e547877391ce29f2364c49b0d932b6c364c5d1159d174e2e88ace888f2b64223c1c1088f290c46941978e062b62053cae5014f25e4053c9d1014f2bac053c773014f2b6c053c221014f0f14053c883014f106c053c3df014f2164053c413014f174c053cad1014f038c053c28b014f170c053c3e3014f0c74053cae5014f111c053c055014f2b8c053c719014f1c24053c713014f25fc053c703014f065c053c03d014f20fc053c0cf014f022c19e403d95a200f6053803d816600f619e803d84de00f601e8470832f065c36448838ba6220e3b9888395b6220e071888393a2220e57588838442220e14588838b86220e18e888395ca220e223888380aa220e57188838e32220e3898883910622ae1c388ab95c222ae4bc88ab95ca22ae42288ab95821872441c64f1107191c441cacf11072b4c441cad111071394441cacd11070234441c86f11071404441c8b5110725e4441cac11255111e0e484478712111e2e9844795a2111e02a844795c6111e4e8844795d6111e38c84478e26111e1e28447888e220e569888396e6220e49288838f7a220e56d88838442220e42c8883910622ae4bf897891072744441caeb11070884441c3e31107174c441c05511072b8c441c0e31107) (q (ReplayFast.packedGroup 6 0x21b6363886d869221b6784886c918b024c175488189a60cea21bc51715c50e36742838d9d020e361c7838d871a2202126c437049922e656c88b983d222e617688b98c5622e626988b98c6e22e621b848891570fc457248958266225608286b491071ab4441c1010d612126759884991163ac23efc17704911f5e2e587d787de2a9a3c3c3df154d1c6e1c3871a8e7b0f1439ec3bd104113ae2e184eb870e13aa387c1190e1f1c3c0f1471b8e362b92397c7a10e79032e0658ad0895726b4255c985095726c4255c19f095505a655f88f082cf2b5c0b3ca0102cf05a40b3c1670f0d1c6e4228ae085d30f7c174c38905d3288420d408181020ba235cc4d70d732d7c3a644d78d62135e35684d783fe0f5a1e6c5c3079b1b5414543c99caa0f2635e83c99ce23a12132c89515b509865618a7883bf24fc18b41d995b207666ec81d9903e1f7a0a3c0e3028d075612e81d584ca2b5a0a3c3bd028f2bac0a3c14703ab22345674147877a051e1e68147828e075656981d595ca075657581d5927a0756562848c828f0ef40a3caeb028f0f340a3cae5028f0e540a3c9f9028f0f340a3c1d9028f0ef40a3caeb028f1cbc0a3cadb028f2b940a3c395028f1d240a3c3df028f135c0a3c19f028f170c0a3c7d7028f2b440a3c1d5028f077c0a3c1e1028f0f240a3cad7028f2ad40a3c1a9028f11ec0a3c92f028f1ae40a3cae1028f051c130c41f04c31334130c00904c31074130c71b04c32b8c130c95704c3203c130c26108c91c6e572871b92f61c6e130871b89ea1c6e45a871b90861c6e45c84ce84c31ab4130c6b304c31dec130c66104c32b64130c24f04c310ac1244147828e0986020826186460986566826195b209863bd826089af1cbc26bcadb09af0ef426bcaeb09af076426bc1df09af0f2426bc3cd09af0a4c26bcae509af2b1426bc84909af0e5426bc1a909af135c38dc47b0e3727e438dc93d0e37058c38dc15b0e372b8438dcad70e372b4c38dc4cd0e37010438dcacf0e37093c38dc0090e372b3438dcad90e37153438dc77b0e3521265758849911a2b3a3ebc5c9159d1ae649d86b995c21ae61db86b98c0a1ae600486b9959a1ae626686b98082107a248c6b909211f0612782928f5f2bac3d7c9a10edb2234246476995ae1da61958769899a1da609c864e8e5f1744567471b95a61c6e1c4871b92421c6e497871b82b61c6e13d871b80821c6e2368acc8e272b4c389c4cd12111c2609f837884d309a4384cad70f5d1b2656986c98082245a2f1c0610bc7019c2f1cacd0bc7018c2f1c8cb0bc725142eec3d70d61063608c818d8bee07aa09bc18d026d174e20885d393ee174e4628aaa8aaf1744567453f8c6e0872274cae509d32634274c45f09d31da4252c92f0c390fc636c83f18eae1f5a176c1b105db1674044c62b05d5020e57180838106022604482ec877f252456d438392ea1ad2163caa7058f2e3c550418d80121bf20b2cad302cb088c0b2c15d02cb05940c6c0f7070504f6266813d826e1c7a086c95715c503d64688ad6810f092c043c0870911036e12480db80d6092a059ce670167227473240a780aa029e2e48ace81471874039c20109f1015602a807395b601ce2e88ace80ab0f1402ac71300ab1c6402ac71b00ab274402acaeb00ab0154039c0a700e71b24039cae500e72b04039c0b300e72334039c9df00e72784039cad100e72b8c039c0e300e71c24039c22100e71644039c0a300e725fc039c2c700e7074c039c1dd00e7024c039c08d00e72b3c039cacd00e71744039cb6900e7036c039c29300e703d4039c6ad00e71ad4039c50900e704f4039cad900e71c0c039c2bf00e709c4039c18d00e729f4039ca3f00e70924039c08300e70e6c039c63f00e70434039c83300e7086c039c20300e7248c039c073077f26041dfcae104630f74118c325082d06362e2818d8b9e0636572818d95820636568818d81c60636473818d916a063627c818d819e06364c2818d932a0636252818d8de60636058818d8aae000a09ecae5027b2b0409ec30d027b1d3409ec8e7027b263427c410d959e0436086813d95a604f609e818d8aaa0636274818d89ce0636570818d870e06360af818d899a063609b8614827b141c09ecad7027b15bc09ec4cd041d0436567810d91d604362aa810d8a0e043656b810d8ade0436107810d899a043640d883481eb2b3c07ac19f01eb0e9c07ac3a101eb2b4c07ac8eb01eb155407ac83501eb141c07acad701eb15bc07ac139041d036e56880db878a036e38980db8e12036e38c80db8e36036e4e880db80aa036e57180db95d6036e05380db8d92036e4f080db93be036e05980db919a036e11080db8146036e16380db83ba036e4bf80db95ca036e56080db8b22036e13a80db959e036e5b480db95a2036e08680db87da036e475855481471c4c051c3c501471c64051c71b01472744051caeb01470154051c0a701471b24051c0b301472334051cae501472b04051c49901471644051c2210147277c051c9e101472b44051cae30147038c051c7090147036c051c5c301471f04051c2930147172c051c6cd0147216c051c0f5014704f4051c06301470184051c0a30d5d04f6071813d844204f6149813d8b9604f62c8813d95a204f6086813d83ba04f641f813d88e204f62ee8ace821b0884086c0e30a7d) (ReplayFast.packedGroup 6 0x262e202898b8ce2262e4f7898b9b46262e35e898b868e262e742898b8b4a262e737898b9a56262e72c898b82ea0aaa495c3890c3923be1f08652918709c4461c507118728242b9448b95d6122e49e87ae88bb1b4c24542a5854a11764c5845c83b3262c0ec4849854a230a1b4c92b06d1101642484048dbb262c47742db90920b6a25dc98b0977212425d43fd90920ff216bc98b05af24ac16bc2a505ad10264c58409925610221afc92b06bd0c164958304852324ac14842ff92560bfa005c2a5001518d6152863485a7262c169c92b05a50d76152835c86cf24ac1b34691854a1a421a5c92b0697262c1a5434793160d1a007c00f0dbb262c36e45bb931616ee00785ba941b262c6c34a0b854a3902502c8491d6900460088d3c816f02dc6834a03802234fa500c98b1b1527fe4c58d8e93fb0a9472149fb854a39124f7c8491d6d27ae4248eb893d302dc68249e79e8e0fc2481c0e312071744147485f80760e3214ec3270539106648184188b3331ec2ccc7a30b310eee18683bb94760eee42f8ad8853b0a741dd40738b8601ce03986208a43013c29049e593ca22c2426c5c31099279642189e58aa627962a289e59582160604e85818b0223c24f1c49b13c72bac4f1cabb13c702744f1c88d11e1276e72f89db8d6e02ca01cc03915a5275624d89d5957624124e9c3450965272e3d084f194120b1a1e4c60b079317cc13d40b3909202ce72f80b39cb602ce73a80b39d1202ce35f80b3800202ce20280b389e202ce75b80b381660f224e4cae11393399c4e4c2b50719022604481e68ebb1d741954887910e11ea4e3cf05138f20244b64385801e0e1605b838580220e16152838592560e164c583859a7a0e162dc83859b1e0e166d483858e8a0e1621c838586d20e1668383859a3e0e1669c83858b620e166c583859b4a0e1634483858d3a0e1635583859c8a0e1668083859a360e1669a83858b5a0e166c383859b420e1634083858d360e1635483859c860e1646583858dba0e16350838580160e1639c8385959a0e1600f838585fe0e161b283858b4a0e161a383858b560e1634c83858d4a0e1672083859cb60e1673783859d160e16000838592da0e1673583859caa0e161ae838580760e1617d8385870a1022496c92d19f1269e72a89a79cd625b6424896c832f202c0cbc6e5032d197e56d865f843e197e0cf82928717197c1c549a38b922b3a4d0cad713431cbc4d0c7a11343176c04e499f816e267e495899f9316267e152899f9092267e682899f9a3e267e69c899f8b62267e6c5899f9b4a267e33e899f86ae267e21c899f86d2267e680899f9a36267e69a899f8b5a267e6c3899f9b42267e338899f86e2267e354899f9c86267e56c899f9bb6267e3d1899f8d32267e00f899f8d4a267e17f899f9c82267e1b2899f9cb6267e2d2899f9cde267e1a3899f9d16267e1aa899f8002267e17d899f86ba267e735896d9d0e25b2052cad9014b029424445318a622b4a4bac06312eb145c4bac70315c5231615a88c58562231631b88c5918a078a1c6c0b7071b003c1c6c011071b262c1c6c2a5071b21241c6cd3d071b16e41c6cd8f071b36a41c6c5bb071b1a841c6c691071b344c1c6cd07071b347c1c6cd39071b16c41c6cd8b071b36941c6c689071b1a741c6c6ab071b39141c6c739071b0c441c6cd1b071b34d41c6c5ad071b361c1c6cda1071b1a041c6c69b071b1aa41c6ce43071b397c1c6ce73071b2b4c1c6c435071b1a641c6c6a5071b39041c6ce5b071b39bc1c6ce8b071b00041c6c575071b39541c6c88f071b39ac1c64435931610d24b5c7810d71258e4bc89639582252e3c8894a8c1b1264306c88d0e4d09fe13f8ad68aeb02dc2bac0110aeb003c2bac8490aeb0a942bac98b0aeb1b742bacd3d0aeb16e42bacd8f0aeb36a42bac6a10aeb1a442bac6e10aeb344c2bacd070aeb347c2bacd390aeb16c42bacd8b0aeb36942bac6890aeb1a742bac6ab0aeb39142bace5d0aeb39cc2bac6c10aeb2b4c2bac3110aeb346c2bacd350aeb16b42bacd870aeb36842bac6810aeb1a6c2bac6a90aeb390c2bace590aeb39bc2bace8b0aeb1afc2bac4050aeb3adc2bac6bd0aeb3a1c2bace6b0aeb39542bace410aeb1a942bac699086b19c421ac5ab086b36c421ac347086b0acc21ac3650b490b261648ae0856f147415bc88308bd003e008800f886a003e00782b7903e2b62007c011001f10d4007c00f056f05b46a24011816e004600882b79a0a0ade15b857595ae15d630685758566344215bc0b7056f004415bcd05056f183415bc5371a250a962ba82a595c20a9615282b7856e2b8a21acd3d086925260e38949837e2526569894987c220d2092c125129304d426c448f95d6123e55e848f939a123a3e6cacd0f9b139c3e6c7cd0981250e28e8a8e816f02dc495c0e3197923e61ab88f9887223e61b088f9992623e63d1801e856f0adc47cc8f91599249e4588a82922f2b6448bc7a1133d243e4b588de91ef172c47bc7970519237e5218a7c83433bdc0d0c1a11df116662cc8ad891a316c4468c34f11a33514468c16d1a69232e72f88cb9ce6232e73a88cb9cca232e44e8e5888bb212422ec1c708bb070422ec45d1197014c465c2f311971694465c34711970d54465c2fb11970d74465ce711197230c465ce8b11973a1c465c6bf1345))))) (q (q (q (ReplayFast.packedGroup 6 0x123e2bd848f9126123e634848f98a6123e2478a419cce29061d28a419ce6267a383cae50e0f1f1c383cadb0e0f24fc383caeb0e0f2afc383ca470e0f2b4c383c21f0e0f0244383cacf0e0f295c383c5910e0f2904383c3c50e0f060c383c3130e0f1094383c7c90e0f06f4383c1190e0f2b34383c5470e0f150c383c5950e0f0afc383ca5d0e0f1674383c8c30e0f09a4383ca5f0e0f170c383c2850e0d297e071829294bb1f1c52ecadb14bb24fc52ecabf14bb164452ecacf14bb291c52ecad314bb087c52ec3c514bb1f2452ecacd14bb165452ec9f714bb060c52ec54314bb151c52ec09114bb109452ec11914bb2b6452ec85714bb22d452eca2d14bb297452fc7fd14bf172c52fc0e3052529760488a5d8f8e297656d8a5d948e297649f8a5d95a6297610f8a5d884a297608c8a5d878a29763e48a5d959a29762a38a5d916a29765168a5d96762976071829294b7273452dc39f12d5290656d8a41843e29060488a4194f229064058a41862e29064828a4195b2290656b8a41836229060f58a41823229060718a40819b22d40664a2d850a28b252cc95715c1295e5758a578f8e295e55f8a57948e295e5698a5795b6295e10f8a578122295e1838a5792f2295e5408a57959e295e51e8a5795b2295e0968a57920a2b5a4c1ca3d1307215c4c1c3b5130721744c1c98303c929560b78a5582ea2956155852094a733e4529c13719ed29463b287f680fb1d1403ec43900fb0da403ec0b700fb347c03ecd3b00fb16c403eca0100fb369403ec67d00fb202403ecf0500fb007c03ec99f00fb0bfc03ec76500fb09dc03ec36500fb01f4528ce4d0a41293e6ed8a4f8e72293e6898a4f95a6293e4cf8a4f93b6293e41387f6949b0d94290470792ea1ab237ac43906d108ce42282338dea08ce11987078e1a1c1e5ae87068b170d5c2c5498382321ab2408c1771021136e0de84db89b625723e3c5d1159d165e571859793061f1a01dcae10077376401dc9e90077347c01dca0300772b6401dc81f007734e401dc351007727fc01dcda900771a1401dc69d00771aac01dc9fb00770d5c01dc43900770da401dcd010077346c01dcd3500770d3c01dca010077369401dc67d00771a6c01dc6a9007727f401dc8cb0077003c01dc68b00771a4401dce6500771ce401dc1d900771a9401dca0b0077396c01dc815007739bc01dc2fb00773a2c01dc3550077000401dc3470077169401dc36500770bfc01dc01f007731ec01dcc790077165c01dc58d0075287e56c8a1f947a287e4e688d2884f287c00f43498692109a524c10d15c1291e1dd8ace948b284c1b2436391520d8a443c88715d529062788a41849e29062e1829289e322d4278c8b109e311c4278c97f15c511f6422847d813a11f623e84f1882213c653084f0946b027451a45218b4614862d68521941a14866d085218ce214861b885218dba1486354852081cf039c2084a35954a28d65518a35947628d650482708eb70d143ad458b8872162e1b0858b992a162e2c5801e93cb0bfc1b249a980820c62430c0e310c31744145418f81c6063e2bf818f8c3e063e0c78861881e0a4a2a9c9a915b11536454854c87771e341dd454d94762a0a2a2c0e301a50eee2a683bb959a0eee4f283bb95c60eee03083bb8a920eee04883bb877615161a2854581c611c2090cad30243191c090c6510243048443243bb81c60eee57283bb90c20eee2a683bb959a0eee4f283bb95c60eee03083bb8a920eee2a983bb8a8a0eee04883bb88e20eee56683bb92f20eee03083bb916a0eee1a083bb94fa0eee1dd80d290c32b04572465d8cba218643083d692571c6c49549e793ce2b921d3cc51074f15bc629421d874208761d3821c9467134c2594a3186aa28c61af834693cb279457243499e0e0d265028348944f1694513c6a5144f0d1c513ca0b144f0d54513ce5b144f0bec5134a2d900e11c2290c9fd0a431a94290ce590a43282c290ce6f0a433954290ce8b145910565708415864a105629084148ffb2acc3fe4a2f912228be4468414945b39ac4e3474f8e9e2aa2515ce5b102900c656c803189a600c2513ce75102b0d7440ace71102b212440ace8b102b00044b6423f847e15ca018c247006300c4122459998f2166650f85998b322052461c8c315ad12ee34d84bb934e12ea512c67d144b1a04512cdb3144b3684512c537144b2834512c365144b168c2d649a78d5227f201dcae10077399401dc03b134d288e55f83e4943f31ec50fc30318f1269e73789a693b7344c4edcad313b734d44edc5ad13b728344edcda113b71a044edc43513b71a6c4edc69913b71aa44edc6a513b727f44edca0b13b5262e696898b9a56262e0ba898a942f16b45064a1598d2284e00f82fe92bf34b44afc95f1a5528466288a118ad6314a507c6a51415262e0b78af08af315e438e473b93d21cee68f873b94061cee2dc873b93fe1cee1ab873b88721cee1b4873b9a021cee68d873b9a761cee2d8873b94021cee6d5873b8b761cee342873b86ea1cee348873b9cce1cee570873b95b21cee6ed873b8f461cee34e873b803e1cee355873b85fe1cee4fd873b86ca1cee39c873b8b461cee39d898b8b5a262e506898b9b4e262e33e898b8d36262e354898b93fa262e72f898b8166262e739898b9416262e744898b8d4a262e35f898b8d32) (ReplayFast.packedGroup 6 0x8e605b82399a3e08e650182398b7208e64ff82399b5208e634282398d3a08e6355823993f608e639c823995c208e6084823981ee08e656d823995ca08e65608239886208e624c82399e8e08e610f8239907e08e60508239815208e611c829584520a56695829585260a5669c8295834e0a560ce8295829a0a560a082958b620a5667b829594020a5668082959b4a0a5668d82958cfa0a5669a82958d360a562d682958d520a56506829593fa0a566d082958ce20a5634c82958d4a0a56505829585b60a561f882959eca0a56206829585920a561628295852a0e4e157884e83bf2b4c0efca4703bf1f1c0efc1a103bf2b6c0efc93f03bf2b3c0efcae503bf2b040efc49903bf077c1c9c80b072715341c9cad907270e4c1d8c3b1091f29a4247c0e3091d131e14d82ce891f22c4247cae3091f05fc247c8b5091f2b94247cadb091f087c247c091091f2174247c0d1091f1404247cacd091f2d64247c543091f1654247c5df091f0274247c2bf091f1edc247c3c3091f0c3c247c1e3091f167c247c59d091f2b84247c119091f08a4247cad7091f2114247c77d091f0a4c247c507091f2824247c4fb091f1884247c45f091f170c247c4dd091f264c247c7f3091f1714247c5cf091f1d5426343b18f8e0ec60d083b187260ec645883b195c60ec656983b1948e0ec649f83b1959e0ec645a83b195ca0ec656083b190160ec656c83b183be0ec62a683b181c60e5656d8395843e0e56048839581a20e562808395959a0e562ca8395857e0e563db839587860e560f183958b3e0e5608c839584520e56516829287271f1c1c9cadb072724fc1c9c1a107272b941c9cac10727202c1c9cad9072715341c9ca4707272b3c1c9ca79072712a41c9c0e307272b941c9cad3072702441c9c393072b041c1cacacd072b150c1cac54f072b06941cac581072b210c1cac845072b2b8c1cacae1072b0d041874393927e0e4e572839395a60e4e10f839381220e4e0f1839383d60e4e203839387860e4e0de8393834a0e4e566839385560e4e2e183938f760e4e364839395c20e4e4448393908a0e4e47883938aee0e4e544857285572b94155c34905572b8c155c95705572b84155c88905550d262678349951e0d2654383498aee15ca155c8450557212c24a41a5812206962a181a58a9e06962ca81a58b02069615f81a5908606964288ae283432b940d0c09103432b4c0d0ca4703431f1c0d0caeb03432b6c0d0cabf03431c1c0d0c5b303431e040d0cad903432b3c0d0cddb03433dd40d0c21f03430e540d0c3c50343060c0d0ca710343298c0d0c307034310940d0c9cd034306940d0c10903430e940d0c0e303432bac0d0c88d034302440d0ca4703431f1c0d0cadb03432b4c0d0c59d03432b5c0d0c21f03431f240d0cacd0343150c0d0ca53034335140d0cf6303430684155c09d05570c7c155c4fb055726b42c041a1948e06863e381a195b6068656981a1843e06863e481a1959a06862a181a183420aae70882ab81220aae2ce82ab9b620aae6cc82ab9a260aae64a82ab8f460aae3a282ab88720aae1b482ab816e0aae68f82ab94060aae2dc82ab93fe0aae6d482ab8d0a0aae34e82ab8d560aae4fd82ab9a720aae2d882ab94020aae6d282ab8cfa0aae34d82ab8d520aae4fe82ab9cbe0aae68082ab9a360aae69a82ab8b5a0aae50682ab9b420aae33882ab8d320aae35282ab94160aae72d82ab9cea0aae56b82ab8a720aae0d282ab96760aae1d882ab85260aae7a382ab9e0a0aae0d382ab833a0aae24782ab8d960aae1c982ab9ef20aae2c082ab8b520aae42182ab908a0aae17a82ab98d20aae57182ab9d260aae57082ab9cce0aae00f82ab907e0aae73782ab85fe0aae05082ab81520aae74582ab86ca0aae15583498d7e0d262d283499caa0d264f58349868e0d26735834986aa0d26743834992d20d2617d834993de0d2631a83498d8e0d261c583499e120d22247c7c7091f3c14247cf47091f0ec4247ce11091f291c247cd99091f344c247c745091f10e4247c369091f02dc247cd1f091f280c247c5b9091f27fc247cda9091f1a14247c69d091f1aac247c9fb091f34e4247c5b1091f2804247cda5091f19f4247c69b091f1aa4247c9fd091f397c247cd01091f346c247cd35091f16b4247ca0d091f3684247c671091f1a64247c6a5091f282c247ce5b091f39d4247c00f091f1a2c247c691091f1adc247c2f3091f2054247c2fb091f0d54247c347091f1694247c365091f0bfc247cc69003d0e5607183959e0a0e56048839595a60e5652383958f8e0e56575839595b60e5655f83958e0e0e562d983958f020e5656c8395959e0e5664a839588620e567b183959eea0e5610f83959c220e566cc83959a260e5624783959a8a0e564048395920a0e5656b839585660e560d98395849e0e560d8839585260e560f583959e8e0e56084839582820e561ca857b864615ee23783f0891f04b4247cad712090e566ed839595b20e563d183958e8a0e5621c839586d20e5605b83959a3e0e5650183958b720e564ff83959b520e5668083959a360e5669d839591a20e5650083959b4a0e5634483958d3a0e56355839593f60e5600783958d420e56348839595d60e566d9839586460e5633e839587be0e5634d83958d520e564fe83959cbe0e5635b8395872a)) (q (ReplayFast.packedGroup 6 0x1f5c0c7457b837a1cb22bbcaeb0aef21e448344f189e215de06e85778da62b92278cacf09e32bac278c88d09e30374278c4f10aef2b5c2bbcaeb0aef0e3c2bbc3210aef24f457244f1959e13c657584f1911a13c62788577959e15de0488577884e15de109857781ba15de5758577871e15de2bb857b927a2b922bbcaeb0aef12342bbc115084913c656784f195d613c644684f195d613c6278857795ae15de06e8577871e15de1908577927a2b92278cacf09e32bac278c88d09e313c42bbc4270aef084c2bbc0910aef2b642bbc1b10aef03742bbcaeb0aef0c4c2bbc1a90aef24f457244f195d613c656784f1911a13c621384f1842613c606e84f1871e13c657284f18f0213c657584f1927a13c64bc84f18e4e13c624684f193ea13c61e284f1939a13c62fe874c89731a64513448f916a16da207c3fb081f103c247c93d091f04540f1445387f6114e207851e884f2b3c213c5d115b50fae51c83eb92ca2a0a1d8ca3f07631114540438f95822b921bbcae506ef25e41bbc78106ef1b4c1bbc60906ef14ec1bbc3390dfd0c262788a7884831afc120c38f0483223c742419593d6065616b819585a6065673681959d0e06564b48195871606564f78195940a0dda0a4c61d02930fac0a4c629029319240a4c241029325c42f340dd81c603760ca80dd81ba05265398149948e05263e3814995b605265698149843e052606e8149878a05263e48149959a05260ca814981220526407814989360526575814995ca052624b8149956a05264a38149959e052618481498b3a052656b8149864205264978149815605260c181498a86052604e81498b3e05260de814983c6052608c8149860e05264f1814988ca05262bb8149937a05264d681498c2a05263598149829213ea184c0e30613291c184c7c706132b6c184cad30613087c184c0dd06130f14184c7c906132b34184c19506130244184c80f06130c1c184cad90613078c184c11906132b94184c49b06132bac184cab50613251c184c465061302ac184c781061327344df40dd959e03763e380dd95b603760ca80dd95ca037624d80dd95d6037655a80dd948e037604880dd95a6037610f80dd920a037656b80dd81ba0c262ce830983620c26227830987960c260f583098b4e0c260718308872b1a941cac6a9072b282c1cac9fd05b50c2656d830995ae0c26127830983620c2610f830985260c263db82c582821d7206ec0e301b903a621c80e98b1603a63a280e998a603a650880e981d231ea06ec2c501bb16d406ec8b501bb1f1c06ecadb01bb065406ec49b01bb2b9406ecaeb01bb2ad406ecacf01bb241406ecad701bb291c06ec09101bb2b4c06ec94701bb087c06ec5b701bb0c2406ec39501bb078c06ec59f01bb046406ecadb01bb126c06ecae501bb2bac06ecab501bb241406ecad701b90e560ca845086132b4c184cadb0613087c184c0ff06130c240f543938fba1662184c0cb061313fc184c239061319cc57142c58f8e0b1656d82c5832a0b1657282c589360b1657582c5956a0b1656c82c588ca068214acdd9052b27a414acd1f052b280c14acad9052b207c14acd39052b0d4414ac9ff052b36a414ac685052b1a7414ac6ab052b27ec14ac58b052b0da414acd01052b346c14acd35052b0d3c14aca01052b369414ac67d052b1a6c14ac6a9052b27f414ace5f052b39cc14ac00f052b1a2c14ac691052b1ce414ac809052b3c1414ac1d9052b1a9414aca0b052b396c14ac815052b39bc14ac2fb052b3a2c14ac355052b000414ac9c7052b0d1c14ace6b052b169414ace55052b0d9414ac2b1052b109c17f423995a608e656d8239843e08e60cf82398cbe077e0f7890881bb2b4c06ecad901bb2b6c06ecae501bb126c06ecaeb01bb125c06ecab501bb087c06ec93f01bb1e0406eca3d01bb03740efc6ad03bf174c0efc41103bf26bc25c40dd95b6037604880dd81ba077e22981df8f02077e51681df84be0a4a0d0c781034328f45424195948e06563e3819595b606565698195843e06560d08195927e0656567819583be06561e281958f92065656681958a8e065611c8195916a0656538819591520656458819595c606560ca829581c60e520cac7c7032b2b6c0cac1a1032b08e40cac8b1032b2b8c0cac091032b291c0cacad3032b087c0cac1df032b0f140cac1e3032b04640cac93f032b22d40cacacf032b1f240cacacd032b151c0caca71032b28b40cac543032b10440cac5df032b060c0cac499032b02740cac59f032b06f40cac307032b2b940cacac1032b2b640cac0e3032b29840cac9cb032b2b5c0cac2bf032b29c40cac8b5032b2b6c0cac3c5032b078c0cac119032b21740cac293032b260c0cac6af032b172c0cac7d7032b19740cacaa5032b0c240cac195052b072414ac1fd052b26c414ac30f0e1908e6048823995a608e652382398f8e08e60d0823995b608e649f8239959e08e610f823983be08e61e282398f9208e656682398a8e08e62a1823983c608e618382399a8a08e62cf8239830608e65728239958208e67ba82399b3208e6689823990ae08e62c0823995b208e66ed8239911608e638d8239908608e642282398b3a08e657182399d2608e66d8823981c608e67088239801e08e634582398d2208e67338239992a08e63d182398e8a08e621c823986d2) (q (ReplayFast.packedGroup 6 0x230c11ec615047b184411ec63b047b178411ec943047b239c54140e583c603960f380e582a203960de80e58ba2039646180e58b960396071829280570374015c38f0057109c015c4f10057126c015c4990057032c015cad700571194015cacf00572ce4015c18f0057228c015c0cd0057039c015c12d00572b94015c3bb00570244015cacd005700ac072c17f01cb12a4072c0e5047b071c11ec1eb047b041c11ec57f106d071e56681c795ae071e57281c7839a071e0de81c78556071e1a481c7906e071e4798ae2825b2b94096c5fb025b0ebc096c5eb025b249441940e595ae039657280e5877603962fe80e58f9203962bf88368057109c015c4f100572ce4015cacf00570eec015c09100570374015c38f0057126c015c4990057063c015c0cb0057228c015c46500570334015c5a700572b64015cacd005703f4015cad70057039c015cddb0057399c015cae100573514015cf7500572b94015cf47005710c4015cf6500570fc4015c02b01cb0fa4072c3f901cb0fdc072c3c101cb0394096c1eb025b1f3c096c40f025b041c096c837025b18e42cc40e795ca039e51c80e7930a039e2a580e790a60faa072cad701cb1534072c50701cb2b34072c7a301cb2b94072c3bb01cb3664072c1bd01cb1744072c61501cb3844072c61101cb1784072c75301cb0c64072cae301cb0104072c06101cb3444072c0e501cf09c4073c2bf01cf038c0cb402b8056039e2e88e10819b399c066cae1019b3514066cad7019b3dd4066cae5019b3d1c066c431019b3d94066c3f1019b0eec066c091019b0f14066c183019b17f4066c1e3019b079c066c0e7019b0334096cddb025b1744096ce11025b00ac096cb59025b150c096c12d038f22d40e3c8a9038f22c40e3ca71038f177c0e3c507038f2b8c0e3c97f06b504b62a1812d8a8e04b6048812d825a071e2c081c782a2071e42181c795c6071e07181b5907e06d6114829280571e8c015c3bb00570244015c1e7005706f4015c1e3005700ac0dac5fd036b2b5c0dacae5036b36640dacacd036b1f240dac117036b34440dac0e5036b04b40dac8b5036b16d40dac8b1036b10440dacae3036b0afc0dac30f1465039656b80e58a6e03964f480e59a3e039650180e58b7203964ff80e59b52039600780e59b62039634280e586ea039634e80e58016039635580e593f6039639c80e58e8a039629c80e58a8203962ac80e581ca06d664a81b58c2a06d636281b5887206d630881b586d606d61b481b58ea606d617f81b59a0206d657181b59d2606d61b281b59a3606d62d181b59a7606d646881b58b5a06d650081b5941a06d66d281b59b4206d633e81b58ce206d634d81b58d320e52096c57f025b0274096c581025b191c096c837025b26b443540cd8f02033642b80cd847a033606686ac81cf2b5c073cad901cf28f4073c9a101cf1e84073c78101cf215c073ca0901cd032e57280cb81ba032e36980cb81ba032e21380cb89e2032e57280cb8b66032e49980cb838e032e59c80cb959e032e1dd80cb8122032e065812d95b204b6203812d836204b6127812d825a06d608c81b5822206d60f381b5959a06d65ac81b5923a06d62bc86508197109c065c4f101972b3c065c38f01971264065cb3901972b94065c18f0197071c065c5b301970374065c925019724cc065c5a701970eec065c09101970f14065c18301970ccc065c1e70197183c065c51f019727b4065c1b1019706d4065cacd01970c04065cad90197150c065ca3d0197038c065c09d01970244065c7e901971604065c843019726b4065cae3019713ec065caab0197032c19ac3350b6f0afc19e45b3838e16ce21385b389e216ce56785b3877616ce04885b3822a16ce0f285b3880e16ce1e285b395b2169e24d85a7871e169e232880a838f109c0e3c4f1038f2b940e3cb39038f126c0e3c38f038f2b3c0e3c3bb038f03740e3c091038f228c0e3c465038f071c2d3c3c50b4f0fa42d3c3f90b4f0fdc2d3c3c30b4f202c2d3c8030b4f1b942d3c54d0b4f2b642d3c4070b4f06c42d3c1190b4f103c2d3c9250b4f24cc2d3c5790b4f16642d3cacd0b4f16542d3c2bf0b4f134c2d3c5450b4f092c2d3c063131d166608c8599820e16662bf86508af306c42bcc3c10af30fa42bcc3c50af32b942bcc49b0af32ce42bcc4990af30e3c2bcc9110af3206c2bcca390af326142bcc54b0af30fac2bcc853118d103e08c840f95c2103e572840f862a103e28e840f8c3a103e571840f930a103e445840f86ee103e5ac840f9216103e329840f82a6103e450891086ef2b341bbc95706ef0c641bbc0450c8d071e1dd81c78122071e0f381c78362071e56c81c78f02071e0718982831f109c0c7c4f1031f2b940c7cb39031f0e3c0c7cacf031f0eec0c7c0dd031f02440c7c3fb031f22340c7c5fd031f079c0c7c1bd031f063c0e3cad7038f1fac0e3c6d3038f2b5c0e3c9f9038f2b940e3c93d038f0e3c0e3c833038f071c1bbc61106ef15e4477418f959e063e1dd818f884e063e048818f89e2063e59c818f87f6063e0f3818f81ba063e2fe818f95ca063e24d818f8932063e1c7818f8362063e56c818f86ee063e207818f88a6063e566818f8a86063e2a7818f813a063e0c78599943a16664fb859984e2166620885998a9a16664dc8580831f1b6c0c7c93d031f) (ReplayFast.packedGroup 6 0x234236cacd08db14a4236c5c308db1b54236c90908db048c236c12f08db038c236c29308db093c236cad908db11b4276c3d709db09ec276c6af09db0024276c51709db13b413b4529837a14a656b8529843e14a635a85298e9a14a62678529825614a656c852995c614a613d8529864614a61b6852980121332248c23d09232b94248c577092306f4248cad709230e3c248c0ab0923051c248c74b0923041c248cacd092314a4248c5c309231b54248c587092309e4248c24f0921161e11e8587843e161e07182928a5306f4294c23d0a53051c294cad70a531d2c294c1090a53087c294c38f0a531ad4294c74d0a531354294c63f0a532b64294c2790a5314a42a94577935e15de3af845e8a5310ac294c4cd064513b61b68ae289c32bcc0fbc3cf03ed135635684d5899e1356407810c89232b64248c80f137d07de28486ae839f2b940e7c119039f18240e7c3b7039f18140e7c985039f2b340e7c301039f2b840e7c041039f12440e7cae3039f133c0e7c843039f170c0e7c731039f0e240ad41b78f4214a20a1cacf028708f40a1c88d02872b940a1c38f02872b4c0a1c6d3028724f40a1c913028702ac0a1c727028711040a1c90b028712340a1cae302872b5c0a1cacd02870f140a1c08d028723d40a1c213028706dc0a1c5c10287191c0a1c4e1028713b40a1c1cf0287079c0a1c1b102872b640a1c1f7028711940a1c53b02871ad40a1c14309ab264c26aca8709ab2a5c26ac0c109ab2bcc26ac42309ab168426ac58d13a5073e1c781cf847a073e56781cf95a6073e44681cf8156073e57281cf8da6073e49e81cf9216073e56681cf811a073e48981cf95c6073e03081cf891a073e1e281cf8882073e56b81cf8426073e2e081cf89aa073e57081cf8c8e073e47281cf822e073e0db81cf91ea073e48a81cf8aee073e39381cf93ae073e4ec81cf839e161e40d85878e86161e191858784f2161e23285878b0e1d6a2fecae50bfb0e3c2fec91f12350dae031836b901e0dae1b584708bd718fc35845e795ca179e1c785e78c3a179e28e85e7862a179e48f85e78f2a29222efc41103411246566849180c212422e9caeb0ba7248439245b7947216d627d85b591b229f22d9c74713e5166e07b859b837207aa2ccc87b046516564058ad880031b04000c0010b2b223c744458f915e163e0c0858f90ae163e34a84c08b0303c42c0c0ef0b0319e4265417395b205ce054817382e6092a2bfca070aff28242bfc7fb0aff104442b457995d615e644987928a9f163c265454795b2151e0d885478d6a151631f82488a872b942a1c8450a8724c430e4541862a2b8a278c6b509e32b94278c33909e3199441c442795ca109e22f8494881f0d74207c849081f39c4207ce87081f3a04207c969081f1aec1cac9ef072b28144364377907a2bca1b5c44f06d71f24566434995ae0d2645c834987ba0d261058349809a105a19acddb066b003c19ac011066b16e419ac9ff066b36a419ac6a1066b1a4419acad9066b1e8c19ac745066b10e419ac369066b02dc19acd01066b348419acd39066b16c419aca01066b369419ac689066b1a7419ac6ab066b27ec19ac739066b3a4c19acd1b066b34d419ac5ad066b283419acda1066b1a0419ac69b066b1aa419ac9fd066b397c19ace73066b1b0419acae3066b19c419ac99f066b1a6419ac901066b1a9419ac2d9066b3a241fe430787b2105a180c93b0603211425a42ab8d620aae5af86b4847b26645674233915e1f2a0e3c921038f24bc0c7c3c90e99060e2f9833882ff08cc57040e5885e039619b80e58946166a06ec8730e7500ae572802b81ba00ae369802a8197172c149402b819600ae56b802b884e00ae278802b95ca00ae24d802b967200ae24c802b871e00ae567802b877600ae06e802b812200ae01580e581ca05fe0bf81838a8e060e5ac81838a86060e2a78183923a060e2a6818381ce060e41d8183906e060e0cf818381fe060e0f58183837a060e07181839186060e3dd830882ff03740bfcacf02ff0eec0bfc42702ff0e3c0bfc4f102ff12640bfcb3902ff126c0bfcae502ff032c0bfcad702ff00ac0bfc0e502ff02440bfcacd02ff04440bfc51f02ff07ac0bfc91d02ff0fe40bfc3f702ff06f40bfc6f102ff039c0bfcae102ff060c0bfc17f031f2a0c0c7c12d038d060e2a6818395ae060e57281838a0e060e30a81838c22060e1f081838bc2060e3a9818390ca060e57181838bf60dda072c3bb01cb0f14072c18301cb0c1c072c5fd01cb147c072cacd01cb2d64072c54301cb20dc072c09d019b28e4066c98509f500ae065802b95ae00ae0c7802b884e00ae278802b95ca00ae24d802b967200ae24c802b871e00ae567802b877600ae06e802b812200ae451802b88ca00ae570802b819a00ae2d3802b8dca00ae2a6802b95b200ae073802b825a00ae01580e596b203962a180e58a9e03962ca80e5906e039615f80e5870e0396072823d87d208f61fc823d878608f6269823d8a8a08f6031823d8d6608f611e82ab837a0aae09582ab83d60aae432840e847b109c11ec4f1047b126c11ec465047b037411ec38f047b126411ec0cb047b2b5c11ecacf047b2ce411ec18f047b228c11ec0cd047b039c11ec12d047b153411ec02b047b153c11ec543047b2b9411ecb59047b20dc11ec507047b)))) (q (q (ReplayFast.packedGroup 6 0x93c12441b7871e06de56781b7911a06de57281b7812a06de0df81b7835e107200ecad7003b0f5c00ec63f003b2b6400ec24f003b06c400ec01d0491032e05580cb8bfa032e57080cb959e032e57280cb911a032e04a80cb92ce032e1c780cb920a032e56b80cb8ba6032e0e780cb8286032e06581b7889a06de21f81b7889e06de0db8209835e082649782098c3a082618a82098b1208265718209959a08264a282098792082644f849c836f08f40dbc5fd036f2b840dbc15d036f04640dbc513036f2b640dbc5e7036f0e240dbc5dd02c304640b0c23d02c32d7c0b0cacd02c3255c0b0c04102c32b8c0b0c4f502c30a140b0415d8e9a057656c815d849e05760d88490819702ac065c23d0197073c065c1430197087c065c1e301970464065c80101971ab4065c0e306d502ae5728978812b08f404acacf012b223404ac38f012b02ac04ac9cd012b0e3c04ac23d012b2b9404ac46d012b10ac04ac143012b087c04ac1cf012b0f1404ac7c9012b2b3404acacf012b223404ac0950197032c0aec11902bb0f240aec1e302bb1e0c0aecad702bb14bc0aec5c502bb05740dbc5c3036f1b540dbc0e3036f0a4c0dbc52b14c90576572815d855605762de815d89f2057632c815d908e0dda065c38f019708f4065cae5019711b4065c30101972b84065c42b0197050c065c21f0197073c065c3c501971f24065cacd01972b3c065c88d0197125c065c02b01970574065cad7019727e4065c1b70197170c065c6d501971b34065c6d70197032c104c5c50413082412cc52f09c1082656b8209959a08260f38209837a082610482598d5e09661e7825995e609662b0825989be09662a7871c8413038c40741b795ae06de11e81b7843e06de3e481b7959a06de57281b7959e06de1c781b78d5a06de35a81b78b7a06de27c81b78a1e06de41e81b7836e082629782098b8a082657982098caa082632c827a836f0e3c0dbc0e309a9057604a815d839e05761c7815d847a0576572815d88da0576215815d8286057610f815d959e0576446815d892e0576127815d82ba06de2e181b78daa06de071829282bb0f140aec59d02bb06c40aec24f02bb087c0aec7c902bb2b340aecae502bb1ab40aec5bd02bb14740aec4f902bb12440aec50f02bb28640aec83d02bb28fc0aec01d02bb2aac0aecaa902bb1eac0aec52f1175025611e809595ca025621580958286025610f8095839e02561e280958f920256566809595b202561eb80958d7202562e180958daa025604a815d823205761e4815d83d20576525815d837a0576391815d8b9605760718292812b0e3c04ac23d012b125c04acacf012b050c04ac21f012b10ac04ac46d012b073c04ac3c5012b1f2404acacd012b2b6404ac6b9012b170c04acae5012b1b5404ac0cb012b0c0404ace67012b2b8404acf63012b057404ac09515ad05760db8a6481972b94065c83d01972324065c73101972864065c0e30197032c551409595ca025610f8095878a02563e48095959a025656c80958d72025636a80959c2202566ec80959b3202566a2809580a6025600880958b7202564ff80959b52025636980959a260256159809593d2025668f80959a7202562d88095940202566d280958d12025634e80958d5602564fd80959b66025633e80958d360256354809593fa025672f80959ce602561eb80958d5e025628b809595c602561b680959d26025628a8095992a025628480958dae025636680958b86025640480958eae025678280958862025636c80959e8e0256276809581160256049809598d202562a280958b16025614a809586d2025617980959a02025636180959a3602564e780958b5202560ec80958726025617a80958d4a025600f80959416025617f80959cb602561b280959cde02562d280959d1602561208095868e02564f5809586aa025617d8095881e0256413809585b2025626680958e26025631b809584de02560e5809586fe02563ae809587ce0256104809582ba025612c809584b6025604a855f808e21ca2a2cc510a8b314c2a2c55f0ac913b610f84ed878a13b63e484ed959a13b656c84ed87ae13b635784ed81c6203a236c42b08db050c236c23d08db073c236cacf08db2734236cae508db087c236c3c508db1f24236cacd08db1e54236c88d08db117c236c46d09db13b42a2c9f90a8b0c7c2a2c9af0a8b15dc2a2c0f90a8b14a42a2c5610a8b14bc2a2c59d0e3914a63ca8529935e14a635685298a1e14a62de8529932a14a64c985298b8a2bca276c21f09db0f14276c7c909db2b34276c79509db2b5c276c01d09db093c276c1b109db1244276c5c309db1b54276c0e30525124635a84918e9a1512236cae508db117c236c79508db2234236cad908db0f5c236c33908db26c4236ca7308db2994236c9cf08db05a4236c09d08db2a74078442b95ca25e200ecad7003b087c00ec24f003b10b400ec42b003b0074236c1b108db0bb4236c63708db0f9c1cb41cf8286073e11e81cf843e073e56781cf911a073e57281cf871e073e05581cf814e073e48281cf89a2073e44381cf8352073e57081cf92f2073e23681cf8c0a073e27981ce88db00ac236c23d08db2b94236cacf08db2234236c38f08db02ac236c97908db24f4236c92f08db2b5c236c21f08db1ca4236c57708db1244236c1dd08db) (q (ReplayFast.packedGroup 6 0x73e34881cf95b2073e63481cf91f2073e1b481cf816e073e0d881cf8f3a073e56681cf84b6073e15981cf9a02073e69081cf9a72073e2d881cf9402073e6d281cf8d12073e34e81cf8d56073e4fd81cf8f46073e00f81cf85fe073e4a781cf9a6a073e2d681cf941a073e6d081cf8d02073e34d81cf8d52073e4fe81cf9cbe073e35b81cf886a073e34c81cf8d4a073e50581cf9cb6073e73a81cf86ca073e2d281cf868e073e1cf81cf9ec6073e21881cf93ce073e78281cf9012073e40a81cf85f6073e1aa81cf9b66073e2bc81cf93f2073a039c9d100e708f4039c3c500e70664039cad900e70d64039cacf00e706c4039c79d00e7084c039c31300e72c2c039cacd00e701cc12dcad304b724f42414073847a01ce04a807393a201ce1098073833201ce56c8073836201ce1898073878a01ce1ac8073961601ce566807392f201ce3ce80738d5a01ce28a8073992a01ce5678073939e01ce3158073874e01ce6348073849e01ce3d180739bb601ce6cc8073939a01ce7ba80739ec601ce1c78073886201ce1598073843201ce51f807388d601ce53e807381c601ce2e8807391ce01ce14980739c2201ce782807380e6096e0a8825b8c5e096e4f3825b9a26096e221825b9432073a10cc6b504332b6410cc1b10433093c10cc15d043320441244199959e0666446819995ca066610c8199812a066651e8199871e06664bc819990ae06660cc825b95ae096e220825b8f42096e4d7825b91b6140a0ccc21903331b4c0cccad3033308f40ccc21f03331b540ccc5c30333066412dc47704b7038c149419984320666369819995a6066611e8199812a066610f8199871e06664bc819990ae066636a81998b86066651e81998f0206664e68199939e0666071819991b6066614981998b960666127819884b3164c12f421995ca08661c78219812a08664bc821990ae086645a8219947a08663c08219847a08664e88219939a08661e2821992c608662df821995c6086610c8259959a096604682598a020966140825990fa0966476825982321ec210cc97904330e3c52d42098e2a2b320efce1103bf00440efc5b903bf27fc0efcd9903bf36a40efc9e903bf347c0efcd3903bf16c40efca0103bf36940efc68903bf376c0efc69d03bf1aac0efc9fb03bf19f40efc69b03bf1aa40efc9fd03bf397c0efce7303bf16ec0efc37503bf1a440efc73903bf32540efcc69133d06de0da81e680e301c456940cb95ca032e2e280cb8ed612d204ac09501971e34065c38f01970254065cacf019706dc065c90501972b94065c88d0197259c065cad3019708f4065cad701970864065c45101971114065c78101971e24065cad90197093c065c1b101971324065c59d019718ac065c489019702d4065c24701970b14149407180e2032a0e8c1330d6506de04a8a748287003c0a1cd450287014c0a1c011028716e40a1c9ff028736a40a1c6a102871a440a1c745028710e40a1c369028702dc0a1cd01028734840a1cd39028716c40a1ca01028736940a1c68902871a740a1c6ab028727ec0a1ce6702871ce40a1cd1b028734d40a1c5ad028728340a1cda102871a040a1c69b02871aa40a1c9fd0287397c0a1ce73028700040a1c809028719c40a1c69902871a940a1ca0b0287396c0a1c815028739bc0a1c2fb02873a2c0a1c355028706dc0a141cf801e073e6a281cf80a6073e00881cf8b72073e4ff81cf9b52073e35081cf8d22073e3a281cf8872073e1b481cf816e073e68081cf9a42073e69c81cf8b62073e50081cf9b4a073e34481cf8d3a073e35581cf93f6073e73381cf8e72073e68d81cf9a6a073e2d681cf941a073e6d081cf8d02073e34d81cf8d52073e4fe81cf9cbe073e73981cf8002073e40481cf803e073e17f81cf886a073e34c81cf8d4a073e50581cf9cb6073e40a81cf9cde073e17d81cf9d16073e20481b79cce06de57081b7901206de57281b7959a06de25781b7885e06de19b81b788be06de13d81b7895a06de26781b7813a06de1fe81b7955606de1358e7c82870d1c0a1c5a502870d940a1c2ff015731a4219409588a202565728095959e02564468095812a02ae1c780ab8156050e0df8143835e1072065c0f70e2502ae0a180ab847a02ae10f80ab839e02ae3e480ab959a02ae57280ab819602ae36a80ab8b8602ae56780ab911a02ae04a80ab92ce02ae1c780ab920a02ae56b80ab815606de08c81b7821e06de3ca81b783c606de18081b795c206de0e881b781c60a4a055c23d0157050c055cacf01570e3c055c09501572414055cae50157087c055c0cb01571b54055c5c301572b5c055c0ab036f093c0dbc0e3052502ae56780ab847a02ae44680ab828602ae0e780ab812a02ae57280ab815606de06581b7843e06de3e481b7959a06de1c781b7920a06de2e981b7803a06de35781b78a2e06de57181b7868a06de28a81b780c606de36a81b78b8606de56b81b7836e077e07181df843e077e14981df819e077e2e581df95b2077e51e81df8342077e3f8846683a3072c0ef41b795ca06de44681b7935e1232065c0ab01972b3c065c38f019708f4065c09501972414065cad701972234065cae50197174c065c1cf0197050c065c0cb036f02340dbcacd036f0aac0dbc1b703a30f5c0e8c63f03a300740e8cad903a310fc0e8c1d10413) (ReplayFast.packedGroup 6 0xcd41b5cd9906d706c41b5c32b06d7048c1b5c5d106d738441b5cc6906d73c141b5c80906d735141b5c07d06d70ab41b5c2c506d7133c1b5c8ad06d72a1c2544335871e0cd640583358f1a0cd61d8833592aa0cd62f88546860328fc25442ad9bb60ab656c82ad8f460ab63a282ad88720ab61b482ad816e0ab668f82ad94060ab62dc82ad93fe0ab66d482ad8d0a0ab634e82ad8d560ab64fd82ad9a020ab668d82ad9a760ab62d882ad94020ab66d282ad8cfa0ab634d82ad8d520ab64fe82ad9cbe0ab673982ad801e0ab634582ad8d220ab635b82ad933e0ab619a82ad855a0b1662882c598a60b1650882c58ab609c203ecddb00fb003c03ec68b00fb1a4403ecd4500fb2b6403ec7a300fb1d1403ec43900fb0da403ec0b700fb347c03eca0300fb16e403ec9ff00fb36a403ec68500fb1a7403ec6ab00fb27ec03ecd0100fb346c03ecd3b00fb16c403eca0100fb369403ec67d00fb1a6c03ec6a900fb27f403ece5f00fb1adc03ece7300fb000403ecf0500fb01f4162c99f058b001c029429785b201b2140c1cf009b0f3c026406d9b3201b6008806d8b7201b64ff806d9b5201b6342806d9bb601b634e806d8d5601b64fd806d95b201b63d1806d8e8a01b621c806d86d201b605b806d803e01b617f806d862201b6690806d9a7201b62d8806d940201b66d2806d8cfa01b634d806d8d5201b64fe806d9cbe01b6739806d801e01b61ba806d801601b6689806d8aea01b668d806d918a01b60368a4e839f17140e7c52d15e506661e281998f0206664b581998e9a06665668199823223b200acacf002b223400ac38f002b073c00acad7002b0c8400ac199002b0054140cad905032b94140cad705032b3c140c5c30503273c140c23d0503148c140c6d5050326bc140c9bd05032484140c26b0503141c140c8c1050322a40b4426b939a09ae1c7826b81c609ae149826b8b9609ae295826b8f1e1fe20e7cae5039f08f40e7c213039f06640e7cad9039f093c0e7c015039f170c0e7c6d5039f038c1494015959e00564468014832b14e40cacad9032b1e8c0cacddb032b36640cac5f3032b242c0cac7c9032b02840cacd1302871394477413781f204de56b8137855604de2de8137825604de38e81378aba04de2b086f2802b005457240a1802202862dc80a193fe02866d480a18d0a028634e80a18d5602864fd80a18e8a028621c80a186d2028605b80a19a3e028669c80a18b62028650080a19b4a028633e80a18d36028635480a193fa028672f80a19ce6028600f80a185fe028618880a19a36028669a80a18b5a028650680a19b42028633880a18d32028635280a19416028672d80a19cde028674580a18482028600780a18d16028600580a18e72028600080a1895e02863128194809b14243594015959e00562e480158b9e00562e280158ba200560718015871e0056026801595ae00561908015847a005604a801593a200562918015878a005649e801595a600563e48015959a00562bc801595c20056490801592f200561c4801593f200560cc801595b200563d180159bb600564e68015939e00567ba80159ec6005601580159e0a00560a1801588ee0056237801588d600562398015852600560ce8015834e00560e7801594e200565318015802a02860508137918204de4788137907a04de4d68137955a04de3d58137826e09ae579826b8ac209ae26f8554826f0f3c09bc509026f1acc09bc3c9026f204c2f440a1847a028623a80a188d6028629180a1959e028656b80a1939e02861c780a18056028628380a1826e155200ac3c5002b274400ac7c9002b2b3400acad9002b273400ac313002b262400ac249002b122400ac119002b03dc00ac109002b050400ac015014318fc050c0a104d702fc135c0bd04d71acc135c51704d7020c135c70904ed04de1e2813793a204de49e813795a604de3e48137959a04de26f8137808604de56b8137939e04de283813795c204de490813792f204de1c4813793f204de4e68137837a04de0dd8137930204de3968137953e04de3d5813789f204de2678137911604de41e813795c604de5798137879e04de28481378d6604de08c81378e1e04de4a68137883e04de04981378bd204de09b826b902e09ae14b826b809209ae19e826b910213f20e7cad7039f27e40e7c2ab039f16440e7c63f039f141c0e7c249039f06f40e7c981039f1cb40e7c0f9039f2a4c0e7c7730961050e2e48143992a050e2e881439c22050e49e81439a26050e490814395ae050e4fc81439b62050e4e881439b32050e4e68143939e050e218814393ce050e0a181cf8c4a073e49b81cf8962073e22f81cf947201ce47084fa809b2b94026c095009b01cc026c789009b3844026c791009b3254026c9d1009b08f4026c3c5009b0664026cad9009b0d64026cacf009b06c4026c79d009b084c026c313009b2c2c026cacd009b096c026c0f7009b2734026c109009b0e94026c979009b273c026c62b009b0e9c026c24f009b3dd4026c38f009b038c026c293009b0e7c026c151009b0504026c14f009b0534026cd13009b073c026c46f009b11ac026c323009b0844026c249009b091c026c579009b0134135c63f04d70144135c6b304d70b2421b41cf9bb6073e6cc81cf801e073e6a281cf8022073e2dc81cf93fe073e6d481cf8d42))) (q (ReplayFast.packedGroup 6 0x5162aa81458b9e051626f8145828a066e27c819b907a066e473819b91c2066e1f5819b8df2066e1e4819b8f56066e0268af2828b1e54091c04d0de5043e1c7810f847a043e00a810f8162043e24d810f88ca043e572810f9672043e401810f821e048e2e181238daa048e0718292821f08f4087c015021f1194087c49b021f0e3c087c0b1021f200c087cae5021f2b3c087c88d021f03cc087c499021f27e4087ca37021f24bc087c749021f169c087cad9021f0fec087cb39021f00ac087c335021f06c4087c7c9021f1674087c10f02472b34091c5c5024714bc091c04d0247173c091c6f3024713e4091c83d02472384091c9b3039d03ce05880f3959e03ce44680f395ca03ce3a480f3847a03ce00a80f388ca03ce24d80f3871e03ce05880f395ae03ce40180f395ca03ce59c80f381e6048e2e181238daa048e0718292821b15ac13840f3847a03ce00a80f388ca03ce24d80f3871e03ce05880f395ae03ce40180f38b4e03ce56c80f3959e03ce57280f387f603ce1f980f3967203ce0d880f3872e03ce19580f3824603ce079810d8f1a043619a810d87620436003810d8c0e04361c1810d8f720922079cad901e70d64079c14101e7038c079c5d1052502c611e80b1802a02c657280b1893202c623280b1967202c61c780b1945202c605880f3873e03ce4c680f38b8603ce36a80f3896a03ce079810d81c60436149810d8b96043647086f881e708f4079c01501e72b94079c0b101e72634079c46501e70e3c079c39f01e72874079cad701e7119c08640b1847a02c600a80b1893602c650e80b1939e02c656780b1911a02c657280b1893202c623280b1967202c61c780b1816203ce07180f381e605160a2819b8b86066e36a819b8526066e2e5819b8336098656c826184c209ae2b3826b8ab209ae208826b813a2032130c9cd04c31e3c130c45f04d5066e3c0819b86c6066e3fe819b8a0e22f20a2c0b1028b08f40a2c015028b2ce40a2c9d1028b0fec0a2c7c9028b2b340a2ca29028b27340a2cacf028b22340a2cae5028b11940a2c38f028b00ac0a2c51d028b18740a2c795028b264c0a2c995028b211c0a2c04d039d03ce05880f381c603ce11e80f3802a03ce59c80f393a203ce1fd80f38f9203ce56680f395ca03ce0798145828a066e2e1819b8daa066e3e08ad8828b08f40a2c015028b126c0a2c0b1028b28740a2c499028b11940a2c38f028b215c0a2c8db0e5d03ce00a80f3945203ce4e680f3959e03ce44680f395ca03ce23280f3871e03ce01580f38a3a03ce30e80f38f2a03ce4c980f3932a03ce423828081630054058ca1d016328a4058c23d01632734058c9cf01632744058c49901630fec058c40d01630fcc058c40b01631194058cb3901630e3c058cad7016302c4079c10d01e7172c079c24f01e71f5c079c3ef01e72b64079c09d01e71e04079410d847a043600a810d95ca043636a810d8b86043659c810d81c60a4a058cad701632b94058c61d01630664058c88b01632114058cad90163093c058c1b101630d64058c20b01630e5c058c32b016322e4058c14511d1025628380958f1e09ea00ac015012b0254058cad701632b3c058c38f1209000e1c78003821a000e56c8003959e000e01580038762000e53c80039502000e1f280038822000e57180038ab2000e4ab80038556000e31f800384da000e1248003848a000e13d8003837a000e0588003912a000a086c781021b0f5c086c3e5021b0aac086409595ca025611e8095812a066e1c7819b802a066e0cd8261927e09864018261842609862e182618daa09860718292835302340d4c1070a2505860d4816195b205860d8816195a605861c781618f1205861308161876205862488161916a0586124816182c217aa0d4cad303530e3c0d4c781035320840d4c3d703531d340d4c8b503530584358419b959e066e0d4819b812a066e572819b92f2066e00a819b871e066e0cd837f95160dfe54c837f89520dfe47384f886ef041c1bbc9e906ef344c1bbcd1f06ef34e41bbc5b106ef28041bbcda506ef1d141bbc43906ef0da41bbcd0106ef346c1bbcd3506ef16b41bbca0d06ef36841bbc68106ef1a6c1bbc6a906ef27f41bbc01f06ef0bfc1bbc43506ef1a641bbc6a506ef282c1bbce5b06ef399c1bbc01106ef16e41bbc9ff06ef36a41bbc68906ef1a741bbc6ab06ef27ec1bbce5f06ef39cc1bbc00f06ef1a841bbc00b06ef1ce41bbc81506ef27241bbc2fb06ef18dc1bbc40906ef00241bbc4af04f50db6007836d8d160db6348836d9a8a0db64f4836d9a3e0db6501836d8b720db64ff836d9b520db6342836d8d3a0db6355836d93f60db63a2836d88720db61b4836d9a020db668d836d9a760db62d8836d94020db66d2836d8cfa0db634d836d8d520db64fe836d9cbe0db635b836d80a60db6419836d9a6a0db6257836d8b5a0db6055836d941a0db617f836d9b420db61b2836d8ce212e20d4c23d035306a4109436b89a6021a0d4cacf035322340d4c015035306a41b5c38f06d713441b5c19b06d71d8c1b5c23d06d702541b5c93f06d7202c1b5cad906d70c5c1b5cc9506d715341b5c80306d724141b5cdb306d73dd41b5cf6306d710c41b5cae506d7279c1b5c96706d7221c1b5c92f06d72b4c1b5cd1306d72b841b5ce6706d7014c1b5c2b306d7) (q (ReplayFast.packedGroup 6 0x169c135c49b04d7200c135c12904d71e34135c3b104d729e4135c8b504d70f94135cae304d72b64135c1b104d70924135c39b04d70984135cae104d7150c213426195b209860d8826195d609861188261821e091a0cdcad7033713340cdc8b704ed04a66d98129847a04a6001812995d604a624c8129816204a62d381299bb604a66a2812995ae04a6159812993d204a624d812988ca04a61c78129862e04a664a812995b204a63d181298e8a04a621c812986d204a668081299a4204a650181298b7204a64ff81298b7604a63458129900604a64958129901204a621881299eca04a67ba812993ce04a67828129967204a66cc8129802a04a60d48129836204a66d4812987d204a61e18129878204a656681298d0a04a61918129841604a634e8129899a04a600581298eca04a604381299a7204a6057812989a604a62d88129920204a60288129940204a663481299c9a04a66d28129803e04a633e812985fe04a634d8129929e04a61b2812985e204a669a812993f604a62d681299cba04a650681298d6e04a66d081298ce204a634c812985ce04a64fe81299cb204a673a8129800204a607981298f1204a670881298d4a04a65058129902a04a672a812985f604a6738812986aa04a6745812992da04a61a381299cd604a62d281299cce04a64518d1281e72b64079c38f01e70ec4079c7df055502c66d980b1871e02c611e80b1800602c657580b1893602c624c80b188ca02c657280b1816203ce4c680f389f203ce0d180f3838a03ce41980f3840603ce07981299bb604a66a2812995ae04a6159812993d204a60e0812990ca04a668981299a3e04a650181298b7204a64ff81298b7604a63458129959e04a659c8129925604a61e2812988ce04a600a81298f1a04a62c8812993c204a6162812995b204a63d181298e8a04a6213812995c204a61188129899e04a6749812995c604a64a881299c9e04a6733812985a204a64048129886204a67b281299eea04a64f381299e0a04a638c812992ae04a63568129914a04a64ba8129992a04a606f8129850a04a60708129851204a621c812998d204a6708812986d204a600f81298d2204a6680812985fe04a637081299a3604a61b281299a7604a62d181298b6204a62d68129940204a650681299b5604a66d381298d0a04a633e81298d3a04a634d81298d5604a6354812993f604a64fe81299cba04a672c81299ce604a67378129800204a67458129848204a6202812993de04a635e81299d0a04a673e81299cf604a6413812985ba04a616a81298c6e04a609489088163029c058410f81260c3a079ca3d01e721a442b40b1847a02c600180b195d602c659c80b1878a02c63e480b1959a02c656b80b1816203ce11e80f3800603ce57580f3893603ce23280f3871e03ce12780f395b203ce42b80f392d603ce0e480f391ce1872058c23d0163000c058caeb01632ce4058c3c501631f24058cacd01631194058c38f016324ac058c49b01630054058c857016325ac058c1c90163239c30e401595ae0056575801595b200560d88015869200561ed839680072b3c001c38f00070054001c4650007102c001c40d00072b94001c00301632b4c058c8a301631b4c058c93d01631824058cae10163242c058c61d0163191c058cacd0163011418c4003959e000e11e8003802a000e446800395ca000e24c800387f6000e59c8003871e000e05880038b4e000e56c800381e6000e4fc80038e92000e51b8003925e000e087800381c6000e001819b8b86066e36a819b8d9a066e36b819b935e066e149819b8b8a066e2e5819b82f2066e295819b8df2066e3e4819b9472066e464819b959a066e13d819b8792066e319819b8f1e066e2b0819b95e6066e2848960800708f4001c015000702c4001cacf0007169c001cad900071744001c003033705e40cd4003847a000e00a80038936000e5728003959e000e44680038162000e1c7800388ca000e079800393f2000e51b80039276000e07180039672000e149800395c2000e49780038e92000e0cd80038f1a000e1f28003800609865718261857e098640c8196833738440cdc23d033700540cdcae503370e3c0cdcacf033722340cdc0f3033702c40cdc499033727e40cdca37033724ec0cdce670337169c0cdcddb033735140cdc749033724bc0cdc053033700440cdc5b9033727fc0cdc49b033711940cdc317033732540cdcad903371e8c0cdc745033710e40cdc369033702dc0cdc93d0337344c0cdcd1f033734e40cdc5b1033728040cdcdab0337043c0cdcdb103371a140cdc69d03371aac0cdc9fb033736640cdcda5033719f40cdc69b03371aa40cdc9fd0337397c0cdce7303372ce40cdc3fb03371f240cdcacd033716ec0cdc6a10337002c0cdc739033714e40cdc80903371d5c0cdcf47033710c40cdc6d903373c140cdcf75033700ac0cdcc690337007c0cdc2ff03370c440cdcd1b033734d40cdc5ad033728340cdcda1033719c40cdc69903371a940cdca0b0337396c0cdce6f03373a2c0cdc241033727ac0cdc145033722bc0cdc3eb033724dc0cdc27b0337267c0cdc4af03370bcc0cdc2d703370b4c0cdc669033739b40cdc2f503373a1c0cdc96903370e2c1ca4145911a05162e2814595ca05164fc8145946e051649781458e9205162a681458a0e) (ReplayFast.packedGroup 6 0x39668980e5837a039663480e5908e039641e80e591f203961b480e5816e039668f80e5940603962dc80e593fe03966d480e58d0a039634e80e58d5603964fd80e58e7203962da80e59472039649b80e584f603964a880e59a02039650380e58436039672780e59a36039626c80e59cba039669d80e58f5603963d680e59ce603962d880e58002039650080e59b4a039633e80e58a4203961b280e581ca0a42036c38f00db2b3c036c23d00db000c036caeb00db1264036c0b100db1744036ce1100db04a4036cdb100db3664036c00f00db1194036c49b00db2b94036cb3900db0f14036c7c900db2b34036c21900db376c036c68b00db1a44036cad900db1e8c036c74500db00ac036c27d00db399c036c53900db10c4036cf6500db3dd4036c9e700db3514036c6ad00db1454036cc9500db10e4036c36900db02dc036c06d026f071409bc1c1026f20cc09bc951026f24dc09bc865026f393c09bcd01026f344c09bc6e1026f348409bcd1b026f280c09bcd3b026f16e409bc5b1026f27fc09bca01026f36a409bcda5026f1a1409bc67d026f1a7409bc6ab026f27ec09bce5d026f39cc09bc001026f148409bc365026f0bfc09bcc69003d01b611e806d800601b6575806d967201b61e2806d8f9201b6566806d88ca01b6356806d8a2a01b664a806d893601b622c806d9d2601b6571806d80c601b6015806d871e01b6567806d893201b6058806d84fa01b6733806d95c201b6572806d843201b656c806d825201b66d8806d855601b62e8806d9c2201b629c806d925601b6404806d886201b67b2806d9eea01b64f3806d9e0a01b66a2806d80a601b609b806d8b9601b613c806d8e0601b601b806d864a01b620b806d87be01b6027806d859201b6634806d80da054e0a9824583d209160de82458e9e091651c827e826f04a409bc23d026f000c09bcaeb026f2ce409bc3c5026f1f2409bc0b1026f119409bc38f026f24ac09bc499026f126c09bc281026f04dc122c24505a716dc13d4245847a0916001824595d609162328245871e091649582458162091659c8245878a09163e482458252091614082459116091624c824595ca091656682458432091615582458c7e0916288824588b20916571824580560916567824584fa0916570824595b2091607c8245912a09160958245848a0656570819595d606561928195882e0656027819585920656167819580861f8209bc053026f0e3c09bc23d026f000c09bcaeb026f126409bc465026f126c09bcae5026f2b3409bc219026f2b6409bc6ad026f145409bcc95026f143c09bc02b026f2b3c09bc27d026f399c09bcae1026f36c409bc431026f3d9409bcf75026f279c09bcf05026f2ce409bcd45026f26b409bc985026f117c09bc137032b25d40cac289032b31a40cace1103290a061c78281847a0a06001828195d60a0624c828188ca0a065728281959a0a0610c828185560a0631f82818a220a0656c82818d5a0a0622c828195c60a06287828180560a06567828184fa0a065708281878a0a0659c828189f20a0630e828188be0a0613382818aee0a0609b8245867a0916087824589a609161408244826f2bac09bc325026f105c09bc3df026d0a0611e828180060a06575828189360a062328281871e0a062c88281959e0a0651f828194fa0a060bd82818a0e185213ecacd04fb2b9413ec84504fb109c13ec49504fb187413ec1c504fb17cc13ec52904fb158413e42198556086651e82198f4208660c182198cca2212094c23d0253000c094caeb02532ce4094c3c502531f24094cacd025302c4094c46502530e3c094c92b02532b94094c4990253126c094c12904332b6410cc24f04330d6410cc59d043306c410cc1190433042c10cc08b0433024c10cc6ad04332b8c10cc06304330864140c1c90503150c140c51d05031874140cae10503265c140c88b050308c4140c2ed050322e4140c24705030cf4140c05705030f6c140c56d050304bc140c37905030aec1774219847a08661e28219805608661c78219959e0866001821995d6086624d82198932086659c821988ca08664958219816208663e48219959a0866094821995b208661ac8219823208660d88219849e086615582198b22086610c8281947e0a0653e828182f60a06283828184fa0a06570828184620a06176828191720a064b780da84fb2b3413ecae504fb211413ec42704fb125413ec4e704fb187413ec1c504fb03e413ec89504fb14a4135c4c504d71fcc13e4129855604a65728129947a04a642b81298f4204a60c181298cca04a64428129839204a6473861c8163000c058caeb01630a04058c26b01630fa4058c0b1025308f4094c49b02530e3c094c12905a71e34169c3e505a72b8c169c46505a70ec4169c5a705a72b64169cad705a7200c169cb3905a706c4169c3c105a70924169c32305a70e6c169c4cd05a7109c169c0f314b10a060588281847a0a06001828195d60a0624d8281871e0a0609482818f1a0a061f2828195c60a06232828194f20a0645a828187620a062d3828195b20a0656b828190060a06572828196720a0600382818c0e0a062a1828187060a064a2828183620a06570828184920a06041828182e2066a135c38f04d7000c135c23d04d72bac135cb3904d71194135c92b04d72b5c135c0b104d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1e3c082879bb60a1e5be82879b320a1e007828780560a1e567828796720a1e232828789320a1e5728287871e0a1e4958287878a0a1e0a9828783fe0a1e0fe828783920a1e28e8287862a0a1e2a1828795c20a1e30e828791160a1e423828780ae0a1e6d882878d160a1e34882879d260a1e57182879cce0a1e00382878f220a1e64a828795b20a1e3d182878e8a0a1e21c828786d20a1e05b828781620a1e29c828790120a1e21882879eca0a1e7ba828793ce0a1e78282879a8a0a1e68982879a3e0a1e50182878b720a1e4ff82879b520a1e34282878d3a0a1e355828793f60a1e39c828798d20a1e00f828785fe0a1e18882879a360a1e69d82878b620a1e50082879b4a0a1e33e82878d360a1e354828793fa0a1e72f82879ce60a1e0008287949e0a0669682819a560a063b2828182e20a0613b82818fee0a0615a8a4c80af2b8c02bc99700af1f2402bcacd00af2b6402bcaeb00af093c02bc59d00af06c402bc23100af0a0402bc08b00af024c02bc08900af091c02bc33d00af0f6c02bc56d00af04bc02bc0db00af015c143c379050f0aec143c2ef050f018c143c05d050f0164143c6b3050f1304143c66b050f05bc143c4df050f04fc143c2870de5054e11e81538006054e57581539672054e036815396fa054e1e281538f92054e566815394c6054e05881538932054e1c7815395ca054e23281538522054e0a982b78f2a0ade27c82b791c213ea148c23d0523000c148caeb052301b4148ca63052302c4148c46505230e3c148cae505231264148c98d052313e4148c8e109f50a0656c828195d609ae0d8826b846222e20a9c23d02a7000c0a9caeb02a72ce40a9c49b02a701b40a9cb7d02a70f140a9c78902a738440a9c79102a732540a9c78102a7376c0a9cad902a7298c0a9c0b102a70e3c0a9c49902a720240a9c43102a73d940a9cf7502a7279c0a9cae502a73c140a9cacf02a7054c135c84504d7210c135cae104d7399c135cae304d73a4c135c19504d7238427d424599f2091667b82458c4e160a10ccd990433003c10cc011043316e410cc9ff043336a410cc6a104331a4410cc68504331a7410cc6ab043327ec10cc73904331d1410cc43904330da410cc0b704331f2410cc625043312bc10ccd01043302ac10ccd2104330bfc10ccd3904330d9410cc5b10433347410cca01043334d410ccda5043316b410cc67d0433283410cc69b0433368410cc6a9043319c410cc9fd04331a6410cce5f04331a9410cce730433282c10cc0010433396c10cc0b3043339bc10cc82704330b6410cce8b043325b410cc8c510a904a61598128832b36640cac00f032b35140cac053032b00440cac5b9032b27fc0cacda9032b1a840cac691032b1e8c0cac745032b10e40cac369032b02dc0cac7c9032b2b340cacae5032b26b40cac985032b117c0cac937032b12bc0cacd01032b02ac0cacd21032b0bfc0cacd39032b0d940cac5b1032b34740caca01032b36940cac689032b1a740cac6ab032b27ec0cac143032b344c0cac38d032b276c0cac36d032b0ac40cac2d9032b0bb46d84153847a054e001815395d6054e24d815380da054e3c481539c22054e3c081539bb6054e5be81539b32054e00781539a8a054e02981538022054e2dc815393fe054e6d481538d42054e348815388ca054e59c8153878a054e3e48153959a054e02681538f22054e64a815395b2054e3d181538e8a054e21c815386d2054e05b8153959e054e05881538a72054e1c781539256054e24c81539012054e21881539eca054e7ba815393ce054e57281539e0a054e015815389f2054e30e8153930a054e22f8153926e054e25781539a02054e05581539a42054e17f81539a72054e1b281538b62054e68e81539402054e69a81539b4a054e2d681538d12054e50681538d3a054e6d081538d56054e340815393f6054e34d81538d52054e4fe81539cbe054e35b815381ca054e73381539ce6054e09481539b62054e33881538d3204de3528137941604de72d8137902a04de17d813786aa04de1a3813798d20d9a094cae102532b64094c7a30253376c094cd99025314e4094caeb0253093c094c359025306c4094c231025331a4094c8b902530ddc094c3db025315b4094c12f02531914094c89102530844094c5690aa903964c980e5959a039627380e58b8a03962e780e58de603963aa80e58ac20396311826a80db029c036c23d00db000c036caeb00db126c036c46500db0e3c036c59100db0f14036c92b00db2b94036cb3900db2b3c036c02b00db1f24036cacd00db01b4072c1a301cb07fc072c1c901cb150c072c9dd01cb16f4072c6ad01cb1164072c51d01cb1874072c51501cb143c072cae301cb222c072c0e502532b64094c129026f038c4ba4129959a04a615f8129832a04a61388129893e04a62e286f281cb239c42b406d825201b66d8806d847a01b6001806d95d601b6232806d967201b61e2806d8f9201b6566806d855601b66cc806d801e01b61c7806d959e01b624c806d816201b62e8806d9c2201b629c806d886201b67b2806d893601b67ba806d93ce01b6572806d9a8a01b6015806d843201b613e806d95b201b66ed806d9cce01b63d1806d8d1601b6348806d80da039608c80e596be03962f980e58f2a039647d80e583d2039615b80e589f2) (ReplayFast.packedGroup 6 0x54e21c815386d2054e05b81539a02054e69081539a72054e2d881539402054e6d281538d02054e34d81538d52054e4fe8153801e054e50181538b72054e4ff81539b52054e35081538d12054e34e81538016054e73381538d56054e4fd81538e72054e570815385b6054e50581538d4a054e34c81538b56054e1a3815398d20d9a09bcacd026f1e2c09bc51703a103e673380f995c203e66ed80f995b203e64e480f9871a03e613b80f985620daa072c23d01cb000c072caeb01cb1264072c06d01cb169c072cddb01cb3664072c00f01cb3514072c49b01cb1194072c38f01cb0c5c072cc9501cb2b64072c7a301cb1d14072c43901cb0da4072c0b701cb02c4072c12901cb0f04072ca5301cb3404072cd2101cb280c072c5b901cb27fc072cda901cb1a84072c05301cb34e4072c5b101cb2804072cda501cb1a24072c69d01cb002c072cacf01cb14e4072c80901cb10c4072cf6501cb3dd4072c9e701cb2b94072cf0501cb228c072c84501cb1254072cd1301cb1874072cd1b01cb03e4072cd3501cb1e24072c5ad01cb3844072ca0d01cb1aac072cda101cb27ec072c68101cb1a6c072c6a901cb27f4072ce5f01cb232c072c6b701cb039409bcdb1026f19c409bc699026f1a9409bca0b026f396c09bc815026f0bec09bc355026f0d1c09bc5a5026f0d9409bc2ff026f31a400f40e5847a039600180e595d6039603680e58b4e039623280e5871e039656c80e58162039656780e595ca039624a80e5908a039630e80e5884e039601580e58352039656680e5809a0392094c23d0253000c094caeb02531264094c06d025302c4094cae50253126c094cb3902530e3c094c7c902532b34094c1370253054c094c12904331e5410cc2870791054e11e81538006054e57581538936054e13e81538f12054e708815395ca054e058815388ca054e1c7815380da054e18b8153992a054e24c81538b4e054e56c81539bb6054e59c81538f92054e0a982199cce086657082199b32086600782198f4608663a28219887208661b48219816e086656782198a7208664958219886208667b282199eea08664f382199a8a08660e28219838208661688219906608664328219926e086610382199a26086668082199c9e086668f82199a36086650182199a7608662dc82198b6208664ff8219940208666d482199b4a086635082198d12086634882198d3a086637082198d5608664fd82199cba08667398219800208660ca82199b62086633e821998d208665228520832b2b640cacaeb032b093c1354129847a04a6001812995d604a624d812984fa04a63c481299c2204a65728129826e04a642181299d2604a65718129816204a62328129871e04a60368129862e04a664a8129893204a62d3812995b204a66ed8129967204a63e4812982a604a6733812995c204a63d18129925604a64048129886204a67b281299eea04a64f381299e0a04a656781299a8a04a6015812980a604a60ca81298a3a04a609482199b62086610c829184f60a1e1f582879472214a13ec23d04fb000c13ecaeb04fb04dc13ec49b04fb119413ec38f04fb01b413ec8e714f104de0588137847a04de001813795d604de24d813788ca04de1c7813780da04de18b8137992a04de24c81378b4e04de56c81379bb604de59c81378f9204de0a981379cce04de56681379b3204de00781378f4604de3a28137887204de1b48137816e04de56781378a7204de4958137901204de21881379eca04de7ba813793ce04de57281379e0a04de6a28137805604de27c81378c3a04de4c68137930a04de22f81378f2a04de0298137926e04de2578137802204de6808137815604de2dc81379a4204de17f813793fe04de69c813786ca04de6d481378b6204de68e81378d4204de50081379a6a04de6d281378b5a04de3448137941a04de34e81379b4204de00581378d0204de34d813785e204de4fd81378e7204de07c81378f1204de7088137825204de35481379b6204de4fe81378ce204de72f81378d3204de739813681f3117c07cc98d01f30e3c07cc3b101f32a0407cc57701f303e413ec15d04fb2a1c13eca8f09b1054e6cc8153801e054e3d181538e8a054e21c815386d2054e05b8153959e054e29c8153847a054e001815395d6054e24c81539012054e1c781538862054e7b281538936054e7ba815393ce054e782815388ca054e6a281538056054e4518153884e054e13e81539a26054e0e281538c4a054e25781538f12054e68f815380a6054e68081538156054e70881539406054e69c81539a36054e17f81538b72054e2d881539a6a054e1b2815393fe054e50081538b5a054e2d281539b52054e6d28153941a054e1a381538d42054e34481539b42054e2d581538d22054e34e81538d02054e1b881538d32054e35581538d52054e352815393f6054e4fe81539416054e72f81539196054e72d81538d6e054e40a815385f6054e634840880db02c4036c23d00db000c036caeb00db2b94036c46500db2ce4036cacf00db0e3c036c02b00db0f14036c06d02a72df40a9c7c902a72b340a9c153050f07fc143c1fd050f0724143c51d050f1874143c847050f0a1c148c4e50523194c148c4c105231864148c509052317143794287847a0a1e001828795d60a1e24d828780da0a1e3c482879c22)) (q (ReplayFast.packedGroup 6 0x16c4018ca0100633694018c68900631a74018c6ab006327ec018c00f00631a84018c6910063399c018cae100632bac018c92b00630acc018c24f006306c4018cd010063346c018c10500630f0c018cc690063007c018c2ff006303e4018c38d006306cc018c2b100633a4c018c031025322c4180410595c204166cc810595b204163d181058e8a041621c810586d204166ed8105832a0416634810594262722072cd9901cb0e3c072cacf01cb08f4072c00301cb2bac072c49b01cb1264072c0b101cb1744072ce1101cb1194072c06d01cb0c5c072cc9501cb169c072cad901cb1e8c072c74501cb10e4072c36901cb376c072c53901cb24ac072c80901cb10c4072cf6501cb3dd4072c9e701cb2b94072cf0501cb3514072c12901cb0fe4072c3c101cb257c072c0e5020b04140a9cae102a7399c0a9c15302bb26a40aecacd02bb17cc0aec79502bb17e40aec83302bb0a1c0aec27b02bb081c0aece4f02bb0e340aec2ff02bb31a400f415395ca054e27c81538f2a054e4ab827c820b0394082c38f020b2b3c082c23d020b000c082caeb020b126c082c499020b02c4082c5d1020b3844082c06d020b169c082cddb020b3664082cd45020b1194082c317020b3254082cad9020b1e8c082c745020b10e4082c369020b02dc082c129020b0f04082ca53020b3404082cd21020b280c082c5b9020b27fc082cda9020b257c082cd39020b16c4082ca01020b3694082c689020b1a74082c6ab020b27ec082c00f020b1a84082c691020b2024082c431020b3d94082cf75020b279c082cf05020b228c082c427020b344c082c5f3020b04140a9cd1b02a72b340a9c6c502a734d40a9c1a902a702ac0a9c5ad02a736c40a9c2ff02a728340a9c67d02a70d940a9cda102a71a6c0a9c5a502a719c40a9c6a902a70d1c0a9c69902a727f40a9c35502a71a940a9ce5f02a7232c0a9c2fb02a7282c0a9c6b71455039611e80e58006039657580e58932039603680e58b4e039656c80e5825203961e080e592be03966cc80e5871e039656780e58936039605880e58ba2039670880e588ca039618b80e5992a03963d180e58e8a039621c80e586d203966ed80e58a72039640480e5886203967b280e59eea03964f380e595ca039678280e59a8a03960728153838a054e0e08153884e054e419815390ca054e7338153840e054e7278153942a0e32072c0b101cb000c072caeb01cb04a4072c3c101cb294c072c3f901cb3664072c38f01cb2b3c072c23d01cb126c072c49901cb1744072ce1101cb01b4072c5a701cb1194072c92b01cb10c4072cf6501cb3dd4072c9e701cb2b94072c0e502a707440a9c15302bb2b840aece6702bb26a40aecdb102bb2b340aecc6902bb35140aec05302bb0c5c0aecc9502bb2b640aec7a302bb1d140aec43902bb0da40aecd0102bb14e40aec01f02bb0bfc0aec36502bb34740aecd3502bb16b40aeca0d02bb376c0aec00f02bb02dc0aecd2102bb280c0aec5b902bb27fc0aecda902bb1a840aecd3902bb16c40aeca0102bb36940aec68902bb1a740aec00b02bb19f40aec69b02bb0bc40aec9fb02bb1ce40aecae502bb210c0aece9302bb2b8c0aec80902bb3c140aec6a902bb27f40aece5f02bb39cc0aec15d02c314740b0c99f02c3344c0b0c0e702c321940b0c2a302c312bc0b0c2db02c30d9c0b0ca0b02c30d1c0b0c6a502c3368c0b0c5ab0d310576572815d935a05764c2815d82860576689836c82a703940a9cae102a708f40a9c00302a72bac0a9cae502a707440a9c84302a72b8c0a9c95702a73a4c0a9c49902a701b40a9c5a702a7376c0a9cd9902a7003c0a9cd4502a7126c0a9c46502a70e3c0a9c31702a732540a9cad902a71e8c0a9c74502a710e40a9c36902a702dc0a9c0b102a704a40a9c3c102a7294c0a9cd0102a734840a9ca0302a716e40a9c9ff02a736a40a9c6a102a7014c0a9cd3902a716c40a9ca0102a736940a9c68902a71a740a9c00b02a70f0c0a9cacf02a714e40a9c92b02a720240a9c43102a73d940a9cf7502a7279c0a9cf0502a72ce40a9c24f02a706a40a9c16102a714740a9c15d02a71e240a9cc6902a7007c0a9c2ff02a7253c0a9cd3502a716b40a9ca0d02a736840a9c68102a71a6c0a9c15305233844148c2f1052327ec0d9415394a6054e18b8153992a054e29c815395ca054e073815390ca054e1518153895e054a0d9cad9036706c40d9ce6703672b840d9cd990367376c0d9c0f90367276c0d9c38d036706cc148c2d905230ac4175415d871e05761d8815c82c308f40b0c00302c32bac0b0c49902c3169c0b0cad902c306c40b0c24f02c32b840b0c05302c336640b0c49b02c311940b0c38f02c30c5c0b0cc9502c31e8c0b0c74502c310e40b0c36902c320240b0c43102c33d940b0cf7502c3279c0b0cae502c33c140b0cacf02c335140b0c9ad02c326140b0c45f02c3050c0b0c2a302c312bc0b0c161052302ac148ce1105230bfc07c41d180da074611e81d18006074657581d18936074623281d1959e07461c781d189f207460e8827d95c609f6458826b89520866546821996d223c20e8c0e503a311940e8c38f03a302c40e8cacf03a32b940e8c4f903a326540e8c99303a32b840e8c02b03a3255c0e8c04d03a3173c0e8cb69039d054e3c481539c22054e6cc81538e8a) (q (ReplayFast.packedGroup 6 0xc624c8031816200c62e880319c2200c60368031862e00c664a80318b4e00c656c80318f4600c63a28031887200c61b48031816e00c66ed80318a7200c64958031901200c621880319eca00c67ba803193ce00c67828031967200c66a280319a2600c668f8031940600c62dc803193fe00c66d480318d4200c634880318062015e69680579a56015e3b280578cb6015e0b880578cd6015e3fb805784ee015e6808057856a015e68d80578dc2015e69d80578b62015e50080579b4a015e34480578d3a015e355805793f6015e02b815d87f205764d4815d98d2057600f815d85fe05761b2815d8b4605762d6815d941a05766d0815d8d02057634d815d8d5205764fe815d85b60576505815d8d4a057634c815d8b5605761a3815d86be0576217815d866e0576251815d8b8a2bca02bc38f00af08f402bc00300af2bac02bc46500af039402bc54300af399c02bcacf00af126c02bc49900af02c402bc5d100af384402bc06d00af169c02bcddb00af366402bc00f00af351402bc31700af325402bcad900af1e8c02bc74500af10e402bc36900af02dc02bcd1300af347c02bca0300af16e402bc9ff00af36a402bc6a100af1a4402bcae100af2ce402bcf0500af10c402bcf6500af3dd402bc9e700af202402bc53900af001c02bcae500af008402bc84300af2b8c02bce9300af00c402bc76500af34b402bcd2b00af05c402bc27700af0ad402bc6e100af1fdc02bcd0100af346c02bcd3b00af16c402bca0100af369402bc68900af1a7402bc6ab00af27ec02bce5d00af39cc02bc00100af19ac02bc65b00af255c02bc83d00af211c02bc92b00af00ac02bcc6900af007c02bc2ff00af0d9402bc5a300af16b402bca0d00af368402bc68100af148402bcdb100af15b402bc891039d00c618b8031992a00c656c80318f4600c63a28031887200c61b480319bb600c657580318062015e1e18057942a054a018cc69006100860368021847a0086001802195d6008624d802188ca00865678021871e00860948021916200865718021847a0086001802195d6008624d8021871e0086567802188ca008624c802180da00860948021916200867498021916a008605880218ba2008670880218b4e00866ed80219b32008600780219a8a008618b8021992a008656c80218f4600863a28021887200861b48021816e00860728021837e00862f080219a26008668f8021940600862dc802193fe00866d480218d420086348802195ca008627c8021932e00862a180219cce00865708021800e008629c8021925600864048021886200867b280219eea00864f380219e0a008659c8021821e00866348021803e008617f80218622008668d80219a7600862d88021940200866d280218d12008634e80218d5600864fd80218e72008602b802187d200860a980219a5a008669580218eca00860b880218fee008613b802186ca008615a80218b46008672e80218b5a00867398021941a008600080219b42008634080218d36008629080218d5200866d8802193fa00861278021836200860d48021899a008616d80219cb200861bc80218422008650580219cde008602880218d4a008674580218482008634c8021880a00862d5802193de00861a380218d7a00861af80219d0a008619b802185b200820a9cd9902a702dc0a9cd1302a7347c0a9ca0302a716e40a9c9ff02a736a40a9c31102a7346c0a9cd3b02a716c40a9ca0102a736940a9c68902a71a740a9c6ab02a727ec0a9c00f02a71a840a9c69102a7399c0a9cae102a727240a9c38d02a7276c0a9c2b102a7209c0a9c2d902a709dc0a9c26f02a7022c2cd4057871e015e5678057847a015e001805795d6015e24d80578932015e05880578ba2015e708805780da015e2d380579bb6015e6cc8057801e015e6a2805788ca015e18b8057992a015e56c80578f46015e3a280578872015e1b48057816e015e0728057837e015e2f080579a26015e68f80579406015e2dc805793fe015e6d480578d42015e34880578a86015e73380578a72015e59c80579256015e57080578252015e45a805798d2015e00f805785fe015e18880579a36015e69d80578b62015e50080579b4a015e34480578d3a015e355805793f6015e39c805792ae015e45880579d26015e30e805783ae015e572805789f2015e4cb8057800e015e40480578862015e7b280579eea015e4f380579e0a015e01580578f92015e01880579a5a015e69580578eca015e0b880578fee015e13b805786ca015e15a80578b46015e72e80578b5a015e7398057941a015e00080579b42015e34080578a42015e6d88057849e015e1308057899a015e1ed80578ada015e1d8805786f2015e15e80578cfe015e02b815389c61302018cddb00633664018c31700633254018cad900631e8c018c745006310e4018c369006302dc018cd130063347c018ca03006316e4018c9ff006336a4018c01f00630bfc018c3110063346c018cd3b006316c4018ca0100633694018c68900631a74018c6ab006327ec018c00f00631a84018c6910063399c018cae1006300c40a9c9db02a736c414b412984d613e2018cddb00633664018c31700633254018cad900631e8c018c745006310e4018c369006302dc018cd130063347c018ca03006316e4018c9ff006336a4018cd390063) (ReplayFast.packedGroup 6 0x34ec072c5b901cb16c4072c9ff01cb2804072cda901cb3694072c6a101cb1a24072c69101cb1a74072c6ab01cb27ec072c73901cb0494072cdb101cb19f4072c4bb01cb39f4072c0e502bb1a3c0aec67702bb12dc0aecd2d02bb036442f40e595ca039636a80e59c2203966cc80e59a8a039636980e59a26039656680e589ce039603680e58a72039663480e591f203961b480e5816e039668f80e5940603962dc80e593fe03966d480e5911203964c880e5992a039600f80e585fe039618880e59a36039669d80e58b62039650080e59b4a039634480e58d3a039635580e593f6039600780e58d42039634880e5908a03962e280e58dae039636680e59012039621880e59eca03967ba80e593ce039678280e58b220396072815d94fa0576380815d9472057625a815d926e0576491815d80a60e12092cd99024b0acc092c359024b0e14092c0f7024b04241d240cb878a032e01d80cb8056032e1c780cb847a032e00180cb95d6032e24d80cb8932032e23280cb95ca032e01080cb9672032e3e480cb959e032e56680cb89ce032e03680cb8162032e6ed80cb8f46032e36980cb8b86032e03780cb8196049628b8125959a049606581258a2a049664a81258d1e049629c812598d20496509812481972b34065c4e701972b94065c84501971b5c065c6cd019712dc065c4c101971fd4065412595ca049636a81259c2204966d881259b3204966a281258da604966898125959a0496273812580da049629c812598d2049647c812586d2049605b81259a3e049650181258b7204964ff81259b52049634281258d3a0496355812593f6049618881259a36049669d81258b62049650081259b4a049600781258d1604963488125908a04964448125886204967b281259eea04964f381259e0a04962c8812581ca049653e81258e02049647881259472049625a812595120496548812590ea04963fa8125824a1312072ce9301cb0f14072cd9901cb1b54072ce1101cb1b4c072c80901cb3514072c17b01cb2984072c33301cb27c4072c35301cb236c072c4fb01cb2634072c98501cb264c072c05301cb07dc072c33101cb39f44ed406f95d601be1c3806f832a01be03780e5825e03962b680e585860592058c23d0163000c058caeb01632ce4058c7c901630084058c38f016308f4058c00301632bac058c4650163126c058c4990163215c058c8b5016328f4058c94b01631e04058cacf01632b34058c4e701632b94058c6d50163170c058cb39016300ac058c0e30163236c058c293016313ec058c2350163117c058c761019d01b656c806d8f0201b651e806d86c601b63d0806d8b1e01b62c0847c807708f401dc00300772bac01dcb3900770f1401dc7c90077008401dc49b0077119401dcad7007736cc01dc2b3007702c401dcad9007700ec036c78100db28f4036c06d01cb16fc74940b195ae02c611e80b1800602c657580b195ca02c659c80b1804202c636a80b18b8602c612780b181c60a4a01dcacf00772b3401dc4e7007708f401dcd990077000c01dcaeb00772b9401dc6d50077384401dc6d30077344c01dc6d700771b3401dc4990077202401dc38f007710c401dcf650077126c01dcf750077279c01dcf050077119401dcd45007700ac01dcad900771e0401dca3d00770d8c01dc58f0077252c01dc2c50077325401dcc69007501b656b806d856601b66d9806d847a01b6001806d95d601b6572806d967201b61e2806d8f9201b6010806d8daa01b62e1806d870e01b6118806d80da02c612780b181c60a4a036c89d00db08f4036c00300db2bac036cae500db1b54036ce1100db3664036cd4500db1b4c036cd1300db27a4036cd1f00db280c036c5b900db27fc036cda900db003c036c68500db0dd4036c69100db2b3c036cacd00db139c036c49b00db165c036c3c500db1264036c80900db0e3c036c43100db3d94036cf7500db279c036cf0500db1194036cb3900db00ac036cad900db3764036c81f00db28f4036c85700db163c036c69d00db34e4036c94b00db22d4036c6ab00db16c4036cc9500db043c036c9fb00db2804036c39300db3974036cda500db1d14036c6b700db19f4036c43900db1a6c036c36900db1aa4036cd0100db27f4036cd1b00db0764036c6a500db282c036c0b300db0b64036c53d0111008611e802180060086575802195ca008624d802188ca00861c78021816200860368021804203963c680e594f2039601880e58c0e03962f880e588be039647384f8806308f4018c00300632bac018c49b00630e3c018c46500631534018c78d006329e4018c8af00630f94018cae300632b94018c02b006325fc018c72900631b9c018c27100630afc018c0e3032d00862328021871e008607280218a8600865708021804200c6305803183e200c64ab854080430e3c010c23d0043000c010caeb00431194010c0e50043150c010cae10043126c010c06d00431534010c0b100432b94010cacf004300ac010c0210063210c018cae30063255c018c03102bb24cc0aec4e502bb1c2c0aec7d902bb141c02bcb690aa900c61c78031847a00c6001803195d600c6232803181ca00c62a1803195c200c65728031804200c6421803195c600c64ab80319d2600c641e8031908e00c67338031800e00c66cc8031801e00c656780318936)))) (q (q (ReplayFast.packedGroup 6 0x3664050c00f014323e4050c369014302dc050cd1f0143280c050c5b9014327fc050cda901431a84050c69101431e8c050c01f01430394050c84301430f14050c7c901432024050c02b01430bfc050c3110143346c050cd3b014316c4050ca0101433694050c68901431a74050c6ab014327ec050c739014303bc050cdb1014319f4050c69b01431aa4050c9fd0143397c050ce7301430004050c0f70143267c050c0a1025f24dc097ce91025f171c4ed40f795ca03de36a80f79c2203de36980f79a2603de69680f79a5603de02980f78cda03de4c680f7926e03de39880f786ca03de10380f79c9e1482050cacd0143145c050cddb014314e4050cd9901431b54050ce1101431b4c050cd130143170c050c8090143267c050c0a101ef294c07bc93701ef117c07bc10901ef28e407bc98701ef16fc07bc4c101ef19dc07bc81d0bd103be57580ef95c203be1c380ef832a03be08280ef85a2014a072cc6901cb0e3c072cd4501cb08f4072c00301cb2bac072c49b01cb1264072cb3901cb1194072cae501cb10c4072cf6501cb3dd4072c9e701cb0084072c5c301cb1b54072c6d301cb344c072c03b01cb2b84072ce6701cb2b3c072c06d01cb14e4072cf0501cb3844072c0ab01cb020c072c38701cb0f14072c02b01cb0394077c1a301df001c077c1fd01df03bc07bc5c9192903be47c80ef86d203be3d180ef803e03be74980ef95c603be6ed80ef8f9203be56680ef9b3203be68980ef8b8603be40480ef9e0a03be6a280ef85fe03be05680ef9a5a03be69580ef8eca03be33c80ef82e203be13b80ef8fee03be26080ef890203be09780ef9b6201f2072c53901cb23e4072c36901cb1e8c072c01f01cb3a4c072cae301cb376c072caeb01cb2b84072ce6701cb0f14072c7c901cb1b54072ce1101cb1b4c072c80901cb3514072c0b101cb0394077c0ad01df0bfc077c5c91929039656680e58b86039669680e592be039633c80e5821203964c384c081630f14058c18101630cbc058c5b30665020e1e280838f92020e56680839c22020e3c08083903e020e51e808390ae020e3d080839296020e2df8083916a020e0bd8083992a020e57180839d26020e087808398d2020e04180b1895e02c621780b1866e02c625680b081073664041c011010716e4041c9ff010736a4041c00f01071e8c041c745010710e4041c369010702dc041cd1f010734e4041c5b101072804041cda501071a24041c37501071a44041c01f01070bfc041c3110107346c041cd35010716b4041ca0d01073684041c68101070dcc041c6ab010727ec041c739010710d4041c37101071aa4041c9fd0107397c041ce7301070004041c80901073c14041c30501070394041cdb101071484041c6dd01071a94041ca0b0107020c05940e59b32039600880e58b7203964ff80e59b52039600780e58f4603963a280e5887203961b480e5816e039668f80e59a7203962d880e5940203966d280e58d1203961ba80e58d22039600f80e585fe039618880e59a36039669a80e58b5a039650680e59b42039634080e586e6039635580e593f6039639c80e5886a03961b880e58d5203964fe80e5856603961ac80e58b3a039620480e581ee039608480e5811603961b780e5941e0ae2065cacd019712bc065c42f01970cdc065c45f019712b451a40ab878a02ae3e480ab901202ae56c80ab9bb202ae3c080ab903e02ae51e80ab90ae02ae3d080ab929602ae2df80ab916a02ae0bd80ab992a02ae57180ab9d2602ae08780ab872602ae3a280ab887202ae1b480ab815a02ae17f80ab8156032e25780cb885e032e07780b18afe1ff2056cd99015b0044056c5b9015b27fc056cda9015b344c056c0b7015b347c056cd39015b16c4056ca01015b3694056c689015b1a74056c6ab015b27ec056c00f015b1a84056c691015b0c44056c38d015b346c056c9db0107209c041c2d9118901b6575806d870e01b61e2806d95ae01b66d9806d856601b6118806d80da020e12780838362020e1ac80838b3a020e17680838526020e00a808381ee020e0848083815e020e0628083818e020e3c08083947a020e0cd80838b7e020e041824c80db3664036ce1100db2b64036c78100db28f4036c36300db215c036c94b00db16fc036c8b500db05ec036cc9500db2b8c036c10f00db0b14036cc69052900ee11e803b800600ee575803b967200ee1e2803b8f9200ee566803b95ca00ee010803b8dae00ee232803b959e00ee1c7803b805600ee444803b908a00ee273803b8b8a00ee01d806d83fa01b60e4806d8f9a01b63ff806d898a01b6398806d8a1201b605686f280770e3c01dc23d00772b3c01dc00300772bac01dcb390077126c01dc0210077170c01dcae500771b5401dc3c500771f2401dcacd0077165c01dc02b0077126401dc4650077139c01dc03b00db01b4058c5c901630574058c7a3016302c4065c0cb01cb376c072ce6501c90576071815d8efe06da072ce9301cb2b94072cacd01cb139c072c06d01cb14e4072c5c501cb0f14072cd9901cb003c072c6d501cb3844072c6d301cb344c072c6d701cb1b34072c80901cb10c4072cf6501cb3dd4072c9e701cb3c14072cd4501cb31a4072c99101cb23e4072c01f01cb3254072c36901cb0bfc072c0b701cb0c44072cd1f01cb346c072ca0301cb) (q (ReplayFast.packedGroup 6 0x1be11e806f807601be2d3806f95b201be24d806f871e01be232806f862e01be572806f804201be36a806f8b8601be59c806f80de01f6498807d85fa01f6385807d959a01f63e2807d820e01f6046807d95c601f60f5807d81c606d2037c23d00df000c037caeb00df2b94037c02100df1b54037ce1100df1264037c03b00df169c037cddb00df3664037c00f00df3514037c6d300df344c037c49b00df1194037c38f00df0c5c037cc9500df2b64037c7a300df1d14037c43900df0da4037c0b700df347c037ca0300df16e4037c9ff00df36a4037c6a100df1a44037c01500df0f04037c95f00df34e4037c5b100df2804037cda500df1a24037c69d00df1aac037c9fb00df01bc03eca5300fb340403ecd1b00fb34d403ec5ad00fb283403ecda100fb1a0403ec69b00fb1aa403ec9fd00fb397c03ec6b700fb232c03ecacf00fb14e403ec5c300fb202403ec43100fb3d9403ecf7500fb279c03ecf0500fb2ce403ecc6900fb007c03ec2ff00fb0d9403ec43500fb169403ec69900fb0d1c03ec6a500fb282c03ece5b00fb205403ec2fb00fb0d5403ecdb100fb200c03ec0e3052501be11e806f800601be575806f807601be572806f804201be36a806f8b8601be24d806f88ca01be59c806f871e01be56b806f900601be0718292802b08f400ac003002b2bac00ac49b002b119400ac38f002b00ec00ac317002b325400ac499002b169c00acad9002b1e8c00ac745002b10e400ac369002b376c00acd99002b2b9400ac021002b1b5400ace11002b1b4c00acd13002b1b5c00ac5c3002b202400ac431002b3d9400acf75002b279c00acf05002b2ce400acacf002b351400ac02b002b1f2400acacd002b01bc00acae1002b399c00ac387002b005403ec53900fb037403ec1a300fb001c03ec0e500fb0f9403ec84300fb22c403ec51700fb1f5403ec67700fb130403ec4c300fb20b403ecd2d00fb120403ec98700fb036403ec10500fb00a403ecc6900fb36c403ec01f00fb01f4077c2ff01df0e34077ce4f01df0554077c5c50489039656780e5871e039611e80e58006039657580e58936039659c80e588ca039624c80e58b4e03961c380e5802a039629c80e595ca039601080e58daa039670880e59bb603966cc80e5801e03966a280e58da6039668980e5862e039664a80e595b203963d180e58e8a039621c80e586d2039605b80e59a3e039650180e58b7203964ff80e59b52039635080e58d22039640480e5886203967b280e59eea03964f380e59e0a039657180e59d26039663480e5803e039617f80e58622039605680e59a36039669680e59a5603963b280e59a76039633b80e582e203963fb80e584ee03962d880e58762039653c80e586ca039615a80e59402039645a80e58b46039637080e59b4a03962d680e58d12039650680e58d3a03966d080e58d56039634080e593f6039672e80e59ce6039600080e58a4203966d880e59006098206ec53901bb2bac06ecae101bb0e1c06ece6701bb1b4c06ecd1301bb325406ec6d501bb384406ec5c301bb202406ec0ef01bb36c406ec0a101bb0f9406ec8b101bb19dc06ec3eb01bb34b406ec93703bd028673380a195c2028664a80a195b202863d180a18e8a028621c80a186d202866ed80a19c22028668980a195c6028674980a198d2028600f80a185fe028605680a19a5a028669580a192be028633680a182de028608480a1926e02860ad80a183d2028602380a1807e028611380a18526028606f80dc802b2b5c00ac803002901be11e806f800601be575806f967201be3e4806f959a01be572806f804201be36a806f9c2201be24c806f807601be2d3806f9bb601be6cc806f801e01be6a2806f8da601be689806f893601be232806f871e01be18b806f992a01be56c806f8f4601be3a2806f887201be1b4806f816e01be68f806f940601be2dc806f93fe01be6d4806f8d4201be348806f8a9a01be36b806f8d9a01be2e1806f9eea01be7b2806f886201be36c806f8d9601be404806f93ce01be7a3806f9e0a01be567806f805601be3be806f8b2e01be2cc806f8b8a01be0ae806f858a01be749806f98d201be00f806f85fe01be188806f9a3601be69d806f8b6201be500806f9b4a01be344806f8d3a01be355806f93f601be03780a195ae02866d880a18cfa028634d80a181c6028635480a1852602864fe80a18b96028672f80a19196028606580a18d6e028600080a1860a02862d180a18b5a028650680a19b42028633880a18d32028635280a19416028672d80a1902a028615280a185f6028649b8a3080df1f24037cad900df1e8c037cddb00df344c037c06f01433994092403b847a00ee001803b95d600ee572803b804200ee36b803b88ca00ee59c803b959e00ee1c7803b805600ee1e2803b8f9200ee566803b81ca00ee421803b916200ee28b803b807602860fe80a18392028626080a18986028641680a1896a028626f80a181b202862e286f280772b3c01dc5c90077325401dcc69007708f401dc00300772bac01dcae50077008401dc6d50077384401dc38f0077351401dc49b0077126401dcb390077119401dc43100773d9401dcf750077279c01dc5c300771b4c01dcd13007700ec050cae10143399c050cacf014301b4050c53901433c14050c0ab0143020c050cddb0143) (ReplayFast.packedGroup 6 0x202402acf0500ab0bfc02ac99f00ab0d9402acd2d00ab2954695403b959e00ee2e4803b80aa005611e801580060056575801595ca005601080158daa005670880158da6005624c8015901200561c78015886200567b28015893600567ba801593ce0056782801588ca005659c8015959e00566a28015802a00ee343803b8cea00ee2c8803b9a5a00ee01d806d862e01b62d3806d94f201b6540806d87ca01b664a806d95b201b66ed806d916a01b6457806d947201b6571806d9d2601b63d1806d858a01b63a2806d887201b61b4806d80da01be037807195c201c67338071821e01c66348071803e01c617f8071815a01c61e0815280df2b94037c84510e101b6571806d95b201b664a806d9b3201b6566806d92ae01b63e4806d835201b6732806d878201b66d8806d98d2026a01dcd990077351401dc0210077005401dc675007734b401dc011007716e401dc9ff007736a401dc6870077046401dc00f007708f401dc00300772bac01dcae500771b5401dce1100771b4c01dcd130077170c01dc4990077202401dc38f007710c401dcf650077126c01dcf750077279c01dcf050077119401dcb3900772b3c01dc3c5007707fc01dc7c9007707a401dc1e300772b3401dcc69007706f401dc5f300771e5401dc03b00db2b84036ce6700db0e1c036c90900db01b4037c0ab00df14e4037c1f900df020c037c8f900df36c4037cddb00df0da4037c68b00df1a14037c69d00df02dc037c69100df1aac037cd1f00df27ec037cd3900df1ce4037c5b100df2804037cda500df19f4037c69b00df1aa4037c9fd00df397c037ce7300df01bc038cc9500e30284038c99f00e316fc038ca39126d01be36a806f8b8601be4b1806f819201be51c806f852601be1e4806f8dfa01be2e5806f940e136201dc23d0077000c01dcaeb00772ce401dc3c5007707a401dc49b0077119401dc38f0077126401dcae500771b5401dc6d30077170c01dc845007721d401dc731007728e401dc389007729f401dc163007700ec037c8db09f500ee56b803b83de00ee0718292802b31a400ac003002b2bac00ac23d002b2ce400ac021002b170c00acae5002b1b4c00ac06f002b2b8400ac0ef002b0e3c00acd45002b2b3c00ac49b002b119400acf05002b10c400acf65002b126400acf75002b279c00ac809002b1b5400ac03b002b169c00ac317002b325400ac01500e30f0c038c3c100e301f4038c0dd00e314e4038ce6700e33844038cddb00e33664038c00f00e3344c038cad900e31e8c038c74500e310e4038c36900e302dc038cd1f00e3280c038c5b900e327fc038cda900e31a84038c69100e3007c038c07101b30bfc06ccdb101b30c4406cc68501b3346c06cc69d01b334ec06cc6ab01b316c406cc9fb01b3280406cc73901b3369406cc67d01b31a6c06cc6a901b327f406cce5f01b339cc06cc00101b30a0406cc0d901cb026c072ccf901cb33dc072c12701c903be08386c881cb08f4072c00301cb2bac072c49b01cb22c4072cae501cb210c072cae101cb3c14072c6d501cb3844072c49901cb2024072cd4501cb399c072cddb01cb1b4c072cd9901cb0e3c072c43101cb3d94072cf7501cb279c072cc9501cb2b64072c7a301cb1d14072c43901cb0da4072c38d01cb0ac4072c3c101cb0f0c072c5c301cb1194072cb3901cb2b3c072c02b01cb2b34072c51701cb1f54072c4c101cb1bec072c98701cb076c072c1cd01cb213c072c27901f1026e6ed809b9a26026e56c809b8f46026e3a2809b8872026e1b4809b816e026e68f809b9406026e2dc809b93fe026e6d4809b803e026e17f809b8622026e68d809b9a76026e2d8809b9402026e6d2809b8d12026e34e809b8d56026e4fd809b8cfa026e34d809b8d52026e4fe809b9cbe026e739809b801e026e350809b8d22026e571809b9d26293a038cacf00e30e3c038cd4500e308f4038c00300e32bac038c49b00e32ce4038c46500e33c14038c43100e33d94038c49900e33dd4038c9e700e32024038c02100e3170c038cae500e31b4c038c6d500e300ec038c5a700e30c5c038cc9500e30054038c3c300e30f04038c06f00e301f4038c53900e32b84038c3f700e30fe4038c3e900e32b64038ce1100e300ac038c2b300e3200c038c1a900e306c4038c0710137036404dc293013734b404dcd2b01371d9404dc0df0137038404dc677013719e404dc175013705bc04dc2770137133404dc3b101370f9404dc13f0137084404dc24701372b8c04dc09b01cb256c072c2f71315037629c80dd9c22037656c80dd94a603764af80dd98d2036673380d99bb603666cc80d99a26036656c80d98f4603663a280d9887203661b480d9816e036668f80d9940603662dc80d993fe03666d480d99a7203662d880d9940203666d280d98d12036634e80d98d5603664fd80d99a02036668d80d99a6a03662d680d9941a03666d080d98d02036634d80d98d5203664fe80d99cbe036673980d9801e036635080d98d22036639c80d995c2036600f80d9933e036617f80d99b62036640180d98362036603880f880fb2b8403ecad900fb1e8c03ec74500fb10e403ec36900fb366403ece1100fb2b5c03ec80300fb06c403ec07100fb066c03ecc6900fb1d9403ec08700fb03e403ec0af00fb0bfc03ec901003d01be001806f95d6))) (q (ReplayFast.packedGroup 6 0x279c029cf0500a72ce4029c02b00a731a4029c8f900a70da4029cd0100a7346c029cd3b00a716c4029ca0100a73694029c68900a71a74029c6ab00a727ec029c73900a701c4029cdb100a719f4029c69b00a71aa4029c9fd00a7397c029ce7300a701dc029c08d00a72b34029c5d700a71454029c1c900a72494029cc9500a7014c4cf4077847a01de0058077800601de575807795ca01de00a807795a601de369807788ca01de356807780de01de0158077959e01de59c8077878a01de56c807780e201de0718077893601de1c7807783ce01de42e8077837a01de53e8077947201de41b80778afa01de1c780778c2a01de31c80778a3a01de4a18077950e15ca038cad300e306c4038c1e700e30234038cacd00e31394038c83500e31d0402b406f847a01be001806f95d601be572806f802a01be569806f8da601be232806f893601be1c7806f90ae01be19c806f91ce1782005c23d00173664005c3c500170e3c005c00300172bac005c01500172b4c005c8a30017399c005cae100172b94005c6d300173444005c43100173d94005c4990017126c005cf750017279c005c46500172ce4005cacf00173514005c02b00172b5c005cdb30017002c037c78100df1e44037c78900df2b64037cc9500df3844037c4c900df093c037c1b100df31a4037c1e700df022c037c08d00df2b34037c4e500df038c037c06d00df00ec037c76f00df1424037c67f00df143c037c97500df34b4037c3dd00df08c4037c75d00df0ac4037c20b00df0e04037c53300df00a4037c00d00df046c037c99300df2654037c11f00df005c037c545002700a4009c00f0027376c009c68b00271a44009cad900271e8c009c745002710e4009c369002702dc009cd1f0027280c009c5b9002727fc009cda900271a14009c69d00271aac009c9fb00271ce4009c80900273c14009c01f00270bfc009c3110027253c009cd3b002716c4009ca0100273694009ca2500271a6c009c6a9002727f4009ce5f002739cc009c0010027267c009c521002733e4009c79f00270c14009c173002501b6572806d8da601b609b8752807707f4058402195ca008667c802199ee008649680218c26008603c802180ee008624e85e0801708f4005c00300172bac005cae500170054005cad300171b4c005c46500171ab4005c06300171ad4005cad700170f14005c38f0017228c005ce6700172b84005cd11001710c4005cf6500171264005c49b00173dd4005c9e700172ce4005cacf00173514005cc690017002c010c4c90043093c010c1b10043079c010c08d00432b34010c51500431394010c45900433254010cae30043008401dc06d007700ec037c28500df1c0c037c23100df1d74037c38900df0e04037c64d00df1e7c037c08700df05dc037c0bf00df0924037c07f00df0214160403b878a00ee56b803b836200ee0f3803b849e00ee2c8803b852600ee01d806f816a01be162806f891201be0bd806f947e29f2036c38f00db2bac036cad300db228c036cae100db2b94036c6d300db2ce4036c28900db1c0c036c90b00db0e24118403b9b6600ee56b803b9b3200ee708803b852600ee06f803b81c200ee05a803b80aa00ee043803b849600ee67c803b99ee00ee496803b8cda00ee003831a80432b94010c6d30043215c010c3390043239c2f0400b8b22002e6d9800b95ae002e6cc800b95ca002e369800b9a8a002e56c800b9bb2002e40f800b947a002e42b800b89e2002e008800b9296002e2df800b916a002e0bd800b800e002e2dc800b992a002e571800b9d26002e087800b858a002e074800b93fe002e1c9800b86d2002e6d4800b803e002e05b800b8d0a002e17f800b9a3e002e34e800b8622002e4a7800b9a72002e0ec800b8b62002e500800b9b4a002e512800b8d36002e178800b85ce002e4fd800b93fa002e00580218ba23842005cdb30017003c005cdd900171a2c005cad90017207c005c011001716e4005c9ff001736a4005c68500171a74005c00b00431ce4010cad700432024010cf0500430a54010c6a5004324b4010ca0b0043209c0594015847a0056001801595d600565728015893600562328015967200561c78015804200562e180158da6005600a803b8f1a00ee01d806d950201b651c806d80da01be08c806f8c0a01be303806f8be201be566806f8d9201be570806f908a21d2036c23d00db000c036caeb00db126c036c01500db1e34036c38f00db00ec036c3e500db2b8c036c46500db29e4036c8af00db22d4036c5a700db2b64036c31700db1644036cae500db0084036c6d300db170c036cb3900db2b3c036c02b00db01b4037c50700df015c037c72900df1b9c037c27100df0afc037c0e300df25f4037cacd00df139c037c98700df2b84037c1dd00df043c3db406d847a01b6001806d95d601b6572806d804201b636a806d807601b624d806d88ca01b61c7806d8b8601b659c806d95ae01b6401806d81c60a4a02acddb00ab2b6402ac8f900ab0da402ac0b700ab347c02aca0300ab16e402ac9ff00ab16ec02ac68b00ab1a4402ace6700ab340402acd1b00ab34ec02ac5b100ab280402acdab00ab1a1402ac69d00ab1aac02ac9fb00ab1ce402acda500ab19f402ac69b00ab1aa402ac9fd00ab397c02ace7300ab000402ac7a300ab007c02acae100ab) (q (ReplayFast.packedGroup 6 0x2b94005c01500172b4c005c8a300171b4c005cae10017002c006c5a7001b2b64006c025001b2b8c006c00d00271e34009c5f7002700c4009c6b500270ec4009ca7900272a04009c97f00271ca4009cad7002722d4009ca3900270fbc009c1c300270484009c12b0027154c009c10f00271394009c8eb00272194009c1770027091c009cacd0027045c009c3dd0ed1003611e800d80060036575800d89320036005800d8b4e003624d800d88ca00361c7800d862e003664a800d95ca003600a800d95a60036369800d801a004e0738013825a004e0378013871e004e5678013847a004e001801395d6004e24d801388ca004e24c801395ca004e00a801395a6004e36980138016004e012801395c6004e006801381ce004e0968013906e004e2728013959a004e03080139146004e5708013811a004e0228013862e004e1fc801387ee004e18c80138252004e45a801381c611c2006c23d001b000c006caeb001b002c006c5a7001b2b64006c015001b2b4c006cb39001b2b5c006c1b1001b0034009c5f9002713cc0c6400d847a0036001800d95d6003624c800d801600362d3800d95b2003656b800d83620036232800d893600361c7800d900600366cc800d959e0036572800d802a0036569800d8da60036012800d95c6003618b800d992a00362a6800d91460036688800d886200367b2800d9eea00364f3800d967200366a2800d802600361f4800d87f200361fb800d878600361e0800d8656003600b800d98d200363c4800d9c22003600680198526006600c8021832e0086269802180c600860308021810e008612580218d66008656680218272008633680218cc20086272802190ca193200cc20b003336cc00ccad700332b9400cc6d3003300dc00cc0990033014400cc90100330b2400cc0190043008402a400d84160036195800d801a00a66d9802995ae00a6571802995b200a6733802995c200a657280298da600a640480299e0a00a606f802981c200a6010802980aa00a61568029858a00a669580298eca00a64af8029931600a6016802984ee00a649980298e1600a63ed8029855220c2012cae5004b210c012c8b102510086195802195ae008656c802195c20086572802199f200864178021925a008630980218276008649980218e160086043802182e600863a980218bc20086012802189a6008657180219116008615384c6802f2b6400bcad3002f1b4c00bc38f002f1ad400bc3b1002f2a0400bc249002f28e400bc177002f198400bc8650ed1004e11e80138006004e57580138932004e00580138b4e004e56c801395ae004e0d8801388ca004e24d8013871e004e40180139b66004e6cc8013862e004e64a8013802a004e56980139146004e733801395c2004e57280138da6004e68880138862004e7b280139eea004e4f380139672004e56780139a8a004e01580138992004e315801383ce004e63480138116004e0468013959a004e272801380da004e571801380a6004e3c480139c22004e01080138526004e02e8013806e004e1ee80138462004e15880138eba004e10580138712004e1c080138052004e00680138c9a004e09c80138236004e3b28013823e004e4808013802e004a02ec1e700bb023402ecacd00bb2b6402ec31700bb2b9402ecad300bb1b4c02ec19700bb25d402ec08900bb0174038c6b300e3036c038c17100e319b4038c16f00e31984038c86500e306ac038c83300e306b4038c00700e3047408d40219006008618b8021992a00862a6802195ca0086369802181be00860708021818a008605a8021818e00860438021891200860108071947e01c602a8071895201c645782c480a708f4029c00300a72bac029c46500a7126c029c38f00a7002c029cad700a7200c029c5a700a70054029cad300a7228c029cae100a72b94029c6d300a72ce4029c3b100a703cc029c24900a7091c029c20d0461002e00a800b95a6002e11e800b8006002e575800b9672002e1e2800b91f6002e053800b878a002e005805380a601c63c080718f2201c664a806f871e01be567806f847a01be001806f95d601be24d806f893201be572806f802a01be569806f8da601be2e8806f9c2201be6cc806f9a8a01be688806f8a6e01be4f4806f9a3e01be501806f8b7201be4ff806f9b5201be007806f9bb601be350806f8d2201be451806f9cce01be56c806f8f4601be3a2806f887201be1b4806f9a0201be68d806f9a7601be2d8806f940201be6d2806f8d1201be34e806f8d5601be4fd806f8e7201be29c806f95c201be404806f886201be7b2806f9eea01be4f3806f9e0a01be59c806f805601be634806f80e201be00f806f9b6201be17f806f8cfa01be1b2806f8d3601be354806f93fa01be72f806f9ce601be000806f933e01be290806f9a5a01be695806f8eca01be15a806f82e201be336806f8cc201be13b806f90ca01be003883280a70e3c029cacf00a708f4029c00300a72bac029c49b00a71264029cae500a70054029cad300a71b4c029c00b00a71744029ce1100a73664029cd4500a73444029c53700a727a4029cd1f00a7280c029c5b900a727fc029cda900a7003c029c06f00a7376c029c6a100a71a44029cad900a71194029c6ad00a714e4029c3c500a7228c029ce6700a72024029c43100a73d94029cf7500a7) (ReplayFast.packedGroup 6 0x2c028c93d00a300ac028c05700a31cfc3254031801600c649e803195b600c61c78031802a00c63068031967600c60108031878a00c60018031805600c628f8031959a00c62728031806201460718051852601462e180518fc6014639f80568063038c32f4015911a0052017c1bd005f07d413f40158016005649e801595b60056010801580060056220801588a6005656680158006005649e80158882005659c8015881600561858015805e00564e78015939a00561c780158056005602b80158ace00562ac80158a0e005604e80158822005651d801588ca005627d801582d200562558014805f126c017cae5005f24f4017c88d08810086572802195b60086010802f801600be1c7802f967600be001802f878a00be56b802f842600be28f802f959a00be272802f81c600be232802f8cbe00be149802f8b8600a2010c00b0043000c010c3c500432b6c010cad70043084c010c51f00432b34010c93d00430084016c6d3121500a649e80298f3614ea010c3c50043000c010cad70043002c010c0ff00431e0c010c51900432234010cadb0043000c010c0e30043197c010c5cb00432b64010ca3d004306f4010c38f004300a4010ca1d00432aa4010c98d004100a61c78029927a00a60de80298e4e00a64fa802195b200863c08a1e8033059c3da40178d5627ea009caeb00270df418340119476004651c809480172b3c005c00b0023174456d400b8006002e567800b8ba2002e00580118d3e00463468018801700ac005c38f0017000c005cad3001703fc005c00b0023067c008c21f00230f14008c51f002307a4008c1e30023004c008c49b00231264008c46500232b3c008cacd0023261c008cae50023005c008cdb1002310c4008cf7500230054008cf650023279c008c80900233c14008c539002331a4008cd1300233664008c00f00233844008c02100231a4c008c68300231a9c008c78100231e44008c92b002334b4008c76f00232b64008cddb00233254008c16300230044014c1fd00530604014c7a3005323e4014c68b00530ccc014c01f00530da4014c691005327c4014c2ff005302dc014c43b00530c44014cd1f0053346c014cd39005334d4014c35100530d3c014c9ff00532804014cda900533694014c685005319f4014c69d00531a6c014c6ab00531aa4014c9fb005327f4014ce5f00531adc014c0e300531eec014c0cb00530c14014c5a500530d34014ca0d00533684014c67100531a64014c6a50053282c014ce5b005339d4014c81500530bec014c35500530d2c014ccf900531894014c62d0053109c014c733106500860158021871e0086001802195a6008607f8021801600860cf8021843e00861e280218a3e00860f4802183c600860098021893600862328021959e00865668021930e00862c880218032008634b80218ede00860c080218a0e015a00cc00300330f1400ccad3003303fc00cc00b0033087c00cc1e30033147c00cc1e90033004c00cc4650033126c00cc38f0033126400cc02b0033067c00ccacf00332b3400cc9870033005400cc1bd0033024c00cc92b0033058c00cc02f0033038c00cc29300330064010c227004308a4010c3ab00432da4010cae500432b3c010c00300430e3c010c5c900430084014cae1005300a4016cae3005b133c016c8430e0100a60338029913600a6381802991aa00a61928029874200a603d841680432b94010c495004321143804019800600661c7801995b2006648b80199056215a00bcad3002f0f1400bc783002f07e400bcad9002f242400bc163002f1e8400bc781002f28f400bc857002f0d8c00bcae1002f24ac00bc581002f05ec23e4015959e005650e8015939e005602b80158ab20056283801581c6005604e80158b22005651d80158f762a9a009cacf00272bac009cacd00272b4c009c00300270e3c009cae50027004c00ac68d002b07fc00ac5f3002b1e5400ac4b1002b038c00ac38f002b174400ac8e1002b197c00ac5cb002b2cec37c4013959e004e0de801395a6004e10f80138006004e0cf801381fe004e2bc801395c2004e484801383f2004e575801393f2004e5678013959a004e10f80138006004e1c780138056004e44680138b8a004e19080138a5e004e1c480138392004e18580138aae004e02b801381c6004e2e780138cbe004e2e580139676004e4ac80138e3e004e22f80138c4e004e37c8013936e004e28480ea8017002c009c013002b2b6c00ac6d515c9004e56980138006004e07f8013878a004e56b80138f06004e005801395ca004e36a80138d26004e33d80138a32004e0de801392ba004e2e5801381c6197a006cae5001b211448d400b95a6002e001800b81fe002e1e2800b95ae002e3c1800b95b2002e1c7800b8016003656d800d8ef200363cc832c8017000c005c3c500172b4c005cad700170854005c519001703fc005c78300172b64005c38f0017067c005c4650017002c006c49b001b215c006c781001b22c4006c92b001b2b8c006c163001b019c006c21d001b07bc006c191001b199c006c4db001b038c32f400b88ca002e575800b8bfa002e570800b95a6002e001800b81fe002e1e2800b95ae002e28c800b959e002e2e8800b81c608e2001c38f000700ac001c23d00072b3c001c00300172bac005c49b00172ce4005c4650017))))) (q (q (q (ReplayFast.packedGroup 6 0x174037cacd00db017c036c08d00db07ac036c22901a50176567805d930e017602b805d8a0e01763e9805d90fe11fa023ce11008f1194023cc95008f00c4023c38f008f002c023c02b008f000c023cadb008f2b4c023c19f008f087c023c03b008f1534023c0e3008f197c023c013008f2b5c023c051008f2084023cddb008f36c4023cd99008f344c023cc69008f2b3c023c539008f0d5c023c439008f0da4023c0b7008f347c023cad9008f05b4023cd39008f1e8c023c01f008f0bfc023c311008f346c023c8d1008f2804023cda5008f19f4023c69b008f1aa4023c9fd008f280c023c351008f27fc023cda9008f1a14023c69d008f1aac023c9fb008f003c023c68b008f1a44023c253008f0944023cae5008f0fac023c5cb008f2024023cf05008f1264023cf75008f03fc023c431008f2b8c023ce93008f019c023c015008f1c0c023c08d008f2b34023c987008f015c023c507008f21fc023c233008f11fc023cae1008f399c023c7d9008f2424023c387008f0ac4023c739008f056c023ce5d008f00fc023c04700bb39cc02ec87300bb000402ece5900bb3a2402ece6f00bb1afc02ece8500bb1af402ec9ef00bb101402ec9e700bb3d9402ec3fb00bb27e402ec1e900bb06f407a4051959e0146569805181fe014645a8051915e014627f80518a0e01465668051930e015a009cad30027087c009c00b00270e3c009c01300a30fbc028c92715c500ee018803b88ca00ee567803b801600ee1c7803b81c600ee01d8051920a2b5a01dcadb0077000c01dcad30077197c01dc00b00770e3c4014031959e00c656d803195a600c6001803181fe00c60058031871e00c624d803195d600c65728031911a00c623d803193aa00c6570803195ae00c60718031847200c628c8450804f002c013c38f004f202c56c4015836a07aa009c00300272b4c009c19f0027126c009cae5002725e4009c0ff0027002c009c38f002718f4009c013002b0fdc00ac3c1002b087400ac53f002b235400ac80b02d5004e0058013871e004e3d985948017002c009c5c9159d002e567800b8ba2002e567800b95ca002e00580138da6004e02880138006004e1e28013802a004e575801395b6004e59c80138a3e004e56680138932004e57280138016004e1c7801388ca004e00980278232009e2f7802780ba009e41d802786b2009e2f080279472009e0398ad680272b6c009c38f00270054009caeb00271194009c5cf00271714009c00300270f14009cb390027147c009cacd0027002c009c4e500272b94009c02b0027004c013c753004f210c013c78b004f1284013c4a70731004e56d8013871e004e00a801395d6004e071801388ca004e2e280138016004e013801395c2004e0018013878a004e59c801380a2004e2e680138a3e004e015801395c6004e01d801380ce004e44d80138e06004e19280138062004e07f8013833e004e32f8013802601b60f4806d844e01b613b806d87420642018caeb00630c94018cacd00631394018cae5006300c4036c38900db105c036c23100db0f64036cad700db09dc036c009106d0146028806d95ca01b6369800a80bb07fc44b4051959e01460018051878a014600a805195d6014656d80519672014628f8051959a01465728051801601461c7805180560146272805180a201764bb805d8ea60176421805d8bde01762a8805d8f160176253805d894201762e2805d8b9e1bca028c00b00a30054028c02700a3014402ec03b00bb119402ec06d00bb000c02ec00b00bb005402ecaeb00bb2b6c02ec49900bb2ce402ec49b00bb2b9402ec3c500bb147c02ecacd00bb139402ec92500bb072402e406d95b601b61c7806d802a01b6575806d893601b6232806d8c3a01b656c806d91ce215a02ecad900bb28f402ec3c500bb0e3c02ec02b00bb1e0402ec85700bb23ec02ec3d700bb234c02ec17b00bb131402ec0f100bb04d4029c09d0ea10146567805195b2014600a805195d6014656d80518f4e01463d28051800601461e280519672014628f8051959a01465728051801601461c7805180560146272805180a2014e4bb80538ea6014e42180538bde014e2a880538f16014e4c980538b9e18ca028c00b00a30054028caeb00a32b6c028c02700a32b84028c00300a30f14028cb3900a3147c028cacd00a31394028cad900a31e84028cad700a31e9c028c7a900a30e3c028cae500a300ac028cae300a300ec028c0e300a31194028c65f00a30a4c028c03100a30e24028c1c900a32494028c23100a30e3c028c01500a32bac028c49b00a31194028ca3d00a32ce4028c3c500a3000c028c78100a3215c028c3d700a30614028c8b500a30eac028c1e900a3043c028c3030fd900c6566803195ca00c628e80318dbe00c64c28031907600c62628031898200c604f803181761bca013c38f004f24743784015959e00562e88015959e005600a8ae480431564010c507004302741ea40158016005656d8015804200560018015871e005649e8015802a009e30680279436009e0188027843e009e23280278b8a009e02880278baa009e272802789de009e5718027959a009e57080279086009e45880278222009e02f8027811a009e02280278aa2009e30e802782d2009e01380538d9e014e0ac80538542014e2fa80538e22014e06186fa80a3) (ReplayFast.packedGroup 6 0x5c03cc73900f32b6c03cc62f00f3210c03ccae300f3018403cc29900f3222c03ccf0500f3191c03cc04500f3161403cc2cd00f33d1c03cc53900f33dd403cc00b00f30e4403cc24f00f3095403cc26900f309cc03ccdb100f3004c03cc0c900f3202403ccf6500f30ac403cc04f00f322ac03cce5d00f300ec03cce7300f30f1403ccc6900f3267c03cc6e51929016e12a805b84d2016e51c887680ab002c02ac39100ab366402ac05513cd006e005801b8036016e071831c803731a400dc00b00370e4400dcf7500372b6c00dcad90037095400dcae500372b4c00dc24f003709a400dc01300373d9400dc9e70037170c00dc2730037247400dc6f1003736c400dc2530037046400dce11003714e400dc5370037344400dcd990037172400dcc95003702cc00dc4e500372b3400dc1110037351400dc05b0037006c02a405b8222016e6a2805b8232016e56c805b8016016e6cc805b80f2016e064805b80b60152059cad3016720dc059c0c30167239c2a540138166004a064c97901930314064c0d301930354064c6e501931e44064c45b01930f14064cae30193079c064c1bb0679031e32a8864818b02bc062c229018b134c062c3c30111030e41b80c39386030e4c280c387d6030e51c80c38a4e02b205fc10b017f109451140bb95d602ee49488a6816f038c05bcaeb016f2b6c05bc00b016f0f8c05bc449016f099405bcad7016f27e405bc3ff016f2b3c059cad7016727e4059c9cf01670c4c059c0210af502c63378736815b0f14056c389015b28a420d40979406025a04aca03012902ae05b8d1e814327a468f409d85fe0c4204cc2e51415025e1a889fe812b16e44ff4085869e2802041c5b1140101fe1b0836880fb0c24568402980522b4a03dc14915c901e620a8aea80ef1e042f1403180622b9200ac01515a500b60168ad280e7259c57540718b8a2b3a037c51512e901b612e87d680cf06bc223405d89ca261a02bcaaf0fd5014602b8ace808f0d04087403b88322baa018c92f006325cc30e400b959e002e2e8800a804f22b428340159266005630186468017002c5674013911a2692005c5c90017004c005cadb0017002c00ac003002b0e3c00acacf002b00c400ac499002b126c00acae5002b247400ac54d002b009c00acad7002b039c00ac03b002b29e400ac015008f170c023c19f008f011c028c83700a31754028c02515c5011e34f8002802b2b6c00ac031002b126c00acb39002b0e3c00ac013002b038c00ac91d002b002c00ac54d002b009c00acad7002b00ec00ac821002b2b6400acacf002b000c00ac293002b0054023c4e5008f2b34023c11100d900560058015871e005656d80158062005624d80158026005648e80158a9a0056013801595ae005601d8015950600565728015959e00565b48015802a011e57180479086011e4258550802b000c00ac013002b2b6c00ac031002b2b9400ac027002b2b5c00ac38f002b126c00ac499002b002c00acb39002b325400ac0e3002b247400ac0e7002b2b3c00ac54d002b00ac00ac057002b141c00ac03b002b2da400ac47f002b011c00ac293002b172c00ace11002b36c400acd99002b003c00ac821002b376c00ac68b002b1a4400ac537002b27a400acc69002b14e400ac357002b10e400ac369002b340400acd21002b2b6400ac16d002b34e400ac7a3002b007c00ac2ff002b0d9400acd1d002b234400aca03002b0d4400ac9ff002b36a400ac685002b10a400ac6ab002b27ec00aca01002b369400ac67d002b1a6c00ac6a9002b27f400ace5f002b1adc00acd35002b3dd400acf47002b10c400ac067002b1c0c00ac01500a30234028cacd00a31664028c7d900a32b84028ce6700a30ac4028ce7300a33964028c00100a339bc028ce8b00a3014402ecf6500bb0fc402ec9c700bb39ac02ece5500bb282c02ec6a500bb1a6402ec67100bb368402eca0d00bb0d3402ec36700bb1b4c02ec12d00bb12bc02ec865028501461fd805185f207a2023c119008f03fc023c111008f20d4023cacd008f1f641f0403b959e00ee001803b805600ee457803b916200ee283803b95c600ee2ea8056804f2b6c013c031004f126c013cb39004f0e3c013c013004f2474013cae5004f2b3c013c00b004f000c013c02b004f00ec013c5c3004f067c013c275004f009c023c821008f2a0c023c3eb008f2b64023ca3f008f06c4023c249008f1224023c7d1008f05f4023c0af008f0fa4023c3c3008f101c023c08d008f2b34023c4e5008f20ec023c057008f20dc04b40278076009e005802795b6009e01880278936009e1c780278026009e0718027923a009e2a68027959e009e00180278056009e45a80278fd2009e45780279162009e27f80278126009e5718027959a009e2ea802780ae009e28380278ade009e473802795b6009e24d80279672009e48e80278b86009e0018027833e009e13a80278bc2009e20180278c26009e10780278362009a01dc00b00772b6c01dc0310077126c01dc38f00772ce401dc0e30077247401dc803052500c65678031802600c6005803189162b92009cadb00272b4c009c21f0027000c009c19f002703fc009c00b00270e3c009c02b00271194009c031002700ec009c54d0027038c009c65f0027004c023cad7008f0144023c821008f2b64023c04700bb)) (q (ReplayFast.packedGroup 6 0x1e12980079a8a001e29c800792f2001e10f80079c22001e68980079eea001e0058007804a001e02a8007802e001e67c800799ee001e0038079878201e637e807980b6106a02fc93100bf109c02fc92300bf125402fc5f30245005e78280178016005e1c8801793ce005e6a280179a26005e6cc80179cce005a00fc7911001005e02a801794a2026a000cad90003004c000cadb0003087c000cacf000314e4000cae5000325e4000c7a30003002c000c0e300032704000c3e300031724000c5cf00031714000c86100030994000c44900030c74000c19d0003069c000c2530003005c000c001003f31a400f40178712005e49780179242005e51080179276005e5708017801e005e5718017907e005e02f80178152005e0628017829a005e1928017855e0b22007c843001f133c007c4b1001f2654007c78f001f040c007c561001f14344db40019c2200066ed800195b20006009800195b6000610f800180160006071800184ca00066d880019b3200064e080019a8a000601780019a2600063d180018e8a000656780018b92000664a80018dea00060558001812a00066d480018d0a000634e8001802e000600780018d1600063488001813a000668d80019a76000604180019b4a000633e80018d3600064d380019cbe000635b8001889200064308001863a00067ba8001872200067b2800193ce000603c8001907e000602f8001845e00060a080019a56000667b80019a6a00064f28001942e00062d280019b4200061a380018ce200061aa80018d32000604c800185f6000672d800186ba000642480019cea00067388001800201fe74589c680f3004c03cc00b00f3087c03cc3e300f32b9403cc97900f32b8c03cc4cf00f301e403fc3c500ff21f403fc2e900ff01d4566407995c601e6572807992f2009203acae300eb22c403ac84300eb1e5403ac51700eb1acc03ac6fb00eb1f4c03ac7d500eb008403ac2670e5500be01780758ba22b3a017c0e3005f004c017cae5005f24f4017caeb005f088c017c941005f2b84017c933005f1914017c643005f18ec017c925005f2b64017c00b005f2b6c017c9c5005f2704017c449005f0c74017c823005f0f8c017c151005f00bc03acae300eb255c03ac5d900eb013403ac05f00eb024403ac05100eb2b3c03ac56100eb157403ac5cf00eb1bcc03ac4f900eb20f403ac8e100eb2bcc03ac4fb00eb0a7c03aca39018d017e0f58057845220fa017cae5005f210c017c8b1005f133c017c753005f152c017c02f00af024402bc08d026d00be0f1802f83d600be1e2802f8fce00ba009c01300af015c02fcad700bf084c02fc735159d015e56780578ba2015e009805795b6015e57280578442015e5758057959e015e44680578a460c7a009c01300af2b3c02bc00b10c1013e1c4804f927a104a022c8650f09004e56780138ba2004e56c80138026011656b804580160116071826480371db457540138b86004e569801395ca004e009801b8122006e046801b959a006e567801b89ca006e028801b803601165758045927a011644680458f7e1f8a00dcacf0037174400dc5c30037004c00dcadb00372b3c00dc09100372b4c00dc08d00372b3400dc4e50037014400dc5670037156400dc41100372b9400dcad90037002c00dc979003700b400dc5f9003720dc00dca3900372a0c00dc0ad0037016c00dc0e30639004e56780138ba2004e009801b95d6006e56c801b911a02da009cacf00271744009c00b0027004c00dc0e30639004e56c801395ca004e56980138036004e203801395b6004e12a801384d2004e00980459eca0116404804583d6011611380459a5601161398045923a0116114804583c601161e280459b62011670880458a72011629b80459a2201167ba8045801601161c880459b320116022804f89ca013e277804f959a013e733804f93ce013e634804f9e0a013e372804f9bb6013e050804f9a72013e04b804f9b52013e342804f8d3a013e00b804f95b2013e3d1804f8e8a013e00f804f80fe013e680804f9a36013e69a804f810a013e6d2804f8cfa013e34d804f934e013e72f804f9ce6013e007804f8d16013e348804f8e72013e64a804f81a6013e4cf804f80be3512022cad9008b006c022c1e3008b0f14022cadb008b09cc022c91d008b0954022c1eb008b08a4022c269008b06f4022c407008b170c022cae5008b002c022cad3008b1b94022c0d1008b22d4022c0c3008b0fac022c5fb008b0ebc022ca0704fd006e569801b8b86006e572801b95b2006e005801b8232006e00d80458712011603a804592f2011632380458c9e01162eb80458de2011631780458b0a011630880458c360116566804595c2011644580459086011607e8045808a013e1bd804f95c6013e13b804f80c2013e14c804f8012013e040804f859a013e13d804f80f2013e18e804f8172013e043804f8376013e0e6804f867a013e02780578076015e446805680f3170c03ccae500f3006c03cc38900f325e403ccad300f3046403cc6f100f3399c03cce1100f3376c03ccd9900f3003c03ccd1100f314dc03cc0a100f3045403ccd4500f3025403ccda900f31a8403cc69100f301d403ccad900f3175c03ccacd00f303f403ccae100f30dec03cc27700f31d9403ccd3900f3020c03ccda500f31a2403cc69d00f3) (q (ReplayFast.packedGroup 6 0x4009c00b00270064009c28b00270a34009c2130027172c009cad70027004c012c0010f010066003801995d60066569801995ca006649e801980360066008801995b600662e180198fca006657180198baa00a2008c0e300232b3c008cad300232b94008c6d300230004008c781002325e4008c00700232bac008c93d00232b6c008c00b00232234008c02d0023006c008cacd00230f14008c9cd00230234008c7b100230464008c1e500232b5c008c0bb0023135c008c85d0021004e46f801386c6004e1f0801880232084008c9cf00232734008c7810023243c008c3d700230d8c008c3e100230ebc008c019002323f447b4007800e00462e88ace801300ec004c41b00130f1c5704007923a001e5678007800e002656b8009842e0026005800990c200260048011800e004656b8011800200463c08011830a0046071801195b6004610b8011800200460058011863a00461f78011876a004653e801183c600460f480118756004604982588013170c004c00700132b5c004cad30013038c004c00100131e04004c36300132b6c004c2170013002c004c31d00130fbc004ca7d0013260c004c8af00130244004c08d00130fb4009400795a6001e00380098da200260058009800e00262e1800981c62712003c0070013174456740078016001e003800981c62712003c91d000f2b3c003cad3000f2b6c003c00700132b94004c00900230884008c00100230044012c8ed004b078c012cacd004b0244012c4e5004b0144012c567004b1564012c411004900be0228ad2804b2b4c012c781004b23ec012c90f106d004600080118e7a0046454801191620046457801195c6004628380118baa0046008802581220142008c0e30fd1001e004800795b6001e56780078002001e3c0800786c6001e110800795a6001e008800791da001e47d8007959a001e40380078d6a001e332800680232b4c008c00100231e04008c36300231cf4008c8af0023141c008c011004b0244012c08d002717fc0284011800200463c0801186c6004639e8011915e00462838011878a00461f2801195c600461da80119486004645a801195a600461108011801600460f5801191ae004600880138bf2004e2fd8013959a004e1f0801380c2004e47a801383f6004e475801386b6004e1c48a2e80231e04008c3c500230f94008cae300230ed4008ca4300232b4c008c807002323ac008c83715c9002656780098232002656d80098442002656980098002002600580098022002608a800981f600260898009822200261c4800995ca0026566800984b600262728009906e00264a480098012004e13b8013802600961748025883600961e880258e5e009647085e080271cf4009c1db0027038c3f4401195a6004608c8011800200463c080118d5a004619c80118d6a004606080118cae0046332801195ca004643280118c5e004636f8011907a00462e28530800f2b4c003c5d9000f1394003c90b000f1944003c3e1000f0724003ca79000f22d4003c8af000f141c003c0e3000f11c4003c09100a100062ab800180260006000800795ae001e10a800795b2001e005800781c60992000cacf00032da4000c001000f004c003cae5000f2b64003c00b000f038c003c5d1000f0efc003cadb000f087c003c979000f0f8c003c3cd000f2184003c265000f1124003c31d000f18bc003c51d000f0c54003c845000f2384003c31f000f2634003cae3000f2b84003c92b000f255c003c795000f001c008c02500232734008c2570023273c0084025878a00964a9802588360096037802587be0096356802594c60b1a003cad9000f2b94003c013000f1744003cadb000f25e4003c21f000f002c003c0e3000f0efc003c3cd000f0004003c861000f1474003c449000f18bc003c845000f2b84003c315000f2b8c003c957000f1e54003c31f000f011c003c92b000f2614003c809000f239c003c265000f36c4003c1a7000f0c74003c5c9000f3254003c54d000f12a4003ca79000f2a1c003c1a5000f31a4003ca37000f001c012c4e5004b050c012c051004b1c2c012c7d907d90006567800195ca0006000802580260096012802f843e00be36a8ada804b0004012c5c3004b002c4304017911a0ca2000cacf00031744000c01300032b94000cad90003002c000cadb0003087c000c001002f2bac00bc92f002f248400bcacf002f241400bca19002f273c00bcadb002f038c00bc3e3002f099400bc449002f008400bc78f002f00443744001802600060058001938200066a280018002005e56780178a72005e6348017811a005e56680178122005e56c801795ca005e009801795b6005e4bc8017843e005e7088017805e005e68980179eea005e005801781c6005e5b480178b92005e2e780178b8a005e430801784ca005e2248017863a005e2978017992a005e0d380179b62005e129801780be005e00b8025815a00960e480259452009602d80259eca009649b8054802f2b9400bcad9002f004c00bcadb002f25e400bcacd002f2b3c00bc5cf002f171400bc00b002f087c00bc861002f038c00bc449002f017c00bc809002f099400bcdb1002f069c00bc5c9002f325400bc31d002f0f8c00bcc69002f0e2400bc007002f051400bc8af002f04a400bc9ad002f238437c40079eca001e56d800795b2) (ReplayFast.packedGroup 6 0x764e0801d8f920076566801d911a00760f4801d83c600760de801d845a0076297801d95ca00763c0801d8556007603380178cc6005e0e38017907a1872009cacf00270004009c3bd00270f14009cae500272234009c631002724bc009c7630027221c009c5d100272b8c009c99b0027087c009c0e30027002c009c9c100272b94009c46500272b84009c95700270f5c009c3cd00270aac3c040118016004656b8011842a004600980118022005e56c801781c60992008cae500230004008c0170023007c008c0e300230074008cae300230d14008c97900210076572801d92f6007200fcad7003f085400fc017003f002c00fcacf003f004c00fc861003f170c00fc9c1003f1f2400fcacd003f119400fc01d003f007c52d401d8002007656b801d842a0076009801d959e0076005801d90c200762e1801d873e00764e0801d95ca00763e4801d959a007656d801d90860076018801d803a00a200fc013003f000400fc00b003f270400fcadb003f005c00fcad7003f085400fc1e3003f024c00fcacf003f172400fc0e3003f218400fc5c3003f240c00fc465003f0e7c00fc7c9003f2b3400fc047003f07a400fcae3003f1e0400fc0250341005e00b801f8002112a00bc013002f2b6c00bcad7002f085400bc001002f002c00bc017003f2b6400fc265003f0a0c00fc1b1003f093c00fc489003f029400fc0b5003f02bc00fc1eb003f079c00fc141003f0f2c00fc75d04dd005e00b801f81fe007e083801f959a007e08c801f8026007e56b801f842a0152008c0ff00231e04008cae50023041c008cacd00230464008c01300232b5c008c21500232b3c008c88d00230004008c00b00230a2c008c3cd00230114008c14d0023053c008c8070023007c008c00d00230e7c008c02300230044024c74d0093072c024c0cf0093296c024cae3009324bc024c70b00931874024c29b0093222c024c2ef0093012402fc06901110156572805595b60156005805581c6015618e8055879a01564bc805587de01563c0805594b601561cf80558e9a01565428055925e0156473861c808f2b94023c345008f1194023cae3008f0e7c023c029008f2dd40114045901e01161e680418d5a01065ba86b28053133c014c9850053145c014c3c90d65005e009801795b6005e56b8017842a005e56780178016005e07180179382005e2e4801790c2005e18e80178b86005e00b80298f9200a60f1802983d200a65668029812600a60148780802f000400bc00b002f004c00bc9c1002f2b5c00bc215002f038c00bcae5002f2b3c00bc861002f170c00bc31d002f223400bc3c5002f0ef400bc401002f18c400bc763002f221c00bc073002f119400bc92f002f2b8400bc3d7002f005c020cacd00830aac3c04017842a005a014cae500530004014c02300532b8c014c345005325e4014c39f00530fbc014ca5b00532a14012c25f004b01dc012c593019d008e57280239086008e4bd8023899e008e0c184e880330e8c49a4017811a005e020801783d6005e0f7815e8027174456740118d6a004633280118022004e0098017939a1d32000cacf00031744000401395c2004e008801385fa063a008cae10023248c0bf4007811a12ca000c0e300032b6c000c0070003002c000c21f00030a2c000cae500030004008c3bf00231e04008c5c300232474008c0110027004c00bc08d002f2b3400bc183002f0aac00bc665002f071c00bc51d0dfd004e10f8013923a004e006801395c2004e3c0801395ca004e05f801395c6004e4ab80138306004e15580138cca004e0e380138a3a1bfa008cadb0023001c008c21f00232474008c0010023002c008c3bf00231e04008c28b0023170c008c31d00232bac008c92b00230044009c013002f2b5c00bc3ef002f29f400bc3b5002f106c00bc3df002f236c0364013800e004e10f8013923a004e2e180138002004e3c08013811a004e56680138556004e567801395d6004e495801386c6004e2e580138016004e0098017878a005e00b801988360066297801980e200661ef8019840a006600c8023837a008e3b380238dee008e0f4802394fa008e20880238232008e0c980238d5a008e287802391ce008e46d80238cc6008e27c802382ae137200cc7810033023400ccacd00330aac00ccacf0033136400cc5730033141c00cc9dd0033066400cc2670261004e48e80138002202a008c0070023002c008cadb0023087c008c28b0023170c008c91d00232bac008c92b00230004008c3bf00231e04008c31d0023004c008c3c50023200c008cacf0023004456b40138b86004e10f80138016004e0f3801383c6004e42c80138232004e00f80138216004e403801380462b8a008c78100230d8c008c5cb00232a04008ca790023200c008c31700230f94008c8b5002322bc008c85d00232b8c008c4710023141c008c6b1002301dc008c767002308fc3904007959e001e2e8800781c6001e572800792f2001e5678007800e0046575801195a600465728011927a004600d8011939e004644680118022004e56d80138016004e0098019916a00664548019916200663f48019875600665718019817a00662ea801991ce00661ad80198a4a0066283801991c60a2a009c00700272bac009cad300272b94009c93d0027006c009c9cf00272734009cadb0027)))) (q (q (ReplayFast.packedGroup 6 0xf8c009c02d0027170c009c5c900270ef4009c18b00270614009c18900271194009c46300271904009c0cf002728fc009c23b002701ac009c1bd00270024009cad9002709bc009c3df002707cc009c3d3002711e4009c7810027176c009c2bf00271364009c8bf002708dc009c8d3002727742ef401180020046007801195d600461de801181c6004656780118b9200460058011805a00462e8801195b6004611080118046004647d8011863a0046009801195c600460f38011837a00460f18011830a00461f180118b86004657280118022007e267801f92f6007e004801f9266007e027801f85d2007e0f9801f8096007e26c801f803e2012009c1e300270614009c1e70027170c009c345002720fc009c013004f11c4013c229004f2334013c063006500965718025837a00960f9802589b2009656b8025897e00960288025804e13da011c00f00472bac011c00b0047008c012c02d159d008e56980238062008e0008023801e008e57580238446008e1de80238f92008e566802381c6008e00580238b86008e56780238ba2008e2e480238b9e008e2e2802395b6008e1f1802395ca008e011802595c6009628b802580220096267802592f60096421802587120096100802585d2009642c8025882600964ca80258f2a00964c9802580520096020802595b2009600b8025804a00d62a180358faa00d65708035841200d637d8035864e00d60488035916a1eda012c45f004b099c012c12b09b1008e569802381c6008e0008023959e008e2e8802395ca008e0058023801e008e57580238446008e56d802387c6008e18e80238b92008e2e18023877a008e3e48023959a008e1a2802392f2008e3b880238012008e275802387be008e42c8023890e008e01280238f2a008e01a802395b2008e011803f8e0600fe062803f812600fe4bf803f84de00fe216803f94da00fe231803f858e00fe16f803f919e0cea01ac001006b003c01acaeb006b088c01ac3bd006b1f2401acacd006b00c401ac0e3006b2b3c01ac5d1006b2b9401ac00b006b2b6c01ac3e3006b170c01ac009006b0f7c01ac31d006b121c01ac025006b1e5401ac98d006b28f401ac01d006b0b1c01ac8e1006b236c01ac7c3006b07240d0403380822b62018c00b00631ef44e0402d81c600b62e889c4804309fc010c26d0e9d007e27a801f8686007e28d801f80c6007e27a801f81a6007e19f8562803b1e043a640198bf2006628b8040802f2b6c00bc21304c9004e0f38013837a004e2e580138016004e2318013947e004e1158013923a004e56c80138f02004e2118013900e2102007c00f00272b4c009cae5002724f4009c0010027038c009cacf00271724009c013002f2b3400bc08d002f21bc00bcae3002f1b4c0084013959e004e007801395a6004e5728013927a00b2008cae50023210c008c97b0c39003e000800f803a003e00f800f843e003e3e4800f959a003e009800f95b2003e567800f8022003e446800f8016003e071800f8ba2003e2e4800f8b9e003e2e2800f802e003e1f1800f90c2003e132800f9382003e18e800f8b86003e572800f801e006600c80218eea008651f80218a5e0086295802184ae00863798021931a00863ca802191c200862328021894a013200ccacf0033004400cc01f0033038c00cc00b0033004c00ccad90033005c00cc21f00330f8c00cc5d10033099400cc9c10033218400cc5c3003327e400ccae50033007400cc7c900332b3400cc9790033009400cc0750033002c00ccacf0033004c00ccad90033005c00cc01f0033087c00cc00100330f8c00cc0e30033174400cc8610033170c00cc011003327e400ccae50033173c00cc5c50033099400cc9c10033003c00cc9790033009400cc00d00330e7c00cc01d0033118c00cc31d0033094c00cc1a70033067400cc5c900331f2400ccacd0033223400cc01900430e74010c0230043024c010c52f00430084018c1e900630464018c6f3006316f4018c04d006329d4018c92f146d0096551802591c213e2010cae1004300d4010c9f900432234010c1bd004306e4010c22900431cb4010c13d004309dc010c7590043033c010c021004b0164012c2df004b0b8c012c2e1004b273c012c13f004b0b3c012c3b3004b0b2c012c325004b0fd4012c03f004b09bc012c379004b2bc4012c0330675008e02b859e801f27e4007cae5001f0d14007c465001f2b8c007c39f001f210c007c031001d007e567801f8ba22b6a00ecacf003b0f1400ec011003b000400ec3bd1209005e07180178ba2005e56d8017843e1122009cacf0027005c009c99b0027087c009c7c900272b34009c0e30027004c00ec517003b2b9400ec97b003b210c00ecacf003b002c00ec5d1003b2b6c00ec3bf003b087c00ec3cd003b00c400ec315003b133c00ec921003b185c3c04017959e005e1e280178022005e0008017877a2412009c00100272b3c009c0110027266c009c21f0027004c00bc7c9002f2b3400bc00b002f2b9400bc979002f223400bc0e3002f174400bc9c1002f173c00bc5c5002f0f3400bc01d002f046400bc045002f14bc00bc781002f2b9400bc2ab002f199400b401d80160076572801d80260076567801d802200764cd801d92f2007610f801d81c600761e6801d8ba2007618e801d87c600762e2801d8b9e) (q (ReplayFast.packedGroup 6 0x401ac9d1006b00d401bc01b006f038c01bc03700772b6401dc97900772af40d0400d81c60036568800d800200364e8800d806a003600d800d957a0036006803b804e00ee4bc803b950a00ee01b803b95b228f201bc019006f2464000400d95a20036000800d93a2003601a800d80360036013800d806e00364bc800d807600362e1800d801a01065698041927a010622e804180720106071803f80c600fe45a803f800200fe27a803f891e00fe571803f83ba00fe4758ace801b2b44006c037001b2af4006c001001b2744006c035001b006c006c03b001b170c006c979001b0064006c027001b22bc006c8a9001b22c4006c00d007f2b8c01fcae1007f255c01fc605007f0aac01fc0e3007f0a3c01fc84d007f172c01fc179007f024401fcacf007f2b6401fc729007f1d9c01fc6ed007f07543f7403b803200ee071828a806f2b4401bc001006f274401bc035006f006401bc9c1006f2b4401bcabd006f2b4c01bc93d006f00dc01dc5c3007722c401dcae300772b4c01dcacf0077175401dc8e700f500de000803793a200de01a8037803600de00c803781c60a2a01ac035006f2b4401bc5c9159d00d655e8035804e00d60008035800600d601b8035806a00ee2e5803b84f200ee0bc803b95b200ee51e803b807600fe4bc8a8480772b6401dca3d0077009c01dc8af007722a401dc3ab007715c43f74037893200de01b803b89162b3a01bcb3b006f000c01bc019006f2b4c01bc0e30cbd00d60018035803200d655e8035806a00de5698037833e00de49c803781c60a4a01ac003006b006401ac001006b2af401ac027006b038c01ac035006f2ce401bc49b006f0a4c01bc493006f1f9401bcae3006f2b3c01bc88d006f1d2401bc829006f175430f4035927a00d63d78ace8037006c01ac001006b268c568401b803600d64e8803595d60882019c5490065006e00d822080670eec568401b959e006e00d803395a6087a00dcaeb00372af400dc93d0035005610c855080132b4c004c4e500130054004403195c600c61d48064804f1e44013c78d004d00be021802f871200be322815a805b1b545724029871200a6299802982961872013c00115a1009656980258bda0096300802e80170f1400540238ba22b3a00ec01d15b100860538728803f023c14e4007916a001e45880079166001e0038ae2803b1bac00ec6ed00a500662e88ace802f0174566401388221c5a008c1c315b1003e0768270801722d4005c45714f10026569800991fe00ba002c5e515c10006000800595822b92000cae50003003c000c00b00030004002caeb000b0ef4002cacf000b1744002cadb000b0884002c023000b23ec002c011000b0014004cae300131dfc004cae1001300ec004c3df00130234004cacd00131394004c51700131dbc004c7d500131f4c004c091001300b4004c0e300130f8c004c5c300132da4004c97b00130024009c019002704dc009cad900271154009c01700272b5c009c45f0027061c2824009800a00265718009908600264bd8009801e00260058009800200265758009877a002656780098ba2002656d800984420026011800991f6002600880098efe00265708009807600261ef8009811a0026566800989ca002628b80098ede00263ea800981160026049800981220026016800981c6002618e800987c600262e180098b8a00262e78009830a002601880098c82002600f8009904a0092002cae5000b008c002c00b000b0004002c00f000b2bac002cacf000b00b4002c3bd000b1744002cadb000b0884002c005001307a4004c1510013004c004c34500130044004c08d00132b34004c08b0013024c004c0910013038c004c31d001323ec004c5c3001325e4004c009003b007400fc859003f0e242eb401d959a0076272801d8ba2007656d801d87c600762e1801d8b8a00762e7801d8b920076071801d84de007600e801f80c6007e037801f819e007e56c801f80d6007e231801f8f02007e486801f8672007e332801f90ca175a00ec3df003b2b6c00ec041003b1acc00ec4cb003b2b6400ec243003b04cc00ec0d7003b115400ec05b003b196c00ec9b7003b219404f400595ca00160de8005959e00160718005801600162e88005801e0016575800595b600161108005863a00160008005877a001601680058b8600164bc8005801200160f98005800200160058005801e00165758005877a00164bc8005802200160468005959a001604580058046001656780058ba2001656d80058442001647d8005805a00162e180058de200165708005800a007601b801d90b200762d7801d8712175a002cad7000b2b3c002c00b000b003c002caeb000b1744002cadb000b0884002c001000b0ef4002c979000b00b4002c5c3000b0024002c3df000b0f8c002c023000b1364002c573000b159c002c559000b186c002c013000b0044002c08d000b2b34002c08b000b024c002c8fb000b1714002c5cf000b038c002c26f000b001400ec271003b007c00ec06f003b142400ecad9003b14d400ec83d003b1f0c00ec9330039007e046801f959a007e272801f8ede007e020801f8d66007e3ec801f95b2007e22a802080270004009c34500270044009c08b0027024c009c0e30027002c009cacf00271744009c00f00272bac009cadb00270884009c31d0027) (ReplayFast.packedGroup 6 0x17d200ac019002b2b6c00ac001002b002400aca3d002b2b6400ac00d002b05e400acaeb002b088400ac003002b038c14540078076001e01380078e2e001e1e1800789a6001a009caeb00270024009c003002700ec009c02700270afc009c01310b10036004800d8032003656d800d80060036071800d851e003600d8ae48013038c004c00100130064004cadb00132b3c004c02b00130074004c03b00132b94004cac100130034004caeb0013006c004c0430013002400ac04b002b014c00ac8b5002b22bc00ac8a9002b22c400ac7e9002b0eac00acae3002b02f400ac025002b28f400acad9002b005400bcad7002f005c017c051005f0104017c50b005f074c43340178032005e56d8017802e00be572802f807600be021802f958200be004802f809600be458802f95c600be0cf802f95a600be56785d4802b007400ac019002b2b6c00ac017002b2b9400ac03b002b010c00acac1002b002400ac04b002b22c400acae3002b28e400ac001002b067c00acad3002b2b3c00ac5c30029009600080258032009656d8025802e00960cf802595a600965678025803a009657280258b8600961f780259472009656b8015804a1752004cacf00130074004c0170013170c004c03b00130064004cadb0013067c004cad300132b94004cac100131bc4004cae100130034004caeb0013006c004c49b001329ac004c28f00130fbc004ca3900132b5c004c009002b0054017cacd005f222c017c843005f00dc018402b800200ae0198ace803b005c00ec03b003b2b9400ecac1003b010c00ec045003b0074015c8e70c5d0076071801d8032007656d801d802e0076572801d833e0076569801d92660076013801d80760076560801d80860076022801d91620076571801d808e0076459801d915e0076006801d95d60076026801d893600762e1801d8de20076570801d80360076000801d805e00761d5801d851e00762e5801d80560076192801d864e007601e801d89a6007600e842280570064015cadb0057005c015cae500570034015caeb0057010c015cac1005700ec015c04d0057126c015c01b0057067c015cad30057009c015c04f0769005e07180178032005e02180178076005e01a801795d6005e0158017802e01262308049871e0126457804a80570064015cadb0057006c57240178032005e56d80178086005e01d8017804e005e1498017871e005e01a801795d6005e2308017809a005e2c88017959e005e1f7801795ae005e28380178032005e01d80178086005e1458017871e005e01a801795d6005e2308017959e005e00080178096005e3f48017916a005e02980178056005e27f801783ba005e00b80508087029c00040418ab6043201dc97915c900d60068ae4805f00bc147402380460a3a008c6ef002100be12e802f84aa0082016c063005b0354016c0d3005b0d141dc4021805a0086000802195ae008656c80218dc600863bd8021959e00860198020803f0d0c00f400d801a00be00c8ada805b0004016cae5005b00b4017c02f006b0e3c01ac003006b1a3401ac6a3006b028c01ac4f9006b0edc4c2402f95ca00be560802f81c600be572802f803200be56d802f803600be016802f800200be56b802f95b200be371802f863a00be01780358f8600d601d803580920eda017c797075900b6572802d95b200b656b802d805e00b656d802d971200b60168034805f038c017cae5005f0004017c02f008302c4020c84500832b84020c043008301645754037868a1212017cae5005f2e24017c041005f00bc01bc001006f015c01bc05d006f2b4c01bc225006f017c01bc5c3006f2b3c01bc03700c3174414740378b9600de303803796e200de56c803795ae00de371803795ca00de4bc80378a3a00de01b8061876e018613188d280bf008c145405d8bee000202cc5f700b3181402ccad300b32b3402cc3871351015e5758057891a274202ac05300f9002e013800a80a722cc0254035806a014e000805395a2014e56d80538f2e12f2026c0271501012e0138a78804b009441b4049804e019a023c819000101160138a8480872234567404195ae010657280418082010e4d580438086011624d804595d60032021c38f00870004021cad900871b8c021c02700870034021caeb00871264021c7a100872574021ca3d00872614021c10100872a04021c9df110901061c78041805e010656c804195ae01065728041800201060208043801a010e4bc804395d6010e24c8043947a010e429830c80830e3c020c49b0083125c020caeb00831e84020c31f0083237437c402f95b200be56b802f95ca00be000802f937600be4da802f937a00be020802f806a00be017804395a6010e49e8043924a010e414804395d6010e24c80438936010e013804391be010e46c80cc806b2b6c01ac777084100be56b802f805e00d659c803595d600d2017c119005f000c017c19f005f2b3c017c001005f00ac017c02f00870034021caeb0087126c021c02700870d8c021c051008728f4021c30d0087141c021c17b1501010607180418046010656d804195ca010600d804195b2010600080418ef60106000804195b6010656b804195b201063718041851e010601d80418b9601061db80668077086c01dc20308d100de11b8862806b006401acadb001b003401ac8b3006b))) (q (ReplayFast.packedGroup 5 0x1e56d800795d6001e11280078076001e57280079582001e27580078836001e1ef800790b2001e003800d80420036021800d81c60036147800d8b96003602d800d801e0036037800d959a0036046800d820e00360f6800d891e0036114800d801a012a007c007001f2b94007cac1001f170c007c009001f00ec007c001001f009c007c6ad001f220c007c705001f181c007c3b7001f1364007c21b10650036037800d89e600b2003c03b000f0014003cad3000f0064003cadb000f00d4003caeb000f2b94003cac1000f13ac003c007001b0894006c009001b000c006c00d001f106c007c205001f038c011400d800a0036569800d8032003656d800d806a0036575800d844a0036004800d80060036021800d807600361de800d900600360718022800f0014003cad3000f0064003cadb000f00d4003caeb000f0894003cad7000f001c006c0e31131001e01d800795ca001e56b80079582001e2e18007800e0036317800d89f20036007800d951a0036543800c801f2b04007c019001f2b6c007c005001f2b4c007c035001f2bac007c225001f0024007c003001f010c007c03b001f009c007c3b5001f0114007c2e9001f236c006c019001b2b6c006c005001b2b4c006c035001b2bac006c225001b0024006c003001b01b4006c0e30045001e01d8007800a001e56980078032001e56d8007806a001e575800795ca001e56b80079582001e2758007844a001e00480078006001e003800d81c6008a003c019000f2b6c003c035000f2bac003c225000f0024003c003000f010c003c03b000f009c003c5cb000f0fbc003c3b5000f0114003c41b000f23643c340058032001656d8005800a001e00d8ae4800b0014003c019000f2b6c003c027000f010c003c001000f0024003c5f7000f00cc003c729000f000c003c03b000f001c006c045001b22bc006c8a9001b038c006c28f001b216c006c6ad001b00fc006c051001b064c007400795822b92002c013000b0024002c001000b17dc002c03b000b009c002c015000b170c002c6ad000b010c002c033000b1ca4002ca3d000b0034002c019000b2b6c002c273000b2b64002c179000b2bac002c221000b2e4c002c011000b01bc002cacd000b0234002c007000b0154002c02d000b07b4002c4d3000b0544002c01f0009004e00c801395b6004e00480138002004e2fb8013804e004e01d8013802a004e47e80138b86004e35680138182004e02180138066004e3948013947a004e56c8013801a004e0bc801395d6004e11080139726004e127801395ae004e37380138026005e1c4801789d6005e01480178072005e21e80178b8a) (q (ReplayFast.packedGroup 2 0x656d8001800a00065698001806a00065758001844a0006000800781c60a2a000c001000f001c005c1470017038c005c03b00172b94005cac10017001c005c00b001b010c006c001001b009c006c6e5001b0f94006cae3001b011c006c47103c1001e002800795a6001e01a80078012001e00180078032) (ReplayFast.packedGroup 0 0x5678001933a000656780018012000600180018032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0xa000000200000000010020020000000000010001000000001020000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa000000200000000010020020000000000010001000000001020000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0xa000000200000000010020020000000000010001000000001020000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 60, 96, 112, 161, 173, 184, 225, 253, 255] 0xa000000200000000010020020000000000010001000000001020000001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

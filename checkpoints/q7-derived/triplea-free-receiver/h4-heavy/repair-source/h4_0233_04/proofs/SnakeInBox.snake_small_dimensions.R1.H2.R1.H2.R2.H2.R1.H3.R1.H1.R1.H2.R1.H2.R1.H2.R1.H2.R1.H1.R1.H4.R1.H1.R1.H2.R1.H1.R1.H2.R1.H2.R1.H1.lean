import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13ee764ea)) (leaf 0x16e2cc53897)) (.fork (leaf 0xde19c31847) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe37c6785f)) (.fork (leaf 0x340580a012223044010) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3346588d)) (.fork (leaf 0xfa1ec3685d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c230450891) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x164ec2298)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e21c437831) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1762744d893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e430841) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45588b) (leaf 0x127e48276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14785e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1c43684d) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x10b13f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234466851)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10f1fb)) (.fork (leaf 0x16e2a453827) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x17def42a6)) (leaf 0x19231c44849)) (.fork (leaf 0xf21dc3a859) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1ba2744681d) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x4004047f0fc1f03c060080)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 40 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 51 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x148689288)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe21a424829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a2644a885) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x16fed85ae)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10d19b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3185309611021c41006) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622b45288d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x157ea854e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1de1c43784f) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422644a889) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021fc3e861) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023f46e87d)) (.fork (leaf 0x1d22a453829) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1578fe)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10d1ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a27446885) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x64048)) (.fork (leaf 0x1762d4598a3) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 54 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 47 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x143856)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21a433849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6c861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d42e83d) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1161f5)) (.fork (leaf 0x1c62cc528a3) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x14e86c)) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17626c4988b) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1c236464859)) (.fork (leaf 0x3105209411822042804) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1546a1540)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1de1c43786b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e25c43817) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ae35469853)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x184f022aa)) (leaf 0x1d234464849)) (.fork (leaf 0xf21a42c839) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x14227c4b88f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1962ac4788b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 46 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x14ce9228a)) (leaf 0x1762cc5583b)) (.fork (leaf 0xde1ac3182b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20238468861)) (.fork (leaf 0x10f195) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16a2b452885) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x176ee62a2)) (leaf 0x1ae31c43847)) (.fork (leaf 0xf21dc33857) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x15226448889) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023fc788c1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x15eeb6294)) (leaf 0x2023045f841)) (.fork (leaf 0x10a16f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43c861) (leaf 0x123896))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x2b3)) (leaf 0x19a32c4584b)) (.fork (leaf 0x10317b) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1e23b458871)) (.fork (leaf 0x1422744c821) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda19431845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 44 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 56 6 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 49 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(start h 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14167b284)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x9a11406805))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x116a2b)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a23344684d)) (.fork (leaf 0x1021f43683d) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x10e1f5)) (.fork (leaf 0x1101a1) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x14d8ea)) (leaf 0x19a32462885)) (.fork (leaf 0x1e21c436851) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1762744d81b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3043085109211421842083) (leaf 0x124818))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a2ac4582b) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x15369f53c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x10216d) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1ca38c51863)) (.fork (leaf 0x16e2644b817) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1e234464851)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x121812))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16e2bc53827) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x181efc2a8)) (leaf 0x1b232462849)) (.fork (leaf 0xf21d434839) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c45883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x112201)) (.fork (leaf 0x1822c4568a9) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 41 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 46 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(bitC h 63 1 2 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x14585a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xda1ac3184b) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1c236468861)) (.fork (leaf 0x13a25442815) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15a2a452825) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1736df2a0)) (leaf 0x1ae32463847)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x19214424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1422744d88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f636c6989b)) (.fork (leaf 0x19226444885) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14a864)) (leaf 0x2023045f8b1)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c718c7)) (.fork (leaf 0x13225444819) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc3c841) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x158880)) (leaf 0x1b63346588b)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f899) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf3)) (.fork (leaf 0x1ea2d459895) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x145e84286)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21a432829) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c237c50861)) (.fork (leaf 0x13a2644a885) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1fa1f43683d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x16ced229c)) (leaf 0x10e1c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x18e23c43883) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1622b45588d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x156ea6290)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1de1c437867) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b22644b895) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ae34c49853)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x122814))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d22a4538a5) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1887092ac)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11b806))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1121dd)) (.fork (leaf 0x15a2744888d) (leaf 0x12789e))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 42 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 53 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 61 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14f69728c)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe21b43584d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13225c49887) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233464891)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x120810))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e05c09807) (leaf 0x17a6ed2a4)) (leaf 0x1d2344648c7)) (.fork (leaf 0x106a0b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744a81d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444809) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x2023f4708c1)) (.fork (leaf 0x1de2c45788f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x161ebc296)) (leaf 0x20230450841)) (.fork (leaf 0x1e21c43786d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0x2022043e871) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x2023fc7d87f)) (.fork (leaf 0x15e2b45582b) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2bb)) (leaf 0x1da344668cb)) (.fork (leaf 0x1fa2043e87b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c458871)) (.fork (leaf 0x1822844c891) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1be36c6785f)) (.fork (leaf 0x1a22444788d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x17e2dc598a7) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 45 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 75] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(start h 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x142854)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xee19c31847) (leaf 0x11221404805))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1a626c4a893) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x165ec4298)) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b434831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1131e9)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1c23646b899)) (.fork (leaf 0x12621441803) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x2023fc6f87f)) (.fork (leaf 0x1762b45582b) (leaf 0x128649490)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x152e9e28e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1da1c43684d) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2644b887) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234464891)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1141fb)) (.fork (leaf 0x16e29c51887) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1548f8)) (leaf 0x1d2344648c5)) (.fork (leaf 0xf21dc34839) (leaf 0x11a804))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1da3345686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3846e85d)) (.fork (leaf 0x15623c4688b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x10e201)) (.fork (leaf 0x1822c4578ad) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 51 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 46 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(bitC h 63 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x14968b288)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xde1b435863) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237450861)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15a2a452885) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1706d95b0)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x19214424847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11719b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1f636c698cb)) (.fork (leaf 0x19226444887) (leaf 0x12589a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1da2c45688d) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x15aeae55a)) (leaf 0x118a2f)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422644a819) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ba35469895)) (.fork (leaf 0x1021fc3c871) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d22a452889) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x18c7112ae)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x2702e02003906c0d014018) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2344280d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x70060)) (.fork (leaf 0x16a2cc52895) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 100] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 48 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 20, 12, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x144e82286)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21a432849) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c68861)) (.fork (leaf 0x16a2644a893) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c62cc538a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x16bed029c)) (leaf 0x19a31442845)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1b23244c859)) (.fork (leaf 0x12e23c44887) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1161ab) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1488e0)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21bc3384f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644b895) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1aa34c49853)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xced96242))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1622a4538a5) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15687c)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1f43d86b) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1be2844f88f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2744688b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x5602c)) (.fork (leaf 0x1822c456831) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 42 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14685c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd618c2582b) (leaf 0x820f41081d))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x20238450861)) (.fork (leaf 0x115195) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b452825) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x152874)) (leaf 0x1d2324638c5)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x119882))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1e23b45686d)) (.fork (leaf 0x1422744a88d) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a44c889) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x2023f4788e1)) (.fork (leaf 0x1622bc5588f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x14b8e6)) (leaf 0x1822c450841)) (.fork (leaf 0xe21bc36851) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c69897)) (.fork (leaf 0x1021f438861) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762bc568ab) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2b7)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021f43d875) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1e23a468871)) (.fork (leaf 0x1822844e821) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1422444788d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea19431845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(start h 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14267d284)) (leaf 0x17e2dc53837)) (.fork (leaf 0xe21a433849) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d43683d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1111f5)) (.fork (leaf 0x1c629c528a3) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x168eca29a)) (leaf 0x19231442845)) (.fork (leaf 0x1e21c434851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1b235464899)) (.fork (leaf 0x113183) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1762ac5182b) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x153ea053e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe1c43786b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1ce38c51863)) (.fork (leaf 0x16e25c49817) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e29c43827) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15587a)) (leaf 0x1d232462849)) (.fork (leaf 0x1021e434839) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1fa3746689d)) (.fork (leaf 0x15626c4788b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x42004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 46 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14be9028a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf61bc35863) (leaf 0x14226410819))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1c236450861)) (.fork (leaf 0x1aa2d44a885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x173ee05be)) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x19216424809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1922a444885) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15deb4294)) (leaf 0x2023045f8a1)) (.fork (leaf 0x10716f) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043f871) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18ff182b0)) (leaf 0x1d63346588b)) (.fork (leaf 0x10117b) (leaf 0x11c808))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e899) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x15e23c4580f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x7e07c)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 44 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 55 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 49 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 63 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x144858)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21c434829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1c2374688a1)) (.fork (leaf 0x1aa2744c895) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6588f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x16a2a4528a3) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x14f8ee)) (leaf 0x1181c5)) (.fork (leaf 0xfa1e43a865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18e25c47887) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15a2ac5288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1576a754c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xfe1c43782f) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x820e418821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c897) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0xd0599244))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023f47a87d)) (.fork (leaf 0x1d22c4548a7) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x188f0a612)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x43)) (.fork (leaf 0x16e2d459893) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 54 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 47 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15069928c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1c436865) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x10413f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x13225c49817) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1dc3785f) (leaf 0xc958b240))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x16e2a453887) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b812) (leaf 0x153876)) (leaf 0x1d232463889)) (.fork (leaf 0x10a177) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1c23746a89d)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x12681c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x20238460881)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14c868)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21bc28831) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e438861) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2ac5188b) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2bf)) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1c230450899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a22844888f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1201c02803)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 45 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 27, 43, 75] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(start h 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13f6774ec)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xde19c31827) (leaf 0x9211404805))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1a625c4a893) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c4684d)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c230450821) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1656c3298)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21b434851) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x10e1e9)) (.fork (leaf 0x13a26c4981b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c430841) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1478de)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1da1f43886d) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x16e2644b887) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb215424819) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e6f52a6)) (leaf 0x1b2344648c5)) (.fork (leaf 0xf21dc3a839) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13623c4688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x1622bc568a9) (leaf 0x130e5a4b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 40 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 51 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x148e8a288)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21a424829) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023846e861)) (.fork (leaf 0x13225442815) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c6388f)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1706d929e)) (leaf 0x19e32463847)) (.fork (leaf 0xf21d432855) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x11519b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1be36c6989b)) (.fork (leaf 0x15226444887) (leaf 0x12581a))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15a6ad558)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1de1c43782f) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b22844c895) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3e841) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1622a452889) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18bf102ae)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x114a27)) (.fork (leaf 0x14227c4e899) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19a2b446885) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 48 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1438d6)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21c434865) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846f8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x14e8ec)) (leaf 0x1ca33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17626c4981b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23644c859)) (.fork (leaf 0x3105209411822042882) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3dc778df)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x148860)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfe1c437867) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b635469853)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xce595242))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1131a7) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1857032aa)) (leaf 0x1a232444849)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1660ec19813) (leaf 0x1fa3744e85d)) (.fork (leaf 0x15a2744688b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x54028)) (.fork (leaf 0x1e2304588ad) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 60 7 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 89] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14d69328a)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf61ac3184b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c234450861)) (.fork (leaf 0x114195) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1ec3785f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1776e72a2)) (leaf 0x1b2324638c5)) (.fork (leaf 0xfe1dc33857) (leaf 0x119802))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226448889) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc708c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14b866)) (leaf 0x202304588a1)) (.fork (leaf 0xe21bc36869) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43c841) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2b5)) (leaf 0x1d636c678cb)) (.fork (leaf 0x104a07) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c474871)) (.fork (leaf 0x1c23045089d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12223c46889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xda19431825) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(start h 2 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x141e7c284)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21c434867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1a626c4b893) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1d43685d) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10f1f5)) (.fork (leaf 0x1151a1) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1686c929a)) (leaf 0x19a32462845)) (.fork (leaf 0x1e21c436831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d81b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1c23646a899)) (.fork (leaf 0x10ea1b) (leaf 0x124898))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1d62b45582b) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x153ea028e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x10616d) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae2644b817) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1e238468851)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x121892))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc53887) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x181efc5f6)) (leaf 0x1d232462889)) (.fork (leaf 0xf21d42c839) (leaf 0xb4561234))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19623c45883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x116201)) (.fork (leaf 0x1622b454891) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 52 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(prev h 59 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1458da)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xda1ac3182b) (leaf 0xc216410819))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023846c861)) (.fork (leaf 0x1aa2d44e895) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2a452885) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x173ee02a0)) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13222442809) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14a8e4)) (leaf 0x1822fc58841)) (.fork (leaf 0x10616f) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c718a7)) (.fork (leaf 0x14226444819) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc38861) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x158900)) (leaf 0x1b63346584b)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23b474871)) (.fork (leaf 0x1422744c891) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1c237c6b85f)) (.fork (leaf 0x13e2444780f) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x7c078)) (.fork (leaf 0x1ea2d452895) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x146685286)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xf21c434849) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a2744c895) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x14f86e)) (leaf 0x1151c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14e25c47887) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12b64f278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1576a7290)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xfe1c43784f) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644b889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1b634c49853)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x122894))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622a453889) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x188f0a2ac)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11b886))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1141dd)) (.fork (leaf 0x19a2744888d) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x60040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 42 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 54 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14fe9828c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1b43584d) (leaf 0xfa1741e81d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16e2644b893) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x120890))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x17aeee2a4)) (leaf 0x1d2364648c7)) (.fork (leaf 0x108177) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744681d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1922a444809) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x2023c4708c1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1626bd296)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21bc34831) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1d2394648a9)) (.fork (leaf 0x17627c4e89b) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f430841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2bd)) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xbc571238))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1e234458871)) (.fork (leaf 0x1c22844c891) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x14224447889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x17e2dc59897) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 45 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 50 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(start h 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1428d4)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xee19c31827) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1151df)) (.fork (leaf 0x1a625449883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x14d86a)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b428831) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1b235c64899)) (.fork (leaf 0x14621c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1d62b45588b) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x15369f28e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1d639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c234464851)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1161fb)) (.fork (leaf 0x16e29c51827) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1816fb2a8)) (leaf 0x1d2364648c5)) (.fork (leaf 0xf21dc2c839) (leaf 0x11a884))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623c4688b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x110201)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13165b4b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(bitC h 63 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x149e8c288)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf61b435863) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023846c8d1)) (.fork (leaf 0x16a2744a885) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1508f0)) (leaf 0x1ae32463887)) (.fork (leaf 0x105175) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422744d895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x15226444885) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15b6af55c)) (leaf 0x1822fc588a1)) (.fork (leaf 0x1de1fc37867) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b22644a889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021fc3c861) (leaf 0xd259d244))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1622a444829) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x18c711620)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1822844f899) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x105139) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128820))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x73)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 48 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 2 (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x145683286)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf21a432849) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1fa1f43685d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16c6d129c)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17626c4581b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x14e23c44887) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1622b4558a5) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1566a5290)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21bc3382f) (leaf 0xc216428849))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c69853)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15229c52889) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1568fc)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1f43d85b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10f1dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x12781e))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x5a034)) (.fork (leaf 0x1e2304588a9) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 42 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 53 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1468dc)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1c43686b) (leaf 0xc21741081d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x13e2644b893) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a29442825) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1528f4)) (leaf 0x19231c62889)) (.fork (leaf 0x105177) (leaf 0xb0559232))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x2023f4788c1)) (.fork (leaf 0x1622bc5388f) (leaf 0x12f6574ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1616bb296)) (leaf 0x20230458841)) (.fork (leaf 0xe21bc36831) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1d239c648a9)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021f438841) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62bc568ab) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2b9)) (leaf 0x1b632c4584b)) (.fork (leaf 0x1021f43d86d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023c468871)) (.fork (leaf 0x1c22844e821) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1622444788d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea19431825) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(start h 4 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x142e7e284)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe21a433829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1141f5)) (.fork (leaf 0x1c62ac528a3) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1696cb29a)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e21c428831) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1c236464899)) (.fork (leaf 0x12a23444885) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1546a128e)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21bc3584f) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1d638c51863)) (.fork (leaf 0x16e27c4b817) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1131d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x2023f47d87d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1558fa)) (leaf 0x1d2364688c9)) (.fork (leaf 0x1021e42c839) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14227c4d88f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746685d)) (.fork (leaf 0x19626c4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc216428821) (leaf 0x4c018)) (.fork (leaf 0x1622b454831) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 41 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14c69128a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xde1ac3184b) (leaf 0xf21641c819))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x202384688a1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xc6585308))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2a452885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x151872)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3846e8db)) (.fork (leaf 0x15222442809) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10615f) (leaf 0x2023fc788e1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x15e6b5294)) (leaf 0x1822fc50841)) (.fork (leaf 0x108a0f) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f43c871) (leaf 0x123816))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18ff1862e)) (leaf 0x1d63346584b)) (.fork (leaf 0x102a03) (leaf 0x11c888))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c476871)) (.fork (leaf 0x1c22844e899) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c237c6785f)) (.fork (leaf 0x19e23c4580f) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x7f07e)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1448d8)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1d21e438869) (leaf 0x420740c815))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c237468861)) (.fork (leaf 0x13a2644a815) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x10d1f7)) (.fork (leaf 0x15229451885) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x16fed829e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c698cb)) (.fork (leaf 0x18e29c47887) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x157ea8290)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1de1fc3886f) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b22644b889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021fc3e871) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023f47687d)) (.fork (leaf 0x1d22a453889) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x15787e)) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15a27446885) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3)) (.fork (leaf 0x16e2d459833) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x150e9a28c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe21b43284d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc3783f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1538f6)) (leaf 0x1d232463849)) (.fork (leaf 0xf21dc3a869) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x113189) (leaf 0x12689c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x4004047e0f81e038060080)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14c8e8)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c437851) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xca15422805) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x13a26c4988b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e438841) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x2023fc7b87f)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x63e)) (leaf 0x19a32c6288d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a22c44888f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x2a04c02803)) (.fork (leaf 0x17e2dc59837) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 45 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [99, 116, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(low h 128 [126, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(finish h)⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x368c0fdcc331b49030e0618d9a83d336fc0f4cdbd03d335640f4cc231ab500f60f2803d807a35a20f2c1e503d3079c6a941e583ca07a60f08d4283cb07740f2c1e91a65009e07b802683bb03dc0eec1e51a4103de07b81dd83de343207bc1dd01ef07c407bc1d501ef33dc07bccf901ef33b407bccef01ef337c07bcccb01ef331407bcc05198d009e01380f783ca03de0f480f7807a03de0f380f783c203de6dd80f7818603de6cd80f79b7203de6d280f79b4603de69080f79a6603de6a180f79aa603de6b480f79b0603de6b180f79aca03de6ac80f79ab603de6a880f79a8203de69880f79a3e03de68b80f79a3203de07b81fb8d5a2f42061c03d01870774061c1ef01870794061c1e901870784061c1e7018700d4061c0c303f707640fdcd6703f733dc0fdcd8103f734340fdcd9d03f734840fdcd7d03f734cc0fdcd6303f7350c6a9403d807a07ee0f38d54807b00f40fdc1e11a8900f60f4803d807a34d20f4c1e503d307a469241e583ca07ee0f78d0e83cb07740f2c1e519f907760f881dd83ba33820f8ccd903e3066466d41d99b1607660ec8d88804f009c0f8c1e703e307840f8c03d03e307a40f8c1ef03e307940f8cd9f03e336840f8cd8903e3362c0f8c03503e336040f8c0c303e3359c0f8cd5503e335140f8cd3503e334940f8cd0f03e333ec0eccced03b3303467740c39b16030e6c480c39ab2030e6108d5a806b362c01acd89006b35bc01acc271ae1009e013803583d200d601e803583ce00d60f0803583de00d60ee80359b0a00d66c380359ade00d66b8803583b200d668780359a4a00d669a80359a8a00d66aa80359ace00d66b480359ab200d66ad80359aa600d66a180359a6600d669080359a1a00d601a80c399c2030e67b80c399da030e67780c3818607c632b8bce806b336401ac03519b507660f281d983ba076667d81d999fa076667781d999c2076605e8cda804f0764013c1e7004f0784013c03d004f07a4013c1ef004f0794013c1dd004f0754013cd6b004f35b4013cd59004f3554013cd45004f34d4013cd23004f3494013cd17004f343c013ccfb004f33f4013cced004f338c013c02703e3331466541e983de07a60f48d1083df34140f7c19f1a0d07660f381d983b2355a0f3cd4903cf000c6a541d983c207660ec8d4683c334e40f0c1ab1a75076601e81d983b234da01ec1f1007b07a401ecd27007b34a401ecd17007b344401ecd05007b00f468341d983b207860f88d2a83b307840ecc1d91a2907860f381e183c2340a0f3c1ef03cf079c67541ef83f607be0f78cd683f743f40fdd0fb198507c60ec81f183d2344a0ecc1e103b3076468041e183ce07860f08ce883cf07bc0f3c1e719a907be87d81efa1f233020f4c1d903d3079467f41d983c207660ec8ce683c3079c0f0c1e119a5079e87c81e7a1ee32fa0f2c1d903cb077467241d983c207660ec8cd083c343dc0f0d0f5197907760ec81dd83aa333a0ecd0f503b343cc65d41d5a1e607568788cb883a3074485941d3a16207465f390ae8017002c7b141cd80163d820e5c00b1ebd07260058f5c838b002c7ad41bf9eb2002e5ee8f5680130024005cc71001506ee00481bb98de002a003c009000f31b40054005800a001e6338006836b00140dacc65000d06ce00281b398c6001a0d8c009036330fc0054003800a000e60e800680030004001cc19000506be00081af982e000a0d6c001035b305400141ab800206ae6098002833f00040cfcc0f0005066600081999816000a0cbcbe9032f2f7c5fd419197ce06465ee8bf8831f2f7c0c7cbe917ed06265ee818997ce2fd20beca99001505ee54b800a82eb2a54005416f94e2002a0b1ca6f00150586532800a82bf2984005415d94b2002a0adc00b02b7292c004415980160566523800882af26a40034155934e001a0a9c9a5000d05464d18006829f2684003414d933e001a0a5c99d000d05264cd8006828f26640034145932e001a09fc97f000d04f64be8006827325ec003413792f2001a099c977000d04be4ba8006825b25bc003412b92ca001a094c963000d049e4af8006824b001c092c9570009048e003812392aa001208ac007022b254c0024111923a000a087c7bd000504263dd8002820f1edc00141038f6a000a080c717001503fe389800a81f71c4400540f98e1a002a075c6df000503a636d800281cf183c00340cd8c1a001a065c60b000d03263018006818f000c063c5eb000103162e880028183173c00140bf8b2e000a05ec595000502ee2188008816b10b400440b388560022058c429001102be2128008815b101c00440ab88060022051c3ff0011027e1fc8008813b0fdc004409987ea002204bc3f30011024e1f8800881230fbc004408f8012023e1f6800a811b0024046c3eb0015022e192800481130c84002408786320012042c3150009020e0028083861e001a040c2e9000101fe0d5800080fb057c004407b82ba0022039c15b001101b60ac800880d70554004406982a60022033c12d00010196095800080c7049c000405f824a000202dc09300090166048800480a7023c0024051811a0012026c08b000901260438004808b020c000404380d60002020c069000100fe0338000807b0194000403b80c6000201cc043000100d60208000804b00f400040238076000200fc0390001) (q (ReplayFast.packedGroup 6 0x12bc85f43f397a20fce5f183f382360fce08e83f380f20fce60383f2883f2f4420fc11f083f028420cc7f517ad105e87090e48817036c205c0e50561101e3ec8328880b27345b6440383c62faa10bc21717b105c63388bce82db05c40b6c16d17e106160b98185830a0642200cd6f080319246b843ff9c4e0ffe3a08e2887fb107c5f543fb97c60fee48a83fb993a244a1fcc36f07f30dec0c443f783de08121fac57d07eb0d1c1eb42979eca0a5e44a8f66851f3df4147cf7f051f0a3c14bc29717e10fce48b83f391122f321f8c63b07e3191c0c743ef922a2f8a1f6cb9f17dd0fae3378bce858f1104163c443058f0b1c3d343e9872a0fa61cc818887cf03641f3c0e103110f96423881680b32f6402cc21300b3016410b43c183be0f021eccbdb10f90f4647183d191da2fca0a2cbe3028b05141e8c14d12350186336806180c20f462dc8be0878f2f941e3c9ad078f278c51d43c197b621f2117c22f078321445ed43bb930e0eee4c6818e876b0dac1dac39507c104b65f2812d947604b60968a368767212443e43b197a20ec603b8118875f089c5eb43ad8d962f421d5c07b03210c4624e831184ea0c421d4c3a117e10e9e59483a789ce2fba1d2c3dd17c9012602483a5980600da024cbcd009301241d2c053005d04860908bd0873f19d45e7439b8e461e9a1cbc7d9072f1f7c1c9c21517b10e3e3e98bd485a72f8c169c27905a50e2613682d2870f26241c3c983031d045e08b8bd0855f0abc5f0438389421fb21bccad506f32b640cb42d58e720b521bbcbd506ef179c1b9cabf0f4d0dc64a18371928e12421b6cbdb06db2eec1b6c7d310f50d9e3e283678fa22fca1b2c8890b210d8e17c849086c3059c1b0c16906550d7e5ea835f954e0d7e3c187a886bb0cac24d435b979a0d6e604835980622f321abc9cd061908fe5f1823f97c208fe445823e868b0d1480b4343868641e21a9c34520310d3e1a2901a86930d0c83d4345a0220d160da9012868741cc1a1c1bb20e90bf63c182fc867f121c19fc48303350c5618a902e86770c548184339862a40ca19bd041066f0e8c8214333a1360cce22f909c865f0de418d432d800e0fea195c453065711340c84329907e2f62193c1b3064f127c18d40b597de02d62a880b5816a0c9e2298190864b2f6c43d432389360c8e623849486432f94190c2fb064315ac1ed431f926a28da18ec84710fd0c66427887e80df067c037c01500dd0c5e4d783179376063a18ad029062b0014815431396062f5a188c41707f502d62a880b5816a1552187c9bf061b2afc5b4430b93d6063a181cba117dd0bf63bd819685ef2f5c17bc7d90fe50bce18083d685db1f643f942eb80ea0bae0388bf085d302ac0c842e780aa0aba16cc41b05b10b9656082e5888a2f8a171c0b305c702ec24c42e189320b8662e849285bf03240c742dd826e063a16dc9df031d0b66180849285af063c16bc7dd05af18ec40a42d58e7e065a168cb2517410b2e3be82cb8f0e065a164c94705930c245f242c78bce2f8a162c733058b1c840cb42bd94722f9215ccbd905732cbc15cc699107d0ade5e782b78c760ade30a8672856b155c5f742b383760642158c33d05630cc40c44061979e018602a806180c20ac65e682b18c4219b2156c55517dd0aae31087ec85532f6c43d42a782860a9643d8bda854743bc87f42a1a1da43fa10cc2191fd50a7e10c8fe8853b08647f3429b84323f920f2c1e51d350a660f28e98852b079474b429383ca3a52148c1e51d250a360f28e90804f009c71241ff83fe3832145c1ff1c150a1e0ff8e08850b07fc703427183fe38120f4c1e91bc509ae0f48de084d307a46ef426783d23772131c1e91bb500f601e8dd084bb00f46e740a9815236ca12dc0a91b6107760ee8d7a84b307746bc40a5814a357a12bc0a51ab9079e0f38d4e84ab079c6a641e183c234fa127c1e11a7903de07b8d2e840b081468e424d840a346a0f7c1ef1a15092e0f78d0883e307c466f424983e233720eac1d51999091e0ea8cca848b43c465b424397d22cea120cbe7094908fe5ee8286847b2f74142412b97ca04ae51b812b947204ae095823d994e063a11dcbcd047700b411dcbfd005d08e639a82398e6208e65e68239808e00b2116cbe5045b11d4116c53d07c102265f2808997de02261cc80898aaa02262a98089811208b623a83e0845321fc5ed4037806e2f32113c7230fd908965f0822584da089617b82ae8447270c5b4421d964e2db210ccfdf043300047f041e59d1a07960d78e8e81870f645f2403d815200f66db803d807a030a054c1dd015302a410c403d815200f601e8d8283bb02940eec1dd1ac102a60ee80a983ca3592052cd59014b356c050c0a1014b2f44052c61f014b18a4052cbcf014b02945e640a181520286050821d979a08763118bce843335fc10ccd970433366410cc0351af107760ee821983ce35420eec1dd043307846a041dd81ee07760ee8d3081ef081407bc0f71a3d081668b82059a3201e603c820597a208162f48bd480f301e4102cbcd040b17945ea402783fe009e0138e0e83ff38040ffc1b11c05009e01381ff9bfa37a2013c1e9004f009c6f241e99bae07a60d68dd8804f009c0f4c1e503d300f40f4cdd303d337540f4cdbd03d336fc0f4c1e903ff358c0ffcd8303ff030c0ffcdb503f7) (ReplayFast.packedGroup 6 0x9262118248838739e412440f781ee070a211ce7b01ef03dc72e43fd9cc203de07b8e4287ef391c07bc0f71c550e4671780f781ee38521c2c0f71c310a2e6fa828a850f37c41434285870a0a120f3cded050903de07b81e6870b03dc6f7426b9b9a09aa1a9cdcb04d509a66e48268869f371c1344267869e099a0f0cdc304cd03de0f080f6869f37140f0c1e11b4d07760f08daa83b307740ec425984b207620f0c1e11b190d266c881e183c235ca1a2c1e11aed07560ea83f6854343a41504343a1d60a82122ccb304890cee65a824483a3074423041d383a6108a0e8c1d108c5074e0e9843486730ce42354315862a111219cc33908d90c5618a83fc86730ce41a44315862a0d0a19cd06708dd0c56832844885330a642384295852a11ca149c29307090a6614c8338852b0a5419d429385260c5214cc299204d0a5614a902485270a4c811429985320d3a14ac29506a50a4e14983448533400c23c4295a00211ea149cfff072106fe7a081be8523120c233428d891211fa138c48b0901098e25b84b2845712ec11542578962095e78484b484ab3b8425e41e583ca11a2127c2990949093614a84ae84970a4c2644249852213320e1c1c3049339dc14641e79bd609c207bcdc104c5029607b80a483c3078412b40f781ee079a0f0c24904a903de07b81e08493093c124cd2d04930934124ccf1049509161248245848a3322221c3a708850d2e1a5852186a22f82151d0e705470a8c290d0e30a434384290d0df0a430a84290d0eb0a4331f4874406180c22f3a116cc7504590df6220837c8623001c18843b387662f6a1ecc14307b10ed61da8be4863b0c745ed442590f62f6a197c1b3065d0bb61768bd6806300c45e64369884a2faa1adc35b006d084e0028368812b000c04a41b184262f620b2c1b102c9083e1078bd88a3f15445f7451d90fa2f6a28dc7af17a914663d48bd48a2f1eac5ea451591022f6a289cb9d17dd14463648bd0805f00bc5e6450d90822f62285c7f317ad14263f88bd68a0f28ec5f24505947a2f92000c001124d14064898be289fb002454d44fb836a26020d6c8d917c104c60d6813089f3154c5f7421184222f6227bc54f17dd13d62ac8bee89e7246c5f144f191ba2f82277c00714b9134e2698bea87c30f845f244ed8d862f4208dc11b17a113ae3368bce89d31fb45eb411d823a2f4208fc11f17a10f5e1eb8be4863706cc18d43df87be2f9208cc11917a1139e51b8be489c319cc5e7402d805a2f320d5c1ab0c01137e46d8be089bb235c5f044db97a2136e4e186c886fb15d41bec37d0a51135e2ba84d585f6124202ec05d09ab16ac5e744d192222f8a22aca7b08ab29dc0cb4433836625b2204c455086506de0dd8408835f06bc0db44cf85f60f5a0eac1d519e5070e0e18ea0899b070c75144c983863a92262cef71df5130677b8efc897b3bdc77c44bb9e3e3c8a25bcf1f1e4912d678f8f20845708ac79944b384563cd2258c22b1e610e461c8900a870b0e1481d4449889241ba1fec3fd21051116222908c886b10d485c44238846430221dc43b21a112be0e18ea6894b070c75444a19dee3bfa247cef71e01123677b8f0289173c7c79344899e3e3ca2241cf1f1e5512061158f3688ff08ac79c447b8722403223cc391201d11ce1c2903c88e30e1481f446f889241c2236c3fd210911ae222908e88d3070c755446784563cea232c43b21a500f601e8e2088c710d485d44618846430a013c0271c7911663e984598faa124222bc78b08af1dfc0cb4455895e2faa10ac3e704290dd65e8837586ea1156070811c889f2f94227cbab089d0d464c8835197ca0d464ca835186a22f3a179cbe505e7050c179445197ae11463ee84518c2a1fd2227c9df1475109e5f7842789b22f62113c22717ad0f764c2831687b72f5c1edc7dd084d09763ec87f4848f1a04123c687031d08160ef8bea83ff0f6c5f24033979a00ce016803397fe00ca0f8c7a717a907be5ea81ef8ef61eba0f4cbe503d30f7c0f4cc6107b90396072818883b307646c94027804e00f60ff803d807a07a66fc8de883b307640f4c03503d309646ca41d983b207a60ea81e999e607a60f781e9840a07a607b81e983c207a60f381e9814a07a601a8d7483ab07c40eac1d503d309140f4ccb503d332cc0f4c24703d333140f4cc01198d00f60f4803d807a097612d825d9b4a09766d1825d84ba113e6de844f986636fa0e1ce9d0387070c74f422b889e08ae5ec822b88a208ae5ed822b9e5e08ae1158f2c889f113c22acbef08ab3cbc22ac85d1e591146797845190a23cb2227cf2f089f08bc7964391a00a0e460d99006870b0e441c2cbe3070b0e14227cbe5089f26fc81b4391889e0e465e88391a06e0e461c89034870b113c1c2cbd1070b40dc1c2c3852069113e81b844f93a640d2224d0690893001c83543fda0fe0ff61fe907c888b421c222c009211110ee866843ba19e10ee21d844396622f6221dd0cf08770e9c8664435a16a10d618990b6884742f4211d0bf0847108c219cb1917dd108e2118bea88630644218c32b0863103c249442f86560ad2018c0330063301c018442d830210b60bb8bf088573d94215c88b1ecd10a67be84299efe10a6456842991462fca213c6150fe1109662584d287372f541cdc7c90735101e5ec8407908e101a211d0bd0847))) (q (q (ReplayFast.packedGroup 6 0x17a67f785e985923fb22f2cf7f0bcb31547be45e19eca178613e8f668bbf36942efc6891b4516fe23d85bf9cc616fe23385bf8b7e3b3a2edcfb30bb7316c7d845d99eca17664468f66847b2f8c11ecbcd047b225411e42c19f660b067d882c18582176615d8bf08bab04842eacc110239174676785d0857f3ecc15fc2bf1f61174e6b785d38c9a35c22e8c46708f5173e4e985cf938a173e4e785cf97a2173e5f285cf86fe2f8a2adc22b0ab73e9c2adcfc30ab712c42adc53b0ab73e8c2adcfbf0ab517360da818e8b9710841b145c9964e2dc22e3d0410b8f27cc82145c580f207c22e1c74f0b850b7671482dd830a389a0a8c15105b9031e063869a8b871d1c0cb45c18d161706341818e8b7f108c75b426f9eca09be1378f668b7b2cb42decaa316e116ee3ea8bd48b632f442d8c3e70239161e5f2858785b6161a2d7cbd10b5f177c2d7c61909d916b65f285ad85b614122d1c6cd0b4705541fd45a197c216862ef85a18bce16865e685a197c6167e02a8224825704dc095459d845e2fba2cdce5b0b37115c72c45998bae166616585188b2f2f842cbc2f9055d16563ea826584ca0a922c9cced0b27015c67745919d5a16463ef8eae8b1f3ecc2c7cfb10b1f16242c7c8eb0b1f18dc2c7c641031d16267d985899f6216262c4858f91ca2fca2c3c58717c905fe714817f82fe389a178c39d05e30bc41f0458d9882066a2bcc6210af316a427542db93ce0b6a0f7c51b03df07bc2bc458b9b4a162e0718da28b133ecc2c4c8f11f61161e282858799460af21c4c38917c50b7606582dc81172f94045c33101150c0e2bb830286e7178c1b9436586ca2f322c2cabf16e50d962d483648aef27fc2bb432797ca0c9e2b8832787020c9e06c83278b020c9e1588327814e0c9a2c1c3a50b0714bc269432d84f60cb22c0cbe50b0303642c0c3e70b030ac4045c3a50117022c269454f84ea0aba216c2750659019e5f2806780ce10b6067854e830305b40c0c42d032105de03a817782da05de0c88177830205de0bb82ea8af7015c0cd45798f06065a2bbc9fb031d15ce01f8573801e2fc22b4c639031d158e7d9856391d63ec22aecf910abb3e342aec5230abb3ea42aecfa50abb3f042aecfbd0abb12c42adc4af0ab73fdc2adcff50ab714942adc4bd0ab7416c25a4427908e109e4278426836f06dc0c8455997ca0fd618083f48aaf31240cd455580aa2f3202ec07909a1015e02b805d80ba2f322a9c09b0aa7029c0c4455197ca15461f4854f85620e921aac35517d515361b88305860a2f822a2cf9d1f7515067ce8fb48a773dac7c1422b9ed63e220e4c22b039106fe11581be84af095c0df44699d9611a212acecb04a909261248eb28387070c75943918722397a250ce451cbd118e1c88e6488c3391473244499c2e38b2142c2851c65079e70b8e3283ab07540f341e183c2079a07bc4a101ef03dc0e2c1c5045708ac1fec46307fb11841fec449049309241fbc3fd07230fdc1c2c391050b0e14133c28503ab077413340a583aa0292298c1d50a6102a60ea80a88a6f075429b44a183aa128207bc1d501ed07160ea81c484570754115446383aa118a230c1d508c111260ea84488493075412443fd83aa0ff21fbc1d507ed0e460ea8390870b07541c2428583aa0a12133c1d504cd0d160ea8344869307541a441dd83aa077229ac1d50a6909660ea82588a73282450344b994121a8a253cae3129d0a2625c84a683b312e414440a983b202a229bc1d91b5914d60ec853684b3096429a453184b214c21a2c3451b510d261a48da8814b02946d44537868a36ba29ac3491b5d14c60528dae83bb02940ee446588ca437225bc4b721b9149e25b90da83a342940e844c1a146074219cc339213112d625a909885330a6426045258532413a10ccfc7043112ce7e384b28a473f1425944cd9f2a3eb2264cf931f59123e7ca8fae8017002c7bc4479891e3de2148c4790521120e23c848288e711cc24144c59d863b6a1a9cec31db9079673881e4804f009c72b426b804e395212dc25b04d502a60548352868b0d146c740a5814a363a1a4c0a5069112ee86f90e4848b331c122433b998e0cea18ac315212d0a5614a84ba89830a5482844bd852a412a149c293208d12ee149904c814b02946ba41d9814a07621a2c0a5068911968658464896f4324232443ba18e10ea0e8d0ab03a1074e85481d28673418419c44b5a0be0ce214ccffb053108667ee821889673f6c10c429f9fb20a7a258cfd7053d0a767ea829c895f3f4c14e429b9fa20a6a252cfcf053512862508f8481ef03dc7b644a181ee3da2005cf550015123e7a9800a839b3d440e6448d9e9e07320e5cf4d0395122e7a581ca83933d240e444899e8e07220e2c489038906fe7a181c481ef03dc0df448981ee3d12148cf1d0521120e78d8290851b3c6414644819e2e0a32138cf1504e111fe789827084c73c44131447b9e1e098a115c47b0455095e785822a81ef03dc12b447b81ee3c3223ccef5091911ce779848c88e33bc4247446f9dde123a236ceed094111ae77584a088d33ba426044679dce1302231c4630989095677184c481ef03dc12a44639dca03de07b8ec888c33b3407bc0f71d61112607b8eb483cb3a240f2424f9d0e093a222ce85049d0936741824c886b3a04126424b9cfe092a211ce7d0495) (ReplayFast.packedGroup 6 0x3efc09fc29f027f18642f440fb832e03ee09f80fb81f620621d4c3a90cc30bd45f8465f8b861972319cbd10c672fc4319c2eb0c650ea65f283a98ad60ea624983a983fe0ea622e83a988b60ea21efc60f07bf2f941efc3f907bf0f7c32fc1ff0cbf0e541584131874204c232ec3f1102513760d684dd993a137232dcbcd0cb708ec32dc02d0cb700bc32dc04b0cb700fc5f845e98c3e17a62f486559fea12d2326cabf0c9b26cc5b64639887207ea31bc0790a3118d617a83d683f715f40fd40e581b60392319c0d7023d18c614f8631896a18c67fa8619895e186614e86198bb63ee211ec093047b111c11ec23d0c33076422544218b76108624984208b9303e42e4c0ff0a35167e08f859f9862045a1efcbe507bf0f7c2cfcc6907ad12ee0d282b285571cc415543518c3213aa19cc59f17c10c560ef8bea827f057409fc0f9032d02b640b80ad827e2062055c0ad015702ac15a41d197a20742184cbe506130c241eb42a3975a17220ebc40903af075c40940c9979e03265f280c9931e032214cc9c317a107464e184ec82d70a640b5d05502d72f940b5d0a702d705ac0e8d05b03a30ce40e8c1d105470c54151d05905470a4c151c33705472fbc151c4bb05470d4429341d1a14e07460e882a38a4e0a8e1518631897618c686c8631866618c621d8631a13e074a159c59b0567188c159453588f614d613185359e0e14d612a85358c5a14d2317d0590c170c5484f401b979a006e122801b80360cea143c2870c1509f613e8bcc8c5b396c316c7851cb112d67fb84b5853212d625e84b48bc317847bf462b8a8e030a1b5c36b17c917864558f7c86d70dac2f0c39503fd09be2f0826f84de2f3225ad05b096918a671486298b86389a313c48b0c4f3b4c313c46b08fd032627580c981920faa273cbe509cf270c27346239cb6188e72c81a98f0a06a60d48bd88b8f24d42e343d18e760f4639e83d187a20b5230fd0a70c3f0ccc260461794f6185e57f84ee8c273dfc309c8a91ef918463ec881882572f8c095c5d702550d460b5835186a2184682d8611898218460e88611862a184684e8611a0b218465c08611a0860a4a083c1070c23042428d40c597c603162eb80c58f66031606283fa8bb31764090460f97ca183e198860f8732030a306cbd90c1b1f6415c46058a8e124a2ecc37b07cd171e2208be28b270ac42c9c3e90b270dac0ff4579909e2fba209c43f0827104c248455d89261576248855d887e0caa065c98701972634065c0cb0abb18142aec3bb0abb055c5b643ad89da0eb630283ac8ab70b94248412b91d20fea064c0c9025704ac15e40bb80da02ea26bc44109ad14c62bc8bce86a30d44298c5d90b8d14962ec852586a2156a1fec5d907fb0d442ae429586a20a562ec852482d70d4414a40f782d603de2c980f6838b05ac0e2c59303890fde0b583f78b260ff21c2c593070b05ac1fb426782d6099e2c9838483cb164c1334027804e0792052c5930149118e2c98530868b164c1a243498b260d220eec59303b909662c982588517164c145c16b08c50a162c9828483cf05ac0f341d58b260752054c0a9051514de2c98536839305ac0e4c59303910a661a882988673176419c444982d6112225ac5d909690c562ec8314897b0d4425e429386a20a4a1c8c593072305ac1c841bf8b2606fe0b581be8493164c124c16b0491182e0b58e1a8c1305ac70e403d807a38ea303c50b0c0f20bc28d4605819618160a5818e863f2f9418fc9bf063d180e1f888148c0308bc300c84f17dd004e0098bf08bff24dc2ffc93b092107ee17d81fa8a8301dc2a0c38d022d0ba647482e991c22fca05dc0bb05d110b624a842d84d60caa207c453081f103c24c4415808e066a14dcfb3053723bc7d84041805e010611d804180822fc2135c4150859096e442843281031294040c29b0103176c2a0401f803e02060408bf083f710742484027807a009e13580279c82009e01381fb9c4e07ee6218e288153164c054c0a903f736fc0fdcdbd03f707ec12d45db9f92176e2ed8fca86a340741a8c3510bff2f842ffc355203d0d4680e835186a2407a2ecd0930bb30b94848403d807a05ae2ec816b979a05ae709816b82d638422eccbd50bb3384c2ecc7371c21009e71c802684b714dc12d426f84de17662ec8be0899f2f94267c34d099d171e14a85c78672171e82d85c7a0ba171e82a85c78b8e0a4a1c4c2f907130e245f145b79eca16de13b8f668b4f2f842d3c5b70b4f169c2ffc5970bff09b45e64215842a2f621c4c077071100ee08b803b80760472217c42f17dd14d625081c284b3096429ac0350a6917f65e685fd84da00b22fdcbeb0bf717ec2fec98f0bfb0d8c5f045fb97ca17ee1a584ce8bf32f94267c37f099d17de20d85f58602124224ac4950beb316424c454d8a9a12422f9c41b17c117c66d285f18d26368a2f7cbd90bdf0bf4286454d97ca15362a684e68bdb2f942f6c5070bdb327c28244bf856a12fe25f849a825f06940d84127824e04be09782468bd709dc157436388360d8a292cf910a4b3ea4292cfc10a4b12c4292c4b30a4b3fdc292c5250bd715742f5c4b50bd73dbc2f5d05b0bd712242f5c4bd0bd711ec2f5cff50bd7119c2f5c4af0bd73b3c2f5cfbd0bd73adc2f5cfa50bd7108c2f5cf8b0bd7398c2f5cf7f0bd73df42f5c8ab0b35)) (q (ReplayFast.packedGroup 6 0x85a097c12f17b11b661c683b08d5705dc28544b5979a12d613a84b582d200b21fec6b307fb3e441fecf8d07fb3eac1fecfc107fb12c41fec21907fb12d41fec3fd0d573fd4355c6850d5515ae17d856b8ad6198a36bcf870dab3e8431846d38aca1a72318c6b30c6102062a280808da302a4368cde90da30a5c368c26f0da31acc368ce350da33934368ce670da310d4368cebb0da33b4c368c46b0da3118c368c34f0da30a1c368ce310da33924368ce630da3108c368ceb70da33b3c368c4670da309c4368c48b0da33dcc368cbd90da33c1c368c58b0da311ec368c0a50da31224368c1e10da33dbc368c4490da33e34368c4a10da33e94368c1c30da33f0c368c2550da30864368c2570da308ac368cfa10c633efc318460997b2182606c8392853b02a414ec027053b00f414ec297053b09bc14ec6b3053b39ac14ec445053b3afc14eced7053b0d4c14ec483053b11e414ece41053b38dc14ece4d053b399c14ec435053b3aec14eced3053b11c414ec481053b123414ecf75053b133414ec1e7053b392414ece63053b108c14eceb7053b3b3c14ec46d053b11fc14ec48b053b3dcc14ecf91053b3ea414ec42b053b11ec14ec489053b3dbc14ecf8d053b3e9414ecfc3053b086414ec591053b3e1c14ec5db053b3e8414e442b852e10aa2c8c0a90b2300f42c8c0270b231acc2c8c26f0b230a5c2c8c4c50b2339ac2c8c4450b233afc2c8ced70b23120c2c8c4790b2313242c8ce410b2338dc2c8ce4d0b23399c2c8c4350b233aec2c8ced30b2311c42c8c4810b2312342c8cf750b233e3c2c8cfa90b2312cc2c8c1e70b2339242c8ce630b23108c2c8ceb70b233b3c2c8c46d0b2311fc2c8c48b0b233dcc2c8cf8b0b233e942c8cfc30b2312c42c8c4b50b233fd42c8c4af0b233efc2c8cfa10b233e1c2c8cf6f0b2312242c8c47b0857119c215c46908573b7c215c1c3085705fc215c4490941009e01e80279ce6009a01ec0a9007b00f4215ce3508571824215c3ff1c810a5e2c88bd684df10ac137cbe104df09bc14bc29717c51b3e0a186cf97b61b3e3e482a6815302a46f446cb979e1b2e0c786cb87e21b2e4c283ea8b6f26140c74297852e16de2db8bcc8d933e94364cf870d933f0c364cfa10d93086409f46c780022fca362c61f0a4d1b0e5f286c388361b0e16c86c386021b0e26986c38a7a030a099c133031d0076122801d803a0cea360d0410d830c2c82146bf8d322f6235ec0d90d7b0f9c35ec2b10d7712ac26946b99ce610d22f2cf910bcb3ea42f2cfab0bcb3e5c2f2c5e51f1518be25e862f852618be82d862e8d6f038435bc3e90d6f062432ac4ab05590c7e5f2831f931e0c7a2d4c63b07750d462d4835084fb223413e429d9f7a0a767dc829d853e0a7614e86548d6b10dc35ac43d03210c165e88305939a0c12359cfef0d670b247f646b197b61ac642385148d5f14f41f1417782ee2f52356cb6f0d5b32945b8412989da04a609483ac8d573e1c355c4af0d573e9c7de43b397b60ece5d683b28b572ee45b440c9809e03265e780c98b560322354c5cf0d531b0408f45bf97b216fe78285bf8c5a16fa2fecbd10bfb270418245558aaa17f2302c3b909f1004e5e68013806e004e01180128b8f11dc27c43a98b3a1812032c03700cb300c017403b97ca00ee08e803b8076019603283a888430c0421043718b8e0dc2132c5bb04c915865f285618ac21aa61cc83a485570aac5eb468b8b9e1a2e1bf868b87021a2e5f1830c8c031a2c0c2425184a218062dd86018c0208a22cec2510b3b16ec2cec2a50b3b14542cecc9b0b39094e129851c8d4f2ee4353c9bf16d9096e312825a8d4b0fec5f0413181a204c609a81308b5716ac352c5b90d4b2f34352c05517c11a8e2d586a38c420e7a182c5e709d90b2616483048d430d2c350c99317c91a7e1a3869f869a1a7e5f0869f8b6a2f3a34ec55d0d3b0cac34ecc5d09311a6e26f869b990a13c234ac00f0d2700545f84691979e1a461f884e08d1700242e1468997720a92342cf990d0b17947cb468388862db2340c9af0d032c945b6415b97b2056e0ad8681965a17ba06dc3e701b7062406dcbd901b7036c340cb270d032124194467f8812204a14ac42b052916062c08bea864f0c9c5f545938b262f9201ec03d1ca5182601e8e50815302a430441778e6a2f5a0aec07102ed03ee0ae80fa8b3316645ea406780be019a0f7c1ef17a9022e0458bea8ccb19945f746778cee2f42335c7d30cd510863e9842086a30d445e745418a822f422d3c5b50b4d0bc61788be486e70dcc5ea46178e5a185a2e2c5bb0b8917562ea8bd08cfb1f7c10b4679848a19e600b833a8cc33e84330cfa30cc319847cc40ad908e02b2332c2310cc902b63ec80ac8bef15f42fb4387926a0e1e1c38a428c2f2adc30bc8870c2d0c2e4f1830a89ab15f426a442b84de10ae2158be28cef186c27641c78922071e22c81c68b7716ec0e3c1c717b519d65ed8675908e1472339c4090ce7110c339cb89045f2fbc117c22f055919c65ed8671909e1472337c31716d119b62dd866d837a0a9227bcbef09ef0ab427bcc7509ed125e24b849085bf02b416fc2df103119ae2dd866b88b2125e63a84968cd32afc334c9b316d1199e00c855c8ccb12b415a459f8b3e2f42331c44d0cc710e419146619f2e19862f2853a827f) (ReplayFast.packedGroup 6 0xbd4383c3b90e0f2dac383c1b50e0f12ac383cbe10e0f110c383c18f0e0f1954383c4f50e0f054c383c2330e0f13cc383cbf10e0f222c383c23b06c119ce1e1851e8b7b18942dec6150b7b1ab42dec6730b7b2cbc2dec18f0b7b2f6c2decbd50b7b076c2dec7d90b7b211c2dec6610b7919ce5ed86738cda19ce1c78673826619ce5ed867397aa19ce55f86738d1619ce37f8673883a19ce31286738c2a19ce334867397b219ce38386738d5a19ce22186738e0a19ce33c86738c4219ce5e686738c3619ce05086738e1e19ce3888673827619ce09a867387b219ce077867383b619ce4288673836219ce1c986738e1619ce1f88673872e19ce03e867388b619ce22e867386c219ce3848673865619ce17586738aae19ce0c18673804619ce32e867383ae19ce01886738ce61c4e04c8713877e134a388c6210e232f34388c0a10e231854388c6250e23186c388c38f0e2304cc388cbdb0e2319e4388c7050e231ab4388c4430e232f64388c7070e232f54388c68b0e2319a4388cabf0e231bfc388c70f0e23063c388c1b50e230c3c388d0550e2339cc388cdbf0e23162c388c5370e230d3c388c2870e233c1c388c3370e233cf4388d0d50e230474388c5590e2316c4388c0d10e230364388cbe10e233e5c388c33d0e230f7c388c6130e230bd4388c4010e231c4c388c7150e230784261c07709873f24261c2a10987105c261d0c50987149c261c61f0987130c388c31b0e2300a4388c02b0e2309fc388c5570e230574388c6230e211c56052871583c63622261c4a309873b1c261c29d0987396c261ce5909870694261c4c3085d1c4e5ed871390a21472388cec70b211c3e20e870f979a1c3e08c870f822e1c3e06e870f81a21c3e09d870f82821c3e1ec870f90a21c3e1f8870f8e121c3e385870f88b61c3e22e870f86c21c3e5f8870d8aae1c3601180368e17124c385c3c309f11c2602a870980ae1c265f0870987760faa383c6ad0e0f1c14383cb910a3904865ed8121975a19c208cc121023330dc08c470597de1c165ed8705975a19c237fc61b0dff028437fc6df0dff1b3c08b46358b3e18d608e86358b6218d60688635867a18d631a82ea8cf315f45f5413397ca04ce0998679977219e65f586788c0f181c5b5467997b6077a2ccc6f907f90a3e373828f9c9a0a3e37a828f888a0a3e378828f9dae0a3e237828f88c60a3e1a7828f850e0a3e718828f9c920a3e734828f886a0a3e379828f9da60a3e235828f851a0a3e246828f8dda0a3e731828f88460a3e37d828f9d9e0a3e233828f84e20a3e245828f8dde0a3e7c8828f9f520a3e013828f85220a3e23c828f899a0a3e5e6828f814a0a3e0f0828f88920a3e29a828f89120a3e37c828f9f1a0a3e7d2828f9f860a3e10c828f8c620a3e7d0828f9f0e0a3e115828f851e166633c81be8b0f10446d1441b8942070a099cbeb026704cc20dcbdb03bd04ce0ef8133871e04ce5f28133863e04ce5f08133883604ce30a81338c4a04ce3108133979a04ce37f8133937e04ce15281338a3a04ce2dd81338b0e04ce5f781338e0604ce5b6813396d204ce0968133862604ce3f581338fd204ce57f8133859204ce4958133892604ce2488133815e04ce229813397aa04ce3e4813380aa04ce35d81338b1a04ce2ab813383c604ce4268133817e04ce28281338d4204ce32c813389a604ce1578133881204ce13a81338c02204a05fcbd5017f053c05fc133017f1b2c05fc65d017f02fc2ccc74f0b3316641b3406580ca2f32381cabf17a9161e5f28587937e161e16d85878b0e1c0e283870396da1c0e164855a8dff2f9437fc6ff0e072ee4380cbeb0e0315fc5ed46ff97d61bfe5f286ff937e1bfe2b286ff97de1bfe2c386ff96da1bfe55f8bd48b0f2f942c3cb250b0f16dc2c346fd964a14ea36ec51b0dbb207428546b3965e1ace4d98b6a8cc30fc4330cb1b102916f62de86dc85ab0b543b9453b831e14ee1f8853a8b7f04742dfc3750b7f03642a8453b962e205214bc2970b7d09be1378660850f37a41434535852e14d2292c26f0a4b1acc2924295852e0a56359829481ef0a5c07bcde901ef09bc07b41c5852e07166f481c487ef0a5c1fbcde907ed0e166f4838484cf37a4133428b9bd20a2a142cde9050907566f481d483c337a40f0400b84de002a262c26f0a75072614b81c99bd20722115c26f04550e466f48390837f0a5c0dfcde9037d11e61378478849337a4124c2970491070e14b81c2804f009c262c29709890d4e14b8353804e0d4a37dc2971d6d1be61378f6e8def1acc7f9403d807a39aa054c0a91c6d1bd601e8e6c8de70a5c75d46f1852e3afa377c26f1ee51bb61378f748dd71acc7fa46e98d663fda373c0a91c691b96189850a8dc7050c371cbdb0dc71f4c15346d59efe1b564578f7c8d7f3f0c36a46bb82ce1aee0b48190866b0cd435d438f97d60e3e1c786bf97b6077a32acbef0cab0dec32ac65507f110466d284118b161afa1e3c4a9078f10442694133829e04ca15ecbe5057b0f1c15ec30b057b063c15ec985057901265e6804980a601221c7cbeb071f2edc1c746e1808e155a1c7c38f03bd1b7e03c839a871f0e3c15246b797de1ade06c86b68cab0fa432a45d98bb2045a096c507025b04b436fc14f031d1b7616282ec8db73e4436dc48f07f901ae034806b80d6)))) (q (q (ReplayFast.packedGroup 6 0x8e5dc8023a0aa008e19b80239e7a008e3108023979a008e050802397aa008e55f8023883a008e04f802380ea008e038802380ee008e36f80239ce6008e7e480238076008e09d8023826a008e01c802383ae008e1d3802389c6008e5b580239366008e0c780238e36008e118802385b2008e24980238932008e5f080239f2e008e17a80238c26008e200802387e2008e38a80238e12008e0f080238aae008e0ae80239d8e008e04980238b22008e01880239cb6008e72c802380460b7e0d08bf0846304d4118cbcd0463116c118c45d046314b41a941d781de075e09981d7826a075e5ed81d78dbe075e31081d7979a075e38281d78c4a075e1c781d78cf2075e05081d78e16075e0d881d78726075e0ed81d788b6075e22e81d786c2075e3ef81d780fa075e17581d78656075e02381d78aae075e0c181d78046075e11a81d786b2075e4d981d78126075e1f881d785be075e24b81d783ae08c61e1822e807304d401ccbcd007301dc01cc071007301d401cc07900732afc01ccbd90073435401cc2a10073105c01cd0c50073149c01cc61f0073214401cc231007308cc01ccc5100733b7c01cc401007300e429fc4c30a7f0b6429fc4930a7f2f8429fc2f50a7f0f0c29fc5430a7f0bac29fc4f50a7f0fc429fc0470a7f102429fc5570a7f060c40844c3826a130e5e684c3889a130e22d84c38a7e0d4e1758353808e0d4e2ab835382ba0d4e011835386b20d4e04c835381260d4e2698353879e125a01cc13b0073362401cc13500730d8401cc03906a7124c1a9c62306a70f0c1a9c6bb06a712a427a403b979a00ee03b803b80f200ee55f803b9b7e00ee5ec803b8b1600ee29b803b869e00ee143803b9e0e00ee86a803b854200ee20b803ba18a00ee293803b8c3e00ee82a803b866e00ee01d835386a6130e07e84c381c2130e06884c381b2130e2ac84c38aa2130e15884c387be130e5f084c39f2e130e17a84c38802130e38a84c383c2130e2a184c3831e130e30984c38986181610486059cb21816763829c8a8726cc2a1cb6b0a87054c1fd435397b20d4e5e68353823a0d4e2e7835396d60d4e22183538caa0d4e0d8835387260d4e1a9854380fa150e02d854380a2150e0988543846a150e3028492846b2f3411ac077046b01e411ac45b046b117411ac32b046b0bac11ac047046b00c411ac093046b0a0c11ac49703f30b24268403b979a00ee038803b80ea00ee5ec803ba0aa00ee6df803b846200ee11a803b846600ee76f803b880200ee388803b81fa00ee070803b81b200ee0fc803b8aa200ee01d85438562150e72c8543808e150e1d285438a861c7e201871f89a61c7e6c4871f810e1c7e01c871f86b21c7e01185568e232f64388cc510e2308cc388c2350e232f34388c0770e2301e4388c11d0e23173c388c36f0e230dec388c3530e231c4438fc2d90e3f124c38fcbe10e3f0b2438fc2f50e3f0ee438fc4d10e3f0bac38fc4f50e3f222c38fc0470e3f12ac38bc3590e2f00340c44711979a1c46226871188b61c4629f871185d61c4602387118aae1c460ae871180461c46018871181321c46049871189a61c461e4849686a70d841a9c6ab06a7124c1a9c7df06a70ee41a9c21106a713d41a9c2e306a712a435d409f883a027e55f809f97b2027e86a809f8cf2027e150809f882e027e862809f8a4e027e30f809fa0aa027e6df809f979a027e08c809f81ba027e070809f81a2027e06c809f8562027e383809f8276027e0a0809f9b12027e739809f86a6027e04f8711874e1c46271871196d61c464d98711831e1c460da871187ce1c4638d87118e3e1c4616c871197c21c461dd87118e2e1c461f887118e121c46016871184fe1c4238fc45b0e3f117438fc52d0e3f2fc438ec4d30e3b021c11d471b883a1c6e1b0871b89261c6e1e1871b8a3e1c6e25486ba8e3304f41f5409f8282027e61b809f97b2027e070809f81b2027e158809f81a2027e06e809f979a027e35b809f8e16027e22d809f88ba027e5f8809f813a027e11d809f84fe027e195809f801e027e01b8046813b01ac04ec32b013b027404fc09f06350d4e5ec835381c20d4e06c835385620d4e068835381ba0d4e79e835397b60d4e5e6835390a20d4e118835384660d4e0fc83538a2a0d4e76f83539cb20d4e3e4835388020d4e01c835386a61c66249871985ea1c665f8870d808e1c321a9cbcd06a711341a9c45b06a714fc1a9cbf106a7196c1a9c4d306a7011c1a9c0990e2100e67838039807a00e622280398de200e61a9803988e600e623c803997b200e62c580398a6e00e61a78039850e00e605480399c8200e672680399cce00e621a80398de600e676c803988de00e62408039891a00e63768039814a00e60f0803983ce00e672480399cc600e621180398df600e676a803988d600e623f8039891600e637780399f2200e62478039866e00e61b080399d8e00e616c8039892600e65f080399f2e00e617a80398bca00e614e803997e200e636880399efa00e601c8e268e2f16d438bc64707d511d6299847588ea0f82389c45b0e270bd424947118aae1c4601b871183021c4603d871185ea10c2383c1190e0f0384383c0d90e0f0ac4383c0d10e0f0374383cabf0e0f19e4383cbcd0e0f045c383c3df0e0f17e4383c5cf0e0f0fe4383c2c90e0f0c04383c3070e0f) (q (ReplayFast.packedGroup 6 0x120403fc5b300ff38c403fc48d00ff162403fce4900ff1bb403fc29500ff39a403fc6b900ff1bbc03fc6f30c4d00960dc8025979a009603b8025893600961f08025873a0096297802585d600962698025808e0096048802583160096223802588960096144802584820096043802586b200960078025804a06da006c4e5001b009c006c58b001b14dc006c34f001b0a1c006c0a9001b3904006ce4d001b1bd4006c445001b1bc4006ced7001b120c006c479001b06e4006cbcd001b01dc006cfc9001b3624006d055001b0cdc006c45b001b01fc006c2eb001b0d2c006c347001b0ac4006c199001b1004006cbe1001b3e5c006c01b001b003405bc613016f0a1405bc1d5016f099c05bc4c9016f392405bc591016f118405bce69016f1ae405bce59016f108c05bc6f3016f080c05bc6fb016f3b4c05bc095016f3b3c05bc471016f02e405bc0b7035711b40d5c48103570fac0d5cedf035711fc0d5c48d035716cc0d5c84d0357122c0d5c6ed035716240d5c6ef052902660dc8099957e02662e280998e6602660bb809981de026609a8099986e02665e68099825e02660d880998352026622b8099837602660c88099813206ae27c81ab877e06ae1ce81ab878606ae17581ab893606ae02381ab812606ae04881ab86b206ae18d81ab801a0fa204cc1b901332afc04cc5c5013305dc04ccbcd013304d404ccc37013311f404cc45b01330bac04cc047013302640d5c3bf0357131c1174099979a02661f08099873202661ca80998a7a026626980998946026604c87168213008c084cbdb021300ec084c59d021304cc084c13502130504084cc3702130e3c084c5bd02132f54084c41d02132afc084cbd902131c14084d0d502131854084c625021319e4084c2a102132eb4084c41702134314084c5270213187c084cbb902133cf4084c62102132f34084c61b02130284084c11902130374084c0e102130364084c2b102130654084c1b90213027c084c3a70213138c084c07f02132dac084c9b30213063c084c1b502130f9c084c18d0213020c084c51f02130f84084c4a902130bd4084cbf10213196c084c047021309fc084c037021315cc0c84083873a020e29780838106196a04fc1b9013f39cc04fcbd9013f028404fc61b013f046404fc0e1013f036404fc2b1013f037404fc13b013f362404fc135013f050404fcc37013f36fc04fc58b013f14dc04fc34f013f0a1c04fcf07013f415404fc337013f188404fcbcd013f1adc04fc09f021313e4084c39d02132fc4084c4010213011c084c0a502130784084c0b3021305dc084c733021308e4084c03702133b1c084c27f021309e4084c273021315cc084c02502130acc084cfc902133e5c084cf7d0b2102ce2dd80b380b2146a04fc1b9013f2f3404fc47d013f116c04fc361013f0f8404fc65b013f14f4041c08709a501fe23e807f8a660f8202ccbd900b3038402cc0d900b30ac402cc13500b3050402ccc3700b32f3402cc6b700b3016403fc07f010706a4041c1a50107020c04fc09f016713e4059c2b501670e74059c4a901670104059c27f0321027e5e6809f88b6027e195809f84fe0102041c09d010713e4041c2b501070f0c041c4a90107126c041c0970321016610b80598fbe142a01dc38f00772f6c01dc5bd0077008c01dcbd50077107401dcabf007716ec01dc61b007736fc01dcbd90077162c01dc53700770d3c01dc28700773c1c01dc7050077435401dc6150077189401dc133007719e401dc2a100772eb401dc4170077431401dc5270077187c01dcbb90077415401dc33700773cf401dc62100772f3401dc0a100771c1c01dc07900771b7c01dc5c5007739cc01dc517007705dc01dc7e500771ccc01dc1b900773b1c01dc59d007700ec02cc3a700b3139402ccb6b00b3173c02cc9b300b3047402cc55900b3063c02cc0d900b3082402ccbe100b33e5c02cc1b500b3184c02cc2b100b3062402cce5900b318d402cc58300b30a7402cc04700b3021c02cc1e100b3100c02cc03100b3362402cc01100b30cec1a2403b837200ee55f803b8b8a00ee0bb803b979a00ee03b803b80f200ee2dd803b97b200ee5d6803b977200ee01d805989f2016615a80598cca01661d18059873a01661d0805988120166254805985d601660cc8059808e016602c80838592020e180808397c2020e2a180838776020e0c7808387e2020e32e808389f6020e40a80838212020e4528083913e020e42680838596020e5f980838b6606aa02ccbd900b32f3402cc3df00b3126c02cc0d900b30164041c00d010704bc041c0b301070d64041c093032100ee0dc803b957e00ee2e2803b82ee00ee5e6803b80ee00ee03c803b97b200ee23e803b88b600ee1ef803b8c1e00ee041803b81b200ee02c803b8c1200ee028803b8b6200ee097803b8ef200ee22b803b8f1200ee0e7803b80b600ee098803b8b9e00ee195803b85d600ee5b5803b833200ee023803b86b200ee141803b84ea00ee280803b89a200ee5f0803b82a600ee494803b927200ee0c7803b8cc200ee4268bf28073314427a40238c36008e6df802397b2008e2c580238a6e008e1a78023850e008e7838023871e008e3828023a1aa008e30a80238c4a008e099802397b6008e33c80238542008e2de8023975a008e20b8023a18a008e29380238c3e) (ReplayFast.packedGroup 6 0x162202dce6300b7118402dce5900b7112402dc78b0c5101461fc805186f601462e7805197b201465ed8051979a01465dc80518d4e01461e680518a3a01462218051892601464288051842a01461b08051825e0146028805b80b60616098823483073c1c0c1cbd90307162c0c1c53703070d3c0c1c287030702a40c1ce4d03071bd40c1c44503071bc40c1ced7030739a40c1c6b903071bcc0c1ced3030711c40c1c481030712340c1c6ed03070dbc0c1c5cf0307009c0c1c483030711e40c1cfc903072afc0c1caff03070c4c0c1c4d30307100c0c1c1db03070d1c0c1c3cb03070ac40c1cd8903073b7c0c1cbe103073e5c0c1d0550307006c0c1c46b03070fec0c1c4cd0307099c0c1c47f030705f40c1c4610307122c0c1c6290307108c0c1c6ef03070e140c1c6fb030717940c1c2950307070c0c1cecf030712cc0c1c6d10307158c0c1c255030711a40c1c59b0307063c0c1c2630307095c0c1c6d5030712240c1cf8b03071be429240238232008e08b802381c2008e1bd86bc801b2f6c006c00d0047008c0c1c5bb0307211c28a4179908e1982084c0a50213078414e40499ade01263258d7080470034011cbdb004716f4011cbad00471c14011c61500471894011c38f004704cc011c67900471884011cbcd0047186c011c0a100472f54011cabf00471074011c6b30047063c011c049004704ec011c141004704d4011c71300470424011c11900470614011c1990047060c011c07f00472fc4011c03f0047008c01b407f831e01fe03f8179815a05e61f8817982f206ae384855680ff117403fc4ad00ff08dc03f419982ee0bb20c1c047030716340c1c5570307060c056418597b606163e48185908e1452084c62102132f34084c62502131854084c6df0213076c069c18f01a702b4069c7d901a70fc4069c6ab01a71c24069c55701a7060c069c17905d502e616c80b9868e02e62fb80b985e202e602a80b9889a02e61b080b9845a02e626980b9812202660ae855680931894024c61500930034024cbd500932afc024c6b30093063c024c38f00932f6c024c41d009316f4024cbad00932ee4024c705009304cc024c67900933cf4024c62100932f34024c61b00930284024c0990093012405cc075017303f405cc0b901a7076c084406781a6019a084c18f02131f64084c84702131984084c109030b2cb40c2c2c505ed042642381098fb204262f781098e660bda05cc1b50173083405cc5b10173034405cc0d9017307f405cc2070173082c05cc1db01730cf405cc3df017302b405cc2f501731f6405cc84701730fc405cc6ab0173205405cc40901730ad405cc4d30173113405cc45d0173128c05cc0870173061405cc57302c901261c78049826601265ed80499e7a012630a80498c4a012633c80498e0a01262de8049801a01265ea8049957e012635980498132012631680499ce601260c78049836a012686a8049854201265d68049882e012686280498a4e012630f80499772012682a8049866e012630d80499b7e01263108049814201263838049822e012678280498b9e01261bf804986f601261fc80499f92012607280498802012600d80499b4a012612c8049869201261a7804983c20126143804981720126024810997c204267cb81098c260426763859080932f34024c2d900930d8402440b9957e02e65ed80b98e4602e63e486068133189404cc6150133063c04cc62d0133435404cc2a101332eb404cc4170133431404cc5270133187c04ccbb90133415404cc3370133186c04ccdbf0133188404ccbcd0133028404ccda30133046404cc5d50133047404cc07901331b7c04ccfc90133173c04ccb6b0133100404ccb2d01331c5404cc1e10133026405ccf05017302e4084c2d902130d1c084c301021317dc084c6c302130154084c44d0213116c084c3610213030c084c0910213155c084c3a102b902e67cb80b997c202e630d80b99b7e02e66d180b98a6e02e61a780b9850e02e636f80b99ce602e631280b98c2a02e60c780b98c2602e67638590816f0b6405bc347016f0c043154099906a026641680999072026628c8099858a02660ed8660810f10bc043c4a9032101fe339849280770b6401dc347007711d42fb402589121be2011c6470e1100361c7800d8e0a003686a800d8c2a0036312800d826600365ed800d8cf20036150800d8b7a00365d6800d882e0036862800d8a4e003630f800d9772003682a800d9e7a003630d800d9b7e0036310800d979a0036050800d97b20036783800d8b16003629b800d869e0036143800d804600362dd800d97aa003655f800d883a003601d800d986e003609d800d826a00362ce800d8a2a0036084800d80f2003636f800d8b8a0036077800d8a2e0036739800d9c8200360bb800d8fca0036399800d821e00360dc800d9d8e003604c800d874e0036271800d96d600364d9800d831e0036006802580fe00960128087877e021e263851e80ff063c03fc02700ff02a403fce4d00ff1bd403fc44500ff1bc403fced700ff120c03fc47900ff01dc03fcfc900ff04d403fc13b00ff0cdc03fc30100ff0bd403fc3c300ff2f8403fcf9700ff0bac03fc51f00ff0eec03fc61300ff132403fc19900ff102403fc4ad00ff197403fcedf00ff202403fc18300ff213403fc46f00ff0fac03fce2700ff))) (q (q (ReplayFast.packedGroup 6 0x7e231801f88ba007e0f2801f8a4e007e1a7801f8c3e007e143801f8162007e14e801f86c2007e7be801f806e007e025801e81630d1c058cbe101630d2c058c7c901631a7c058c1ef016329dc058c773016305bc26e4075908e01d615c860280a30034028d0c500a33b1c028caff00a31fac028c31300a304cc028c70500a30cdc028c38f00a32f6c028c67900a30a84028cf3d00a34354028c61b00a336fc028c62100a32f34028c0a100a32f64028cf0700a3162c028c53700a30d3c028c28700a32f54028cabf00a31074028c05100eb16ec03ac5c500eb046403ac02300eb038403ac0d900eb30dc03ac13b00eb165403ac6bd00eb0ac403ac51500eb362403acbb900eb2eb403acb5b00eb0c6c03ac4d300eb0da403ad05500eb105c03ac27300eb09fc03ac27900eb102403ac52700eb2f8403acf9700eb3f2403ac40100eb213403ac84b00eb187c03ac0c500eb029403ac1e100eb39cc03ac075016307c4058c51b01631774058c4290163040c14e4051871e01465ed805197aa014620e8051957e014630d80519b7e01465ec80518b16014629b8051869e01461438051815201467838051801a01467638051804e0146862805195fe01463f480518626014609980518e0a014619b80518c2a014631280518cf2014615080519e7a014686a80518c4201465e680518242014620b80518a4e014630f805180a202c609d80b19b1202c607f80b180ee02c636f80b19ce602c67e480b19c8202c672680b18dea02c622280b18de202c676b80b1890602c623c80b1830602c616c80b1893202c624980b197c202c67cb80b187aa02c61e780b1a0aa02c626980b186d202c620480b1895202c676f80b1880202c623780b1814a02c624080b183c202c624680b183ce02c637680b19c9202c626680b19cd202c635c80b18de602c676980b188d602c623f80b1891602c637780b1852a02c67d880b1853602c62b180b1816206ae1f881ab8cba06ae35d81ab8e1206ae2e1833e83072f540c1cabf03072f6c0c1c0ff03071b7c0c1c051030704840c1c38f030710740c1c705030704cc0c1c679030718840c1cbcd030702840c1c44d030711740c1c361030708c40c1c4c303ad03fe09980ff80a203fe09d80ff9b1203fe61b80ff871e03fe38280ffa1aa03fe00680ffa18a03fe30a80ff8c4a03fe5ed80ff8cf203fe15080ff824203fe20b80ff8a4e03fe30f80ff97aa03fe20e80ff957e03fe30d80ff9b7e03fe5ec80ff8b1603fe29b80ff869e03fe14380ff815203fe78380ff9d8e03fe01380ff95fe03fe18980ff866e03fe79e80ff8c4203fe5e680ff814203fe08c80ff81c203fe06c80ff8d7a03fe15880ff863603fe26980ff86d203fe13980ff84fe03fe14080ff84f203fe20480ff9dbe03fe5f080ff9f2e03fe7e480ff880203fe23980ff814a03fe23c80ff83c203fe0f380ff9c9e03fe37a80ff9ce603fe22280ff8de203fe76b80ff88de03fe24080ff891a03fe37680ff899a03fe03a80ff9c8203fe72480ff9cd203fe35c80ff8de603fe76980ff88d603fe23f80ff891603fe37780ff8bca03fe07f8183a0aa060e14a81838536060e314816d8da2051672d81038976396207fc67901ff26fc07fcbb901ff1a9c07fc98f01ff24d407fc44301ff290c07fc1450e1d01d679e80759d8e01d601380759dbe01d6239807588f201d630d80759b7e01d62c580758a6e01d61a78075850e01d6054807583ce01d672780758dea01d67398075888a01d637880759dae01d62378075890201d624680758dda01d62668075957e01d657f80758fd201d609980758e0a01d619b807597b601d631280758dfe01d63e48075873601d61ff8075977201d628a80758bba01d62248075a0aa01d642680759c9601d673480758d7201d637980759da601d6235807588fe01d624580758dde01d614a80759f6601d62b1807587a21972028c38f00a31c14028d0d500a30034028d0c500a31854028c62500a304cc028cbdb00a319e4028c2a100a30484028c41700a3149c028c61f00a32f54028c41d00a31c4c028cabf00a32f64028cec700a32bfc028c7e900a31fac028c31300a31884028cbcd00a3186c028c0a100a339cc028c02300a301e4028c07500a301c4028c07700a31b7c028c63700a307c4028c10300a31f44028c05101ff038407fc0d101ff036407fc0fd01ff1af407fc2b101ff0c6c07fc4d301ff0da407fc02901ff00ac07fc27f01ff0a0407fc40901ff155c07fc16d01ff180407fc32b01ff197407fc49301ff26cc0fc40519e7a01467838051804e01466df805197b201462c580518a6e01461a78051850e014605480519c82014672680518dea014622280518de2014676b80518906014623c8051979a01465ed80518cf201461898051883a0146011805180ee01467e4805180f2014655f805195fe014619b8051823a014620080518e2a01460f0805183ce014672480519cd2014635c80518de60146769805188e201462408051891a01463768051830601462048051895a014625580519dbe0146235805188fe014624580518dde01467c88051891e014602880ffa0aa03fe02d80ff884603fe37d80ff9d9e03fe23380ff88f603fe24480ff8df203fe1fe80ff853603fe2b180ff87e203fe32e80ff902a03fe07f81ab909a06160cb81858e96) (ReplayFast.packedGroup 6 0x3cf407cd0d501f3396c07cc59101f3187c07cd0c50a4d036e15080db882e036e73980db9d8e036e00380db8e66036e31b80dba18a036e29380db8c3e036e14e80d79cb2033e0d280b8818b1ab4062cb910a3902e60f580b985c6021a058cbef0ce1000631280018c2a00065ea80018cd200060c78001814200063108001871e00060998001801a00065ed8001883a000618780018d160006356800188860006032800197c2000630980019f2e000679e80019e0e00065ec80019d8e000601380019ce6000630d80019b7e00062c580018a6e00061a78001850e00060548001957e000605680019c82000672680018dea000622280018de2000676b80018906000623c8001899200061dd80018092000682a8001861a00062be8001a1aa00065e680018b3e000609d80018282000609a8001855200061ec80019b1200063e880018f8a00064288001814a00060f0800183ce000672480019cd2000635c80018de60006769800188e200062408001891a00063768001816200065c880018e2600063858001889a0006229800188be000622e800186c2000605c800181020006049800184760006016800197e200062dc80018e1200060cf80018c82000609b8001827a0006322800197e6000649480018002031647e84de81032f34040c19101030fc4040c7090103020401b40b9979a02e62be80b997b602e642880b98e1602e61b080b9854202e620b80b9866e02e63e280b98fa202e61dd80b99e7a02e626a80b988b202e67e480b9878602e611780b9895a02e676f80b987e202e642680b988d602e638480b987d602e623f80b9806e02e62ab80b98b4a02e624580b980f602e62c480b98dde02e686280b9865602e629380b9800e02e614a861e816319c45f740ad8c3602b605080ad8d9e02b636f859e80cb15f4032cbcd00cb0b64032c5f700cb0fd4032c0af00cb0414032c3d900cb1b3c032c85100cb0154032c4b500cb213c032cbef00cb021c032c36100cb0194040c07b0aad01d65f080758b6a01d638c869a80a302940f04023815a008e17b80238fb2008e07c802382f2065a006cbeb001b00340ef401f975a007e427801f8dfa007e326853a801b2fac006c41d001b0144006cbdb001b003400fc5bb003f211c28a400d80a20036006801f95fe007e3f4801f8fd6007e189801f8e0a007e312801f871e007e099801f97b6007e33c801f8c42007e5e6801f8142007e381801f97aa007e00f802380f2008e03b80238dbe008e31b802383e2008e3ba802385fa008e3e88023804601d661b8075826a01d61d9807580ea02062048081895a0206423808187ca020640a808187b202063a580818c7e02061f88081977202065ad808185d2020605c86a480eb2f3403ac4d300eb0f3c03ac3bf00eb124c03ac44d00eb117403ac36100eb130c03ac23109ed008e5ed8023871e008e09980238c2a008e31280238cf2008e3828023801a008e18980238fd2008e57f802380a2008e5ea8023803e008e3f580238c42008e5e680238e06008e03c802383e2008e3e880238c6e008e17e80238eea008e36f80239c82008e03b80239f92008e739802386be008e76380239e7a008e30d80238142008e0118075881201d62568075908e01d61f28075902a01d63a580758c7e01d61f880758cea01d64d9807585d201d62638075977201d61fd80758d862f82011d0c500472bfc011c31300470a84011c4d30047100c011c1db00470cc4011c33d00470d1c011cd8900473b7c011cbe100473e5c011c4010047211c011c62900471784011c02300eb0f9c03ac2b900eb05e40c740238c5a008e01e8023888a008e37880239dae008e23780238dce008e72680239cce008e21a80238de6008e769802388d6008e1468023891a008e37680239f1e008e7d480239b7e008e2318023869e008e14380239c62008e72480239cc6008e21180238df6008e767802388ce008e13880238916008e37780239f16008e7d280239f86008e25880238dd2008e01380238522008e23c80238992008e2598023866e008e86a80239b46008e08e8023814a008e2e780238796008e1fc802383c2008e82a80238036008e2248023837e008e29a8023898a008e24480238df2008e7c380238a4a008e13780238c3e008e7df80238c32008e04080238a4e008e37580238dee008e20b802382d6087200fc38f003f04cc00fc625003f2f6c00fc679003f1c1400fc00d003f0c4c00fc7e9003f2bfc00fc051003f2f5400fc621003f2f3400fcec7003f1fac00fcf3d003f435400fc61b003f028400fc119003f007c011cc370047008c03ac40900eb12b403ac84700eb0f9403ac81500eb0f6403ac65900eb195c03ac3f100eb2d2403ac00500eb1a6403ac2b900eb211403ac6bd00eb0bf403ac33d00eb0c6c03ac16100eb05bc03ac27300eb0a040d640238626008e5ed802389a6008e1988023867a008e205802387ce008e2038023969219d200fc119003f1c0c00fd0c5003f36fc00fc023003f045c00fcf05003f100400fc01f00eb134c03ac36900eb102403a401f86f6007e1b7801f9ce6007e316801f866e007e150801f979a007e198801f868e007e1a6801f8796007e205801f8792007e158801f81b6007e7cb801f9b12007e82a801f9b4a007e249801f8036007e067801f80a6007e06b801f882e)) (q (ReplayFast.packedGroup 6 0x31655f80c5853a031606281019efe04063998101910e04062778101917213ca07fc57d01ff1c4c07fcbcd01ff07ec07fc2fb01ff0b3c07fc6d301ff124c07fc16701ff117407fc04101ff1a4c01740ad9cb202b60f980ac81f3019407ccf9701f314dc07cc34f01f30a1c07cc0a901f3390407cce4d01f3187c07cc33701f33b1c07ccabf01f32f3407cc00701f305a407cc04101f3013407cce6701f310d407cc6f301f33b4c07cc0cf01f3063c07cc9b301f32dac07cc0d701f33f2407cc0c501f3078407cc4010149036e13f831a81af15f406bc2fb0825033e29b80cf869e033e14380cf8092033e3098108809b396c026ce59009b069c16f40418e1a2f32004c0a100131884004c38f001304cc004cbdb00130004004cbad00132fbc004c61500131894004c00d00132f54004cbb9001300ec004c06500133e5c004c61b001336fc004cbd90013162c004c53700130d3c004c287001302a4004ce4100133934004d0d5001315f4004c2a10013105c004d0c50013149c004c61f00131074004c71300130cdc004d055001339cc004cec700133c1c004cabf00133cf4004cbcd0013173c004c37f00132dac004cfc900131004004c0090083001c020c16900830244020c1e10083079c020ce49008339a4020c6b900831bcc020ced300830314020c18f00830eec020c1b50083184c020c0b100830fe4020c0b90083396c020ce590083166c020c1eb00830684020c77900832294020c041009b222c026c093009b17fc026c4f1009b1344026c4df009b076c026c15f009b0584026c5dd009b195c026c5a5009b2044026c84d0b1101065e68041805a0106017804180960106026804182620102062cec7018b158c062cb2b018b02e4062c5e1018b0b14062c197018b1f6c28540b9804e02e605480b99c8202e672680b98dea02e622280b98de202e676b80b9890602e623c80b988e202e624080b9891a02e637680b9899a02e629180b983ce02e672480b98c3e02e62c880b99f1e02e672d80b99f5202e67e080b9896202e62f480b9895e02e67de80b99f4a02e67c580b98dde02e624580b988fe02e623680b99d9e02e602d80b788461bea048c0a50123078c6c44009957e00262e7800996d60026221800986f60026200800986fe00267e48009821600265f7800980ca00267cb8009866e002682a80098b16002629b8009869e002614380099ce6002676380098afa00265e680098012024604880b7815a02de05880b7831e02de0a980b7965602de27980b7910e02de44580b7805a02de02780b79b1202de05280b783c202de2c880b78bc202de16280b7832e02de3ed850a816314dc058c34f01630a1c058c1b50163184c058c3f901630a74058c01b01630d240f040ad97de02b606b8e5a81232f34048c2c9012317fc048c49301230f7c048c0af01230cac048c44701230064048c44b012300bc048c1d9047d0026200800986fe00267e480098b9e00265f78009866e00262c580098a6e00261a78009850e002673980099d8e00262be8009979a0026355800986c200260b380098926002605c8009859200261dc80099cb2002627a80098fb6002625480098956002635d800987f200260048091803602461a4809183c202462c880918bc202463098091832e02460c78091910e02460a984f280cb15f4032cbcd00cb0b64032c05500cb1134032c45300cb0d84032c4b500cb00dc032c3ab0aad00ee5f7803b97b200ee618803b97b600ee20e803b957e00ee2be803b8e4600ee3e4803b873600ee285803b8a3600ee2eb803b8bba00ee3ef803b80ca00ee5f0803b85b200ee1a3803b860200ee2fb803b815a00ee01d8091845a02461f0809189a602462a38091812202c610780b1834a10ba056c5f7015b0d1c056cbef015b2f64056cc31015b15f4056c5cf015b042c056cb6b015b02dc056c6c3015b110c056c20f015b024406740658a3601965ed8065873601962be80658c2e01962da806580ca02b65b580ad936602b635480ad920202b648580ad920a02b60c780ad877602b609d80ad8a2a02b603a80ad87d602b608780ad85b202b632080ad826e02b609e80ad8c8a02b622f86c680cb16d4032c51b00cb0404032c17b00cb115416a40018c3600066df800197b200062c580018a6e00061a78001850e00060548001801a00067638001804e000673980019e0e00061c7800197b600065ea8001883a000655f80019e7a000609980018afa00061508001a1aa00063108001979a000631280018c2a000605080018d5a000618780018d16000633480018886000682a8001831e0006024800180ca00065f080019f2e00063098001815a000672080019c9a000637a8001888a000637880019dae0006241800188f200062648001800202c603b80b18e2a02c67e480b183c202c60f380b19c9202c673480b18d7202c637980b19da602c623880b1890202c624680b18dda02c67c780b19f5202c625980b18162031619b80c5818a036e20b80db83b6036e76f80db88d6036e23f80db8916036e37780db9f16036e7d280db9f86036e06d80f981f203fe02d80ff884603fe37d80ff9d9e03fe86280ff88ce03fe29380ff88f603fe09f80ff891203fe7d080ff8df23e1a07cc62501f30cdc07ccfc901f3185407cc18f01f3184c07cd05501f339cc07ccec701f3) (ReplayFast.packedGroup 6 0x2b603f80ad9c4e02b622480ad894202b60e180ad84aa02b612b80ad8a4a02b611580ad8d0a02b67d386be80ff061c009403b9cb600ee72c803b8c4601fa004d0d500134314004c57d00130a84004c4170013149c004c61f0013063c004c04900130cdc004cbd900133b1c004c58b00133c1c004cbdb00132afc004c04300134154004ce7300133cf4004cdbf00132f84004cf970013002401dc0ad0077167c01dc13b0077167401dcd890077033c01dce5b0077396401dc623007707cc01d40ad866e02b65ec80ad9d8e02b62c580ad9e0e02b62be80ad8b9e02b605880ad96d602b672d80ad9cb202b631180ad888601fe0f5803b834a021a004c18f00132f84004c61300130eec004cf9700134354004d0c5001315f4004c2a10013105c004c5270013187c004c04900130cdc004ce41001336fc004cbd90013162c004c53700130d3c004c287001302a4004ce4d00133b1c004cf0700132f6c004cabf0013010c004d055001339cc004c5bb00133cf4004cbcd0013001c004c1690013002401dc59f007704ec01dc5150077362401dc0cf0077029401dce5b0077078401dc10f0077079c01dce49007739a401dc6b900771bcc01dced300770fc401dc84d00771c2401dc3eb007700b401dc5a5007716cc01dc27b0077162401dcfc9017100263098009a1aa002686280098afa00261508009882e002629380098c3e00260248009866e0026720800997b200262c580098a6e00261a78009850e002605480099c9a002676380099e0e00265ed8009957e00260218009a0aa002679e80098b9e00261bf800981220026058800996d600267e4800983c2002672d80098b360026221800982f60026121800983ce00264528009968e002672480098a72002673480098d72002637980099da6002605c80099f6600267d8800991ca00261f880099636002627d800987460026502800981d61452000cbd500030004004c00900772f6c01dc7c900771c8c01dcabf00771b7428a400997aa002655f80098c4a002630a8009800200263598009826600261c78009801a002630d80098c4200260508009801200ee312803b8c2a00ee0c7803b97b600ee0ed803b807601fe39982f68077008c01dc84700771f640ad400997b6002655f80098afa002620e8009854600265f780098e2600263598009979a00260f6800983ea00267398009801200ee0ed803b908e00ee3ec803b87e200ee40a803b881200ee201803b855a00ee1d080d2801315f4004cbdb00132afc004c41d00131acc004c18f0013002401dc0430077415401dc2a300772fbc01dc62d007700ec03fc59f00ff04ec03fc70b00ff066403fc44d00ff114c0404043937e16aa004c5cf00130024021cb6b00871ccc021c8350a1500ee06b803b9f9200ee5e6803b82d200ee020803b800e00ee359803b831e00ee5f7803b80ca00ee5f0803b8c2600ee7cb803b9e7a00ee763803b807a00ee222803b8de200ee76b803b804e00ee720803b9b7e00ee2c5803b8a6e00ee1a7803b850e00ee054803b9c9a00ee733803b886a00ee379803b9da600ee238803b852200ee23c803b899200ee024803b8afa00ee389803b866e00ee150803b882e00ee5ed803ba1aa00ee862803b8a4e00ee30f803b801200ee2cf803b827600ee0a0803b826a00ee6c4803b80fe00ee052803b97e200ee0f0803b83ce00ee724803b9cc600ee211803b8df600ee767803b88da00ee215803b851a00ee138803b891a00ee245803b8dda00ee377803b8bca00ee7c5803b896600ee7d2803b9f8600ee318803b896200ee7d0803b8bd200ee7c3803b895e00ee37c803b9f7a00ee244803b9f6200ee14d803b84c600ee021803b804600ee122803b82fe0fda004c5cf00132dac004cb2d0013076c0114001871e00065ed800197aa000620e8001957e000679e8001826600062be8001854200060068001a1aa000630d80019b7e00063108001979a000631280018c2a00065ec80019e0e00062c580018a6e000676380019ce600061a78001850e00060008009975a00265dc800997de002620b8009a0aa00268628009866e002629380098c3e0026004803b80f200ee03b803b822600ee082803b8dbe00ee1fa803b97c200ee7cb803b8a8600ee0c7803b877600ee024803b8c2600ee38a803b83c200ee14e803b9cb200ee056803b83d600ee0f9803b800e00ee2cd803b914a00ee1f8803b963600ee27d803b874600ee0f4803b898e13da004cbdb00130004004cbad00132fbc004cbb900132f54004c00d001304cc004c38f00131894004c61500131884004c0a1001300ec004c06500132f84004c0a100131884004c38f001304cc004cbdb00130004004cbad00132fbc004c61500131894004c00d00132f54004cbb9001300ec004c06500133e5c004d0d5001315f4004c2a10013105c004d0c50013149c004c61f00131074004c71300130cdc004d0550013186c004cdbf00132f64004c58b001314dc004c34f00130a1c004ce7300133b1c004cf0700132afc004cf3d00130024062c59f018b04ec062c141018b04d4062cd89018b03e4062c0ad018b033c062c18f018b26cc062cb6b018b03fc062c0c502030784080c401014903167e480c582a6031676380c58152031672080c59c9a031673380c5886a031637980c59da603164d980c58c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c069c6f901a7108c069c48901a71bec2e840c583b62faa061c1e317d502b65f580ad8afa02b61a380ad80ca02b608286c281232f84048cf970123184c364400197d6000600081de80ff369403fc0e51b4500060008bd4809b2f6c026cbb90849001e7d286d680030004003c0070329010e0d48086800f0004003c007008716ec358400997b600264238514800f0004003c5bb000f2f6c003c00700132fbc004cbad0549001e1c780078266001e2be80078542001e00080078b76001e03f8007882e001e5ed8007957e001e0218007a0aa001e00680079ce6001e20e80079e7a001e86a80078c36001e6df80078c42001e5e680078142001e86280078012001e29380078ac6001e4d980078c3e001e5b580078886001e0a980079656001e0488007800e013603c804d80ee0136082804d87f601361fa8be0800f0cdc003cf07000f2f64003cec7000f009c003ce73000f3904003cdbf000f162c003c537000f0d3c003c287000f02a4003ce4d000f1bd4003c445000f1bc4003ced7000f120c003c479000f0704003c57d000f2f34003c59f000f04ec003c135000f1674003cd89000f076c003cedf000f1004003c46f000f0294003c481000f0784003c48d000f079c003c6ed000f3924003ce69000f1ae4003c6f3000f3b4c003c46b000f11fc003c48b000f1bbc003cf91000f123c003c007009b00ec026c0b9009b3f24026c56b009b021c026c167009b1554026cbe1009b3e5c026c5e5009b0b7436840079e0e001e013800797b2001e2c580078a6e001e1a78007850e001e05480079c9a001e37a8007888a001e37880079dae001e241800788f2001e23780078902001e24680078dda001e052800783c2001e0f380079c92001e73480078d72001e37980079da6001e235800788fe001e24580078dde001e7c88007891e001e19b80078afa001e5e68007800e01360b4804d8c520136224804d88c20136211804d8df60136767804d88ce013623d804d8912013637c804d9f1a01361fe804d9f5601367e4804d8aaa013617d804d84f6013621f804d865a01367cb804d897e013611d804d8da2013622d804c81230cdc048cf0701232f64048cec70123009c048ce410123162c048c53701230d3c048c287012302a4048ce4d01231bd4048c44501231bc4048ced70123120c048c479012315f4048c37f01233f24048c40101230244056c1e1015b079c056ce49015b39a4056c6b9015b1bcc056ced3015b11c4056c481015b1234056c6ed015b02e4056c03b015b001c05640b99c8202e673180b9884602e637d80b99d9e02e623680b9885602c623f80b188f602c624580b1891202c637780b18df21b6a056c337015b3904056ce5b015b076c056cedf015b016c056c46b015b108c056c47f015b1bec056c48b015b3b3c056c6ef015b119c056cf91015b11ec056c48f015b12242cc407f97b601fe5d6807f8d5a01fe5c8822880131894004c6150013063c004d0c5001304cc004c00d00132f64004cec70013162c004cf0700132f6c004cabf0013010c004c00100130e3c004cf3d001315f4004c2a100134354004c61b00131884004c0a10013105c004c5270013187c004c00900ff044c03fc10500ff171403fc3f500ff1ccc03fc59d00ff2f8403fc3bb00ff0fd403fcbe100ff3e5c03fc33700ff36fc03fd05500ff39cc03fc07f015b033c056c1e31b1101fe1fa807f97c201fe2be807f9cb201fe2cd807f83e601fe452807f87e201fe58d807f89f601fe1d1807f83fe01fe23e84f880134354004d0c5001315f4004c2a10013105c004c5270013187c004c18f00130124004c1b500130cdc004cf3d00133c1c004cbd900133b1c004c027001339cc004ce41001336fc004c58b001314dc004c34f00130a1c004c0a900133934004c6f500131114004c6f100133b5c004c483001311e4004c1c1001306e4004cbdb00132afc004c04300134154004c41d001316ec004cbcd0013002403fc34700ff0c0403fc05500ff076c03fc4b500ff3b7c03fc3f100ff11bc03fc48100ff123403fc6ed00ff02b403fc59f00ff0bc403fc3e100ff04ec03fc13500ff0e8c03fc51500ff362403fc84b00ff213403fc0a500ff078403fc1e700ff392403fce6900ff1ae403fc6f300ff3b4c03fc46b00ff11fc03fc48b00ff1bbc03fcf9100ff123c03fc03b00ff398c03fc42300ff1bec03fcecf00ff10ac03fc47b00ff122403fc6f900ff02c403fcf9900ff0abc03fc28f00ff09cc03fce2700ff01fc1f440b1877602c61f580b1918202c62d280b18b6602c627d80b18b1202c63fe80b187fa02c635580b18aaa3f2201dce59007707cc01d40ad9e0e02b65ec80ad9d8e02b673980ad9c8202b62c580ad8a6e02b61a780ad850e02b605480ad9c9a02b637a80ad888a02b637880ad9dae02b62be80ad83b602b676f80ad88de02b624080ad891a02b637680ad866e02b601380ad890602b623c80ad838202b60dc80ada0aa02b62e780ad821602b61bf80ad87f202b604880ad96d602b606180ad9f9202b60f080ad888602b61d080ad873a02b60f380ad9c9202b673480ad8d7202b637980ad9da602b623580ad88fe02b624580ad8dde02b67c880ad891e02b601d80ad9cc602b621180ad8df602b676780ad885602b623d80ad891202b637c80ad9f1a02b67d580ad8966) (q (ReplayFast.packedGroup 6 0x3f24069c56b01a701dc069c6bb01a71554069ce7301a72f84069cf9701a7178414e40ad9e7a02b672080ad9b7e02b620080ad818602b66c480ad88c602b61a780ad850e02b605480ad9c9a02b637a80ad8c5a02b673380ad849e02b637880ad9dae02b601380ad88de02b614880ad88f202b65ed80ad908e02b605080ad8b1602b605280ad9ce602b60f080ad886a02b60f380ad8de602b672480ad9da602b673180ad88d602b621180ad851a02b637d80ad891a02b676780ad8dda02b623380ad84e202b624580ad8dde02b67c880ad891e02b605680d38b761ac2056ce73015b30c4056c61f015b158c056d055015b3904056c337015b2fac056c0ad01a7033c069cbe101a73e5c069cfc901a704ac069c5e501a712cc069c3fd01a73f04069c6f901a712c4069c48901a717a4069c53501a712bc069c44901a73ef4069ce2901a718a4069cfa501a7041c069c78301a70d7c069cf8b01a72114069c5dd01a71a34214406597d601962be8065883a01960628065862601965ed8065908e019609280658c8e01960bc8065902a01962048065962e0196269806580ca2f5205fcbdb017f2ee433a406597b60196423806595fe019655f806585fa019631b806580ca02fe28680bf969219d2032c1ed00cb30c4032c1f500cb13dc032c3b700cb0efc20f405b8802016e76f805b97d6016e2be805b8186016e6c4805b9c82016e79e805b97b6016e150805b804e016e862805ba1aa016e6df805b97b2016e783805b8b16016e29b805b97aa016e739805b869e016e55f805b850e016e054805b9c9a016e37a805b888a016e378805b9dae016e241805b88f2016e00f805b882e016e293805b8c3e016e05f805b88de016e0c7805b814a016e240805b8ac6016e0f0805b891a016e0f3805b8dda016e724805b9cd2016e35c805b8de6016e769805b88d6016e23f805b8916016e377805b9f22016e247805b80ca016e2dd805b8b8a016e28d805b83e2016e02d80d38bae034e2ee80d38846034e37d80d39d9e034e23380d388f6034e24480d38df2034e06980f9a0aa03e65dc866c81a73e44069cf8d01a73eac069cfc101a70864069c5bb01a70cdc069cbdb01a70ff4069cfc901a71454069c84b01a72134069c00701a706342aa400797c2001e7cb80078852001a032cf3d00cb009c032ce7300cb3904032cdbf00cb162c032c53700cb0d3c032c28700cb02a4032ce4d00cb1bd4032c44500cb1bc4032ced700cb120c032c47900cb11bc032c48100cb1234032c6ed00cb39a4032c6b900cb1bcc032ced300cb11ac032c47f00cb122c032c6ef00cb3e44032c48f00cb26cc032c56300cb2f54032cabf00cb30c4032cbeb00cb1074032cbdb00cb2f34032c0cf00cb3f24032c0d300cb2ee4032c6a700cb053c032c15300cb03ac032cbe100cb0d1c032c30100cb019407cc05501f30abc07cc07901f309dc28040eb931e03ae49a8a4281a70cdc069d05501a702b4069cbe101a73e5c14a40cf8afa033e20e80cf8e26033e5e680cf83f6033e03b80cf86fe033e17d80cf8aba033e16780cf883e033e24980cf82ce033e01780cf8476033e0a080cf826a033e22e8692817f435405fd0c5017f2fac05fc57d017f0a8405fcbd9017f2f5405fcbdb017f007c05fc417017f149c05fcf3d017f3c1c05fc027017f39cc05fce41017f162c05fc537017f0d3c05fc287017f02a405fce4d017f1bd405fc445017f1bc405fced7017f120c05fc479017f2afc05fcedf017f030c05fcd89017f049405fc049017f029405fc1e1017f079c05fce49017f39a405fc6b9017f1bcc05fced3017f11c405fc481017f123405fc6ed017f0fc405fc46b017f11fc05fc48b017f1bbc05fcf91017f123c05fc0bf019f16ec067c5c5019f146c067c1f1019f016c067c5dd019f108c067c6fb019f3b3c067c467019f11ec067c489019f1be4067c0cf01a7415434440cf9f22033e7c680cf9f56033e2dd80cf8c3e033e5f580cf883a033e19b80cf8afa033e04880cf868e033e26980cf831a033e20480cf8aaa033e40a80cf9026033e7e480cf9096033e42680cf8b92033e1fe80cf8536061205fcf3d017f3c1c05fcbd9017f390405fc58b017f14dc05fc34f017f0a1c05fc0a9017f393405fc049017f2fac05fc57d017f107405fc0c3017f362405fc0a5017f078405fc1e7017f392405fce69017f1ae405fc6f3017f3b4c05fcedf017f11ac05fc47f017f122c05fc6ef017f39cc05fc6f5017f111405fc6f1017f3b5c05fc471017f120405fc48d017f1bb405fc125017f435405fd0c5017f0a8405fcbd5017f2f6c05fc01f017f105c05fc527017f2afc05fcbcd017f033c05fc9bf017f2ee405fc6a7017f261405fc2a5017f147405fc443017f214405fc84d017f02fc069ca4301a70e1c069c2c901a72f84069c49301a70d1c069c06501a7134c069c11301a7041435740bf824a02fe1f880bf8e1202fe18580bf93ca02fe27c80bf817e034e1b08556819f009c067ce41019f14dc067c34f019f0a1c067c0a9019f3934067c6f5019f1114067c6f1019f3b5c067c483019f11e4067cf91019f123c067c049019f030c067cd89019f0294067c1e1019f079c067ce49019f187c067c337019f4154067c0ad019f2f84067cf97019f184c067c5e5019f033c069cf8b01a7396c069c09101a7) (ReplayFast.packedGroup 6 0x41e2dd81078b8a041e07f81078a36041e08c8107822e041e4288107909e0162082c55f020b1c4c082c381020b1364082c529020b10dc082c43d020b2f34082c02b020b0084082c0ef020b18dc082c211020b0694082c6b5020b10c4082c4a9020b0f3c2694021979a00862af80218702008626c80218a52008621e8021886e00860158021826a00860a0802182320086070802181b2008606e80218d7a0086158802183020086197802189a6008625480218d6a008635d80218336008607c8021804204160ce816480570e04015c11700570474015c37500570344015c0d900571af4015c15d00570ac4015c02b065d040e24e81038a1e040e26c81038702040e2af810397b6040e08181058b7604162e2810581fe041628d81058232041608b810590a20416427805882072f34081c71302071264081c49702071134081c45d02070d84081c32b02070c1c081c1010207045c081c11d020718dc081c0d1020715cc081c1a5020705740b24101979a04061b0810188ba04063898101826a040607c810181de040631b8101898604ba04ccbcd01330fc404cc08101331c2404c40ff8b761452015c02b01ff00a40cd40f9823203e602080f981ba2fc2074c4a50ded033e26c80cf86fa033e1c080cf8abe033e08b80cf87ea033e08e80cf864e033e2df80cf80f2033e5f080cf9116033e04280cf86121342006c001001b087c006cbd9001b0034067cb5d0ce90036000800d843e003600680cf803e033e0ed8bea803f2f6c00fc50b003f1ccc00fcbd9003f189400fc615003f211c00fc15b003f007c067cb2f019f1434067c7970a29008e40a802382c6184200fc023031d0036000800d843e00363ec8bd880030004006cbeb03bd00065ea800180020036006801f97b6007e5f7801f8fd2007e312801f8c2a007e00f80cf97d6076a032cb250c9900360068bd480b71b1420b400d80b600365ed800d8f920036006806597b201964238514801b0e3c006d0d5001b0004006d0c5001b04cc006cbeb001b15f4006c2a1001b1854006c625001b0314006cbdb001b1fa4006c01f001b105c006c527001b187c006c05b001b1f24006c04d001b4154006cabf001b1b7c006c41d001b0ffc006c401001b3b7c006cf3d001b3b1c006c7eb001b0034032c61b00cb1884032c0a100cb146c032c065019f158c067c0e9019f3c1c067ce73019f1b9c067cdbf019f162c067c537019f0d3c067c287019f38c4067ce4f019f1bd4067c445019f1bc4067ced7019f009c067c46f019f0a44067c479019f30c4067c337019f2fac067c57d019f2f34067c0c3019f3624067c0a5019f0784067c449019f392c067ce69019f1ae4067c6f3019f3b4c067c46b019f0a34067c48d019f1bb4067c0cf01f33f2407cc47f01f3122c07cc6ef01f33e4407cc48f01f30ff407cc6f901f3122407cc47b01f3119c07ccecf01f31bec07cc42301f3398c07cc28b01f3396407cc33b01f3091407cc01b01f307ac07cc1f301f3069c07cc1a101f3004407cc65501f3107c07cc19501f3050407cc13501f31c4c5f840e997b603a63e486b081a711fc069c0750529033e5f580cf832a033a032c00100cb3b1c032ce7300cb016c032c0c500cb186c032cbdb00cb2afc032c39b00cb1f24032c7eb00cb0e3c032d0d500cb4314032c13300cb2fac032c57d00cb0a84032c61500cb1894032c7e900cb007c032c41700cb149c032c61f00cb0134032c41d00cb2bfc032c31300cb063c032c0d300cb3c1c032d05500cb0cdc032cbeb00cb15f4032c0c300cb0194074c34701d3134c074c19501d30b64074c5f701d31b0c056cc370459019679e806587fe019637380659b7e01962c580658a6e01961a78065850e019671880659c9e019637a8065888a019637880659dae019601380659dbe019623780658522019623c8065880201966c48065814a01960f080658892019672580659cd2019635c80658de60196769806588d601961468065891a0196376806588fe019624580658dde01967c88065891e01960c780658bba01965ed80658f9201965f080659f2e01962da806587760196056806580ca03a67e480e9852a03a67d980e987a203a647d80e991fe03a632e80e982721a6a069c17903dd02b628a80ad81d20faa03ac48b0ddd01964848065921a01d202dc13300b70e3c02dc00100b73b1c02dcaff00b71fa402dc7eb00b70c4c02dc00d00b7186c02dc62100b7189402dc61500b7028402dc0c500b7016c032c0bf00cb0194056c18f015b2f54056c0a1015b016c056cb2f015b26cc056c563015b4154056ce41015b36fc056c401015b2fac056c57d015b030c056cd89015b118c056c34f015b0a1c056c0a9015b3934056c6f5015b2f6c056c847015b3b7c056c337015b3cf4056c2a1015b009c056d0c5015b4354056cbcd015b2afc056c62d015b007c056ce67015b105c056c24f015b149c056c6f1015b187c056ced7015b11bc056c291015b11e4056c0ad01a73c14069c2b901a717bc069c15b01a71204069cda301a706ec069c62901a71234069c0a501a738c4069c6ed01a70784069ce4901a71124069ce6301a71284069c24d01a7092c069c6f301a71bec069ced301a73b3c069c46b01a7119c069c47f01a711ec069c48b01a71224069c6ef01a71be4069cf9101a7123c069c3fd01a7))) (q (q (ReplayFast.packedGroup 6 0x3934082c6f5020b1114082c6f1020b3b5c082c483020b11e4082cf91020b123c082c0a5020b0784082c1e7020b3924082c449020b1184082c423020b1bec082cecf020b119c082c47b020b1224082c6f9020b3e34082c3fd020b3eac082cfb3020b3ec4082c071020b0aec082c257020b0044082c255020b0e140e14073817601ce039820e82072edc371410187fa04067d881018582040616181018476059a067c03d019f118c067c34f019f0a1c067c0a9019f3934067ce67019f093c067c6f1019f3b5c067c027019f11bc067c291019f11e4067c0a5019f0784067c1e7019f3924067ce63019f0934067c6f3019f3b4c067c46b019f0a34067c48d019f1bb4067c423019f1bec067cecf019f10ac067c271019f122c067c6ef019f3e44067c48f019f1174067c45b019f1134067c011019f0b74067c267019f06fc067c535019f1224067c6f9019f3e3406740ff85d20fea043cbef010f10f4043c437010d01f60d8807d80fa0e4a000cbeb0003077c00040f9891203e637c80d59f1a01c2015cbd900570f9c01540cf9f5601c2059c431016701ac059c01f0335005e22d801785ea126a008cbcd00230cec008c2450023004400bc01717e101c611580719f4e01c613780719f8601c200ec01d179902465e680918a6e024612c80919b4a02466d18091848a024606a857280132f84004c5e50013429c004c33300131304004cf8d00130ff4004c091001101c610c863080db326c28a40598b3a171a021cbcd00871c4c021c49300870d84021c45d008703e4021c2eb00870574370402b842a00ae03e81b08043368c010c07f004310442e6400d8822063a004c563031d00065ed8001800200265f78009975a19c2000c001001310745f54001800200261c7800997b60026004800d97ca00365dc800d8a3a0036006802197aa00865ed802197ca00865dc80218a3a0086213802197d600863108021979a00865ed802197ca00865dc8021863e00865f08021854a00863e4802180aa008655f80218b76008628e8021937e00862af80218c4a008630a8021804200ae2a6802b8cd600ae24a802b8cb200ae4c2802b859200ae1b0802b83b600ae0c7802b825a00ae15e802b862200ae2ab802b889e00ae5b9802b845e00ae195802b82e600ae3f4867e80432f6c010c8510043157c010c43d004310dc010c847004319c4010c0870043059c010c557003f01b400fc073042d003610f800d908e2f62004cbd500130004004c38100132f6c004cabf00130034004c0b30013002400fc6ff003f1c8c00fcb5d0a1500265f580098012007e059801f97b2007e33a801f8002007e0ed801f96ba007a004c00d00130004004c38f0013186c004c62100130284004c02100132fac004c5bb00131364004cabf00130e04004c55f00132f6c004c02b001305dc004c059001314a4004c49d0013127c004c071001301e4004c517001319b4004c5bb00131364004c3810013157c004cbdb00132eb4004cbb9001316fc004c0ef00131674004c009008706c4021c12f008501c608c80718cda01c62ce8071975a1ada02ccbdb00b32f3402cc50f00b310f402cc43700b30164038c66d00e316ec038c07900e3145c038c4d900e3157c038cbdb00e32d84038cbad00e32ee4038c071019f03bc067c59d019f021c067c009025d01c61ba80ce80b311dc02cc43700b310f402cc1c100b306e402cc4d900b3157c02ccbcd00b3046402cc66d00b3167402cc0d100b32eb402cc08700b313e402cc39d00b3064c02cc573006d00ae2dd802b89b200ae1c0802b8abe00ae5ed802b8b8a00ae07f802b8cda00ae28d802b823200ae08b802b90a200ae5ae802b975a00ae414805880432fac010c38f00430004010c0b300430034010cabf00431884010c61b00430284010c101004305dc010c0210057157c015c71300571364015c38100572f34015c52900571264015c49700571274015c49f00571134015c45d00570c1c015c02b00e301c4081c13502070574081c41505d501c626c8071870201c65ed80718b7e01c62d88071977201c61e28071895601c628e80718ce208ba015c1190057034407c4021886e008621e80218a1e00862af80218e26008626c802197b600865e680218142008601580218282008609a8021804201c6038810382ba040e0cd8103808e040e5f8810388ba040e11981038e16040e5d6867080432f34010c55f004300ac010c13500430504010c11900430084081c0f902070374081c201020707dc081c45d020706040d741018abe0406389810189b204061c0810197b604065e681018dca04062948101887a040621b81018a1604065ae8101805604060a0810187b2040633881018cea04064288101810e0406080870a81670034059cabf01670004059c38101670e3c059cbdb0167186c059c62101670284059c7e501671fa4059c10301671bfc059c7c901671b7c059cbad01672ee4059c1190167045c059c51501672144059c0b3020b1f645ec40b397d602ce1c080b38abe02ce26c80b38d6e02ce41180b3867a02ce24f80b389a602ce29480b3845a02ce059870a82071fa4081c7e502070034081c00102070e3c081c6210207186c081c0a10207040c082c7d917b1040e5f581038fbe040e26c8103957e040e1c081038abe040e5ed810385ee040e0818105820a) (ReplayFast.packedGroup 6 0x4008c61b00231894008c61500230284008c01100772f5401dcbdb00772f9401dcbb900772f8c01dcfcb007719c401dcbdb00772f6401dcbe500772ee401dc2a5007716ec01dc7d30077107401dc7c90077013c01dd0a700770d0c01dd0530077435401dcf3d00772f3401dc077007736fc01dcbef0077105c01dc3330077159401dc5270077130401dc08f007700ec022c3b1008b0344022c0dd008b078c022c1db008b3b1c022cedf008b011404cc1c70133126404cc2ef01330bfc041c45d01070d84041c04117e10116783804597b201162c580458a6e01161a78045850e011605480459c82011672680459b1201162008045814a01160f0804583ce011672480459cd2011635c80458de60116769804588d6011623f80458916011637780458dea011612780458de2011676c804588de01162408045891a011637680458aca01163608045979a011617280458872011662e8045887e011673980458aba0116249804585ba0116046804582ce011622e804588b601160828045813201160228083935e020e34180b280772f6c01dcbe500772ee401dc2a500771f4c01dcbef0077159401dcbd90077162c01dc53700770d3c01dc287007702a401dc7c90077390401dce4d00771bd401dc41d007716ec01dcf0700773cf401dcbcd007701dc01dcec7007739cc01dc0270077111401dc6f100773b5c01dc483007711e401dc1e30077076c01dcd8900773b7c01dc401007711bc01dc0a50077120401dc1e10077123401dc1e700771bb401dce49007739a401dc6b900771bcc01dced3007700ec041c3630107103c041c1c701071264041c083013b2f8404ec2c9013b113404ec361013b26bc04ec0c9013b041c040403b97de00ee2b2803b97ca00ee360803ba0a600ee5e6803b887200ee62e803b887e00ee2ae803b80760276046809d82ce027605c809d8aaa0276040809d9f6602765f0809d935e02760a685ec811f1594047cbe5011f2ee4047c5cf011f042c047c0f3011f020c047c2e5011f10e4047cc5d011f10fc047cb6d011f10c4047c44300f9020e5f2808386c6020e2a68083931e2f82027cbe5009f2ee4027cbcd009f01dc027c59f009f173c027c04f01072fbc041c2db010716b4041c507010717b4041c6a101070b24041cbe1010709b4173404f8b9e013e5f2804f9772013e5e6804f80ee013e2b2804f8106013e172804f8872013e62e804f887e013e166804f96da013e218804f82ce013e2aa804f805a013e5f0804f80ae013e2f6804f809e023e0a786ca810717ec2a6401197b600460088083975a19c2008cbd900231884008cbcd00230004008cbe3002301dc008c0a10023186c008c37f0023167c008cbdb00234354008cf3d00234314008cbef0023159c008c2a10023105c008c52700230044041c08f01070994041cbb701072ee4041c61f01070654041cbd90107186c041c62101072f34041c00101072f8c041c37f01070284041c3b101070364041cbef0107159c041c0e101070ac4041c2fb01070f84041c3e9010709e4041c31b01070c4c041c07701070b4c041cbd501071214041c2e50107167c041c1350107027c041c1b901070634041408f97de023e5ea808f97b2023e5e6808f86fe023e1d8808f81c2023e06c808f8562023e06e808f8ace023e03b808f8b3e023e09a808f8282023e5ed808f8206023e06b808f883a023e17d808f8d3a023e26a808f8926023e389808f811e027622e809d808602765f8809d8f920276026809d87c2027623a809d845a02761f4809d813a1c72008cbef00230cdc008c56700232f64008c62100232f34008c00100232f8c008c07700230284008c61b00230dfc008c59f002304ec008cd89002304d4008c141002336fc008c58b00233c1c008cbdb00233cf4008cfcb00233b1c008cbd5002339cc008c1030023187c008c41d00230bec008c01102030994080cbb902034154080c1010329043e34f85a68203009c080cbef020314dc080c34f02030a1c080c0a902032f34080ce410203064c080c18b02030634080c1db02033934080c02d0203389c080cedf02031bd4080c27b020338c4080c401020311cc080c445020300ec080ce4902030294080c47902031bc4080ce670203033c080c6b902030784080ced702030c8c080c6f3020311bc080c2c302033b4c080c48102033ec4080c48d02031bb405c401185f600465ec80119d8e004601380119ce600465ea8011986200465f78011866e00462b38011827600466c48011826a00460a080118b16004629b8011869e0046143801181520046783801197b6004679e8011979a004603b801181ae004626a80118926004638980118aba004601d801188ba00460088101807a04061a28101888a04060f081018de204060f381019dae0406727810189060406733810188f2040621a81018de60406769810188e204062408101891a040637681018212040636781019772040682a8101880204061ff810184ce04061c881019c9604060e181019cc6040621181018df60406767810188da0406234810188fe040623d81018916040624481018dde040637c81019f220406247810082131174084cbcd02130d84084c04102132fc4084c1a302130054084c06f02130b0c017410784f600b2082c027020b14dc082c34f020b0a1c082c0a9020b)) (q (ReplayFast.packedGroup 6 0x40e2ed8fc0820319f4080cc31041d03c65f780f18aca2faa06fcbe501bf191c06fc63b01bf0fc406fc31701bf2db406fc14f0a0903662e980d9831e03466b780d18ca635c204fc56d013f027c5f740cf8456033e13780cf9f4e033e7df80cf9f72033e30c80cf894a033e37580cf8dee18ba064c31917b502fe3228568817300f405cc44501731bc405cced70173009c05cc46f01730a4405cc47901731b9c05cc53701730d3c05cc287017338c405cce4f0173399c05cc43501731bcc05cced3017311ac05cc47f0173122c05cc6ef01733e4405cc48f0173392405cce630173108c05cc6fb01733b3c05cc467017311ec05cc48901731be405ccf8d01730ff405ccfab017301c405cc2570173095405cc1c30173128405cc4490173078405cc0a5017335bc05ccd710173193c05cc6510b1102ce5ed80b38f9208a2050c31b0b61017602e8116813f2eb4380403f83c200fa04ece29013b180471340999e0e026626680999c82026636880998172026615f82dc811f0d3c143408d97c20236782808d8dce0236726808d8dea02365ec808d8c5a0236733808d849e0236378808d9dae0236237808d89020236246808d8dda0236231808d869e0236143808d9c620236724808d9cc60236126808d8de60236769808d88d6023623f808d89160236377808d8bca0236013808d88e6023623c808d9f2e0236266808d852e0236244808d8df202367c6808d80e202367d2808d84ae02367e1808d84aa023610c808d83860236250808d889202360f0808d814a02366d2808d9b46023634b808d8d1e001a028c05108910206164812c80df2f6c037c84f0a39018e0d2819080bf2afc35340538f123962027cbef009f0fb4027c513009f2c94027cb17031d012e4df8584808b115416a40438002010e5e7804383c62faa01fc449007f106c12a402f850e00be1a7802f84d200be6df802f8bbe029200ac4af0dd500460f0844880032fac000c1df00030054000c00100230044017cbdb005f2144017c229005f1f4c5ea401597b600565db800180220006000801597b60056428851c80030044000d0c500030054000cbdb00032144000cbd500030004017c515007d0006000802f97c600be008802f805e167200ac011002b2f6c00ac851002b188400acbcd002b000400acbe3002b01dc00ac61b002b028400acbb9002b2eb400acbe5002b2fbc00ac37f002b15f400ac2fb002b011400ac117002b018c00ac141002b167400ac515002b2f5400ac0d7002b107400ac459002b1f2400ac439002b0054021c04317b101165ed8045977201165d68045883a0116000804597c601165f2804585f601162be804597aa01165f7804597b60116008804590a201163108045979a011603b80458c36011605080458b3a011628a804583f60116022804b8aba012e389804b8926012e3e4804b80c6012e078804b8282012e00a804b82122f62008c01103bd011620e8045979a011603b804597ca01162fc804586fe011617d8045867a01162c98045823e0116249804580a601161b0804588ba011601b80458096011608f804580ce01165f28045979a01160ff804587be01161ce804580a601163198045808e00da020c341063500465ea801180220106020804597ca011601d803f814200fe310803f800200fe5f1803f97ca00fe022803f810600fe5f7803f979a00fe1c6803f86da00fe220803f809e00fe5f0803f97b600fe20e803f8ade00fe03b803f8c3600fe2dd803f838e00fe037803f86e200fe24c803f85de00fe17f803f8a8200fe36c803f86c200fe02f803f810200fe01f808d81be023606e808d806e0236203808d81922d3a041cbdb01072ecc338408181062f32037cbe500df087c037cbd9017d01060088041810201063108041979a0106000804197c601065ed80418c3601060508041808201be3e9806f80de023610f808d97b202364238514808315c4020cbe300830e34020cbdb00832f34020c077008307ec020c2fb008316ec020c2d300830104046c515011b109c046c847011b2f64046c21f011b1adc36c408180220206000808188822f8a037cbdb00df1504081404f87122f8a026c46b01a501165ea804597b601163e4804c80832f6c020c06d055100be26b841c80230044017c02f00832f6c020c5bb0083211c28a403b8d122f6a017cbd5005f0044017cbdb005f00bc01dcbb700771f4c18e402f802200be017803b97b600ee3e4803b908e1452017d0c5005f0ecc00ad0d5002b2fbc00ac565002b0a8400ac417002b149c00ac61f002b0054017c0bf17c900562b2801597b6005620e80158c5a005679e80158c4200565e68015800200565f1801580ee005630d80158c4a005630a8015814200561bf801581ae005617d801589aa005631c80158e26005634e801589260056739801588ba00562008015817e00564238015a0aa005601d8015979a00563ec801580ee00560b3801580820056046801586fe00560228015827600560a08015826a0056040801597e200565978015802a00be286802f805e013e3c2804f8586013e15c806e808b2f34022c077008b133c022c11f008b1834040403b83b600ee76f803b8aca00ee249803b866e00ee720803b9b7e00ee2c5803b8b3e00ee09d803b828200ee09a803b9b1200ee76380ce80234314008c6210023) (ReplayFast.packedGroup 6 0x2ce82a80b397ca02ce0eb80b3869602ce19880b3868e02ce5f080b39f2e02ce05981038212040e19b81038206051e05f814784ca051e09a81478282051e1e7814785c2051e348814780c2051e29881478e26051e2ae814788ba051e0028147979a051e0b381478562051e2a9814780ee051e009819a8213077c084cbef00dd040e5f28103868e040e7cb81039d8e040e013810383da040e783810383b6040e76f810388e6040e0ef81039e7a040e23c81039ce6040e5ec81038b16040e29b81039b12040e5e781038802040e052810382e6040e5eb81038002040e5ea81038166040e72081038346040e0d381039dae040e23781038902040e0838103899a040e5f081038662040e1a58103a18a040e580810395fe040e86a8103a0aa040e0eb8103866e040e05f810386fe040e17d81038642040e1b581038212040e7e5810383ea040e08181479c62051e02d81479c92051e734814782f2051e769814788d6051e06981479f66051e33681478d22051e2ad814782a6051e0a38b6c82070324081c54900a716ec17040079e0e001e739800797b2001e2c580078a6e001e052800782e6001e0d18007834e001e76b800788de001e2408007820e001e5f08007833e001e72480079cd2001e0bc80079da6001e235800788fe001e03a80078bca001e7cb80078022001e2308007816e001e767800788ce001e23d8007804a001e7c680079f4a001e7e18007804e001e239800788f2001e26680078206001e5ea80078da2001e003805380a6396a0face2703eb02740fac18b01ad04265eb8109979e04260008109957e04260f7810980ee04262a981098b3e04264e681098bce0426202810982121a4205fcec7017f009c05fcedf017f11cc05fcf3d017f11e405fce41017f068c05fc1a7017f3b5c05fc46f017f120405fc107017f133405fcbcf017f05c405fd0c5017f2c0405fcaff017f435405fcbe3017f3f2405fc1cd017f36fc05fc19f017f392405fce69017f05e405fced3017f11ac05fc2a5017f01bc05fc1cf017f1f4405fc05b017f02fc06941718f8a05c6425822881671c8c059c0b302e305c40fac7fb083107365f181cd957e07365e781cd939a07362f381cd8b4607320f7cbcd03df1cc40f741f19c6207c671481f18ff20f020f7c5e306c905c61a581718d3e05c20f6c1df0ce907ae20481eb972a07ae22f81eb892607ae16481eb877a07ae1f981eb83da147a0f3c34b03cf1a7c27541d783ae2f520f2c2610ce9078620481e1895a078640a81e18c8e0b5a0ecc31303b1073e0e78bce83b33124269404f8aee013a0ebc1d717d501e603c81f083af077c0ebc7d303af2edc43d40b5816a15e20a5cbd702970c740a5c847029708840a5c21b029704dc0a5c1970297008c0a5c3f102972cbc0a5c4070297052c5b641cd87e207360e6869082570324095c12b03af08a40ebc85103ab1adc5ec41cf89c20736641839e83971f7c20c41c9938e04ea0e2c7d90a1106de423851480732fbc01ccbeb0073064401cc4a90073134c01cc3bf00710236782808d834202360d3808d9dae0236237808d89020236083808d804e0236239808d88f202365ec808d8c5a0236733808d82f20236769808d88d6023623f808d80ea02367c8808d891e0236231808d805e0236718808d9c92023614b808d804a02367c6808d9f560236081808d9f2e023604681b79f4a06de6df81b79f8606de33d8006817302e402dc05b036d06ee20b81b6833309540ccc199083506de15081b7813e0d0a0dace6702fd02a671880a880c7396c031ce5900c7188c03141b1871a06c62208528835b173c0d6c38d07dd06ae115826e80b7016c5f740b5866a2faa01ccbef00730cac01cc039016906a65ed81a98f9210920c6c2e506c5042e204810b8956042e5f7810b909e042a06ac1c501ab063406a418186aa148204bc06b012f025c0c0c32b030306440c0c40d092505fe37a8180807b00f40bf41a78dea05fa054c0a91c9d068e0548e4c83431b9c726419f83c2079a0ccc1d5089106360e486f8830f0a7c3744185839a1bb20c1c1cb0ddd060612786f082ff1114378417b849a1bca0bcc4350de505ce134828682df2f440b7c0e5023905ae070858082cb038419341638d862faa0b0c52b0751021e639808682bf150c5f14125824a19820adc2e5047904ae0958bda82b309745eb414d820a2f3a09fc1db17d504f61e38bea8277263412d41398d462f3a09bc15902b504ce164894c823304645e8413190a2094a097c27d086504ae4238228817f158c05f41219f5204862f28f988227092c37d410b97de042e31d810b87e2042e16d82d08213055c3664107891a1bb205fc0bf0b1d026678380999c8202665ec80998b16026629b8099869e026614380998152026672680998dea026622280998de2026676b8099814a02660f0809983ce026672480999cd2026621a80998de60266769809988e202662408099891a0266376809988d6026623f80998916026637780999f2202667d48099804e0266241809988f202665f180999f960262028ce7300a32f54028c29700a314d4028c58b00a101266b780499ae2012602481078c7a063a006cda3001b17c40064035868a00d601a8348820b18fc27040f181e204162bf8bea81e303c4082cbeb020b15f4082c08317c9040e25981038432)))) (q (q (q (ReplayFast.packedGroup 6 0x2f84009cbef0027075c009cdbf0027067c009ce490027398c009c0b700273b3c009c467002709c4009c07500271794009c013004716ec0db40139ce6004e7318013816e004e767801388ce004e5f280138ad6004e17d8013866e004e82a80138aba004e06b8013803a004e16e801380a2004e0df80f880072fbc001c003002716ec0db400397ae000e5e780038002000e580800397ca000e1a580038046000e79e8003868e000e5f080038206000e19880038e62000e5e680038e46000e0bb8003908e000e57f80039b12000e0eb80038e26000e0018013826a004e0a08013879e004e0db801380c2004e27580138d22004e27080138926004e3e280138f42004e0cd80138b4a004e00280138c7e004e22e80138562004e2a9801385d2004e00980b980ee0fea011c5e700471b34011c6870d21000e5f28003867a000e198800387ce000e5eb80038e62000e5e680038006008e1bf802385f6008e03b80b880073b7c001c62d00070034001c401000700bc001cbd700071c8c001ce410007068c001ce67000705e4001ced3000711ac001cbe500070cc4001c33d000701fc001c0a5000736fc001c19f00073924001ce63000702dc001cecf0007119c001c271000701d4001c34700073e5c001c03d00073b5c001c027000711bc001c29100070a34001c00b0007041c001c4cd00070f9c001cbe100071cc4001c7d900070cdc001d05500073f24001c00300470ac4011c3e900470fe4011c00500471394011c21300470fc4011c023017f205405fc0fb017f0bf405fc8ef017f07ac27e4003800602fe00d80bf801202fe13380bf8a6a0092046cbe5011b0d1c046cbe1011b0cc4046cbd7011b1cc4046cbcd011b1c8c046ce41011b1c84046c401011b1f64046cedf011b4154046c5ef011b04dc046c50d011b0ca4046c023011b0494046c629011b1dd4046c781011b1e74046c40b011b02fc046c3f1011b091c046c08d01a30fec068c00501a33cf4068c37f01a301dc068c55301a3050c08f4035834200d60d380359dae00d62378035890200d60838035804e00d6148803588f200d6733803582f200d6769803588d600d623f803580ea00d67c88035891e00d629b8035806a03460b980d19c62034672480d19cc6034605b80d19d9e034623380d188f6034601280d19f1a03461fe80d19f56034603880d18ac6034612b80d181b20662006c537001b118c006c0d1001900fe01e803f9dae00fe237803f890200fe0d1803f9cce00fe0bc803f9da600fe235803f88fe00fe0c2803f804e00fe239803f801600fe03a803f9f2200fe247803f833e00fe724803f9cc600fe05b803f9d9e00fe233803f88f600fe012803f9f1a00fe1fe803f9f5600fe038803f853600fe12b803f8c5200fa081cbcf020716cc27540bf8fb202fe0aa80bf82fa02fe1f880bf8046065a059cbe501670b64059c22d0bed026608d8099823202661b785528093078c024c1df00932f5c024c0b300932f3c024cbd500930aac024cbcd00930004024c4e900931ccc024c22700931424024c1ed00933b1c024c0490133026405fcbef00dd0266037809997c602665eb8099979e0266000809997ca026604c80bf8bf202fe19c80bf87b202fe3fd81ce81332f9404cc1d701332f8c04cc33701330bec04ccf3d01332f5404cce7301332f3c04ccd8901332f6404cd0d50133415404cc34b01330d1c04ccf970133076c04ccedf0133100404cc1030133035c04cc55b013302fc04cc14501332da404cc9cb013336fc04cc0990213431402d41038b760c9205fcbcf017f2f9405fc1d7017f0bec05fcbd7017f000405fc55b017f2da405fcb71017f052434840b986d602e62a9811e8093012405ccbef00dd01265f28049866e012609f804980de01260f680498166012605f80499e7a012678380499d8e0126739804997ae01265e78049800201265ea8049844e0126720804997b201262c580498a6e01261ab80499b7e01260478049834601260d380499dae01266c480498cd201261868049938e012602480b9814a02e60cf80b99c9202e673480b982f202e676980b988e202e624080b9820e02e615580b9979a02e627480b997ca02e634580b98a1202e686a80b9a0aa02e60eb80b99dbe02e60b880b987e202e608180b98ab202e61ec80b9854e02e60e780b98ff202e63e880b98f2e02e619c80b9a18a02e671480b99cb602e67e480b882072f5c081cbcf02070004081cbe1039d02fe5ea80bf8cd202fe18680bf938e02fe5eb80bf979e02fe00080bf97ca02fe1a5869081670c4c059c1ed0167076c059c1df016702cc05fc0bf0207077c081c10302132fbc037410397aa040e0ef80ad97ca02b60eb80ad860202b626980ad854a02b633680ad884202b633580ad815a058a05fc0bf02072fbc03740bf862602fe26980bf97ca02fe0eb80bf817e040e1bf810385f6040e2fc810387c2040e13281038a7a124a05fcbe5017f0cdc05fcf97017f2f8405fcbd7017f2f3c05fcbd5017f2f6405fc58b017f14dc05fcd89017f100405fc0a5017f05cc05fcf07017f39cc05fc001017f415405fc1d7017f02fc081cbd502071f2415240b383da02ce5ec80b38b1602ce29b80b39b1202ce5e780b383b602ce20080b3814a02ce0b980b383be02ce73980b397aa02ce5eb80b3960202ce00080b39e0e) (ReplayFast.packedGroup 6 0xbc022cdbf008b069c022cbe1008b3e5c022c011008b3b5c022c5b5008b392c022c46f008b0114026ce69009b1204026c29b009b05e4026c107009b3b4c026c4cd009900ce5d6803397de00ce189803389a600ce255803397ae00ce580803395fe00ce5f2803383ae00ce0bb80338e4600ce39880339c8200ce5e680338066014e1bf805385f6014e2fc80538ad6014e1da80538026014e1f08053826a014e0a080538072014e2a98053873a014e29e805385c2014e0dc80538326014e34a835a8067075c019c31500673cf4019cbcd00672eb4019cbef0067134c019c4a900670da4019cedf0067162c019c53700673624019cbcf00671004019c0a5006705cc019cbd700670004019cbe500670cdc019d05500672f8c019cfc9006700cc029cdbf00a70734029cbe100a70c04029c02f00a70154029c18b00a71674029c2af00a7389c029c27500a709cc029c14500a700d4029c01d00a7006c029c19100a70cac029c3e900a7138c27c40339f9200ce5f18033834600ce0d380339dae00ce2378033890200ce0838033804e00ce239803388f200ce5e7803397ca00ce19b8033a0aa00ce0cf8033807e00ce72480339cb600ce72c8033828a00ce73480338f1600ce0bc80338c5200ce7698033802200ce235803388c200ce23f8033816e00ce03a80339d9e00ce7c8803388ce00ce247803388f600ce012803387fa00ce2b1803387e200ce0e78033873e00ce5f0803380ae00ce180854e805f2f94017c163005f30dc0594023979e008e5eb80239602008e57f80238626008e0008023975a008e5f780239d8e008e06280239dbe008e00c80238832008e01780239c82008e0ef802397ca008e5eb8023979e008e00080238fbe008e7398023868e008e7cb802397c2008e5ec80238662008e19e802387ce008e1a580238802008e6c48023866e008e82a802383ae008e79e8023801a008e17d80238ad6008e01980238046014e6df805386a2014e348805389c2014e5e68053800a014e3fd80538c92014e15880538aa6014e28a8053812a01462dd866680672f5c019cbe10067004c019cbcd0a61008e5ec8023828a008e16e8022802705a4009400d801a2f8a017cbe503cd006600c802f83be3cf200cc02700333c1c00cc473003339cc00ccbd90033162c00cc5370033362400ccbcf0033100400cc0a5003305cc00ccbd700331c8c00cce410033068c00cc1a700333b5c00cc46f0033120400cc00b00331cc400ccbcd003305dc00ccbe500330d1c00ccf9700332f8400cc33100330d2c00cc00100330cdc00cd0550033075c00cc1070033133400cc02f00332f8c00ccfcb00330bec00cc077003315ac00cc0130033051400cc2dd0033399c00cce31003305e400cce4900333b4c00cc6910033018400cc46b0033001400cc0d300330ac400cc55300333ec400cc03300330d6c00cc2c3003100be5eb802f8e6200be5e6802f8e4600be720802f82ee00be5f2802f868e00be198802f869600be5e7802f800200be19b802fa0aa00be0eb802f801a00be17d802f80ee00be009802f8d2200be030802f800a00be158802f8aa600be019802f86b600be167801980320d72011c02700473c1c011c47300472f64011c58b004714dc011c0a5004705cc011c1a30047069c011ced7004711bc011c4810047002c011c10700471334011c19f00473924011ce69004705e4011ced3004711ac011c47f004701d4011c5e50da1004e21f832c801b39cc006cbd7001b2f3c006c001001b2f84006c103001b2f64006c58b001b14dc006cd89001b1004006c0a5001b05cc006cf07001b3f24006c1cd001b36fc006c03f001b396c006ce59001b1de4006c78b001b18a4006c105000d000e5ad800397ae000e580800395fe000e1898003979e000e00080039b12000e5f28003975a000e5f78003866e000e76380038c5a000e06280039dbe000e3ec8003908e000e200800384ba000e0068003805e000e39180038e62000e72080038006004e18a801389a6004e79e80138956004e0f08013800a004e2c3801380a2004e5f180139f92004e2b180138046004e6df801280a32f94028c1d700a30dfc028c2fb00a30f84028c53d00a3014c0db40238bce008e34386cc80270294009cbcd0027154c009ce73002700f4009ced7002711bc009c1a30027399c009c17900273b4c009c46b00270a34009c1070027009c009c2910027002c009d05500272f94009c19f00273924009ce63002702dc009cecf0027119c009c271002701d4009cf910027123c009c3fd00270094009c53500270144009c26700270274009c01b00270624009c3f901b5000e5d6800396b2000e06280039692000e5ad800383be000e5eb800397ca000e5f78003866e000e5e780039b12000e57f80039602000e7398003908e000e00080038696000e1a3800397c2000e0818003811a000e39180039c82000e39880038fb2000e76f80038c5a000e001801397c6004e0098023836e008e34880238f2e008e343884480272f94009c34700273e5c009ce73002700f4009ced70027009c009c46f00270a44009cd8900272f5c009cb0100270034009cbcf00271004009c02f0027068c009ce67002705e4009ced3002711ac009c28d0027002c009cf3d0027041c009c4cd00270cf4009c331002701fc009c0a50027)) (q (ReplayFast.packedGroup 6 0x8e0428023814e008e44580238612017200dc11d0037301c04c400797b2001e4238007800e0c7200ccbd700331c8400cc7e700332d9400ccb5500332c0400ccaff0033087c00ccbd90033052c00cc847000f1e5c286400381e2000e0018007883a2faa001cbeb0007078c001cbd50007075c001c04900074314001d0d500072eb4001c05b00072fbc001cec700072f94001cbd700072f3c001cd8900070004001c003000f0aac003c509000f0ebc003c4e9000f2f34003ce41000f05dc003c733000f008c003cbd9000f162c003ce73000f077c003cf3d000f0064003c1b3000f1004003c0a5000f001c00dc13f00373b7c00dc01b00630dfc018c2fb00630ed4018c33900630f84018c98d00630e64018c3e90063073c018c0610063154c018c7fb00630d6c018c0510a29006e5ec801b8b16006e29b801b82e6006e08a801b8246006e783801b97ae006e000801b97ca006e5f7801b866e006e82a801b83ae006e5f1801b9f92006e55f801b8392006e4e3801b97c2006e5b5801b8602006e02a801b8886006e157801b84ea006e13b801b828a006e01f801b9b7e006e2f3801b8d9a006e268801b8a02006e071801b8182006e088801b82ea006e121801b968a006e5a3801b894e006e25c801b818e04ca003cbcf000f1004003cf3d000f3904003cbd7000f0004003cd89000f2f94003c337000f4154003c1d7000f0d2c003c347000f2f84003c1c9000f040c003cbe3000f0bec003c1cf000f0184003c7fb000f201c003c63f000f2004003c515000f3b7c003ce29000f16ec003c7c5000f1574003c19b000f001c00dc07b003736fc00dc0310037272c097401983ae00665f28019809200665d6801997de00665eb8019979e00660008019a1aa00665ea8019800600662748019875e0066011801983be006679e80198a1200660bb80199c8200661558019979a00666c48019866e0066862801980b600667638019a0aa006600d801986fe006617d801980ee00662008019803200ce09f8033876a00ce19c803387c200ce76f8033873200ce0e780338aa600ce3fd80338c7e00ce1f88033900200ce2aa80338a2a00ce71480338f8a00ce3e880338f4200ce3d18033800e00ce6df8033936e00ce366803382ae2daa00ccbe500332f5c00cc73300332f3c00cc00100330d1c00ccbe10033073c00cc80700333b7c00cc4cb0031006e0eb801b97ca006e024801b975a006e5f7801b97ae006e5e7801b8002006e86a801b97aa006e001801b89d2006e1d7801b8046006e5ec801b83be006e79e801b9ce6006e2c5801b8a6e006e783801b8e66006e720801b8556006e5e6801b9b12006e19b801ba18a006e02d801b9d8e006e82a801b97c6006e7e4801b8072006e09f801b9dbe006e1ed801b8802006e006801b814a006e180801b80aa006e0b9801b808a006e157801b84ea006e139801b828a006e04e801b806a006e00d8032808b2f8c022cabf008b3f24022cbcf008b2f94022c337008b4154022c1cd008b36fc022c03f008b396c022c79d008b057c022c3bb0d2100367cb800d804e0036783800d88e60036739800d97b200362c5800d8a6e00366c4800d979e0036200800d814a00360b9800d834600360d3800d9dae0036237800d89020036005800d97ae0036000800d97c200360e6800d9b7e00360cf800d9c920036734800d82f20036769800d88d6003623f800d830a0036266800d9f9200365f1800d801a011606980458ac60eea01ccbd700732f3c01cc001007313a401cc73300732eb401ccbef00733b1c01cc1db00733b7c01cc4cb003100ce1f4803387be00ce61b83e080472f5c011cbd500472f3c011c00100474354011c0490047000c011c7d90a11000e5eb8003979e000e0008003975a000e0dd8003a18a000e293800383ae000e02d800397de000e763800397ca000e189800395fe000e580800396b2000e001802397b2008e7838023804600ce26980339ce600ce0198039883200e622880398fb600e63ef8039808a00e61bf803985f600e62fc80398ad600e61f080398a7a00e60b080398a5e00e61708039893600e62dd8039887e00e628d8039807201360d28100808b0da4022cedf008b134c022cbd9008b162c022c537008b3624022cbcf008b1004022c0a5008b05cc022cf07008b2f5c022c001008b075c022cbe3008b0114026ce41009b0134029cdbf00a70734029c37700a72f84029c5bb005d01360eb804d89a601360ef804d9e7a0136783804d86d2013676f804d9ce601365ec804d8b16013629b804d9b1201365e7804d88020136052804d82e601360d1804d834e013676b804d88de0136240804d820e01367e4804d97c60136013804d88e6013623c804d97ae0136000804d97ca013619b804da0aa01360cf804d807e0136724804d9cb6013672c804d828a0136734804d8f1601360bc804d8c520136769804d80220136235804d88c2013623f804d816e013603a804d9d9e01367c8804d88ce0136247804d88f60136012804d87fa0136004804d8ac60136180804d805e01361f8804d8b7601360c9804d86e601365e6804d84ea01360e782ae808b3f24022cbe3008b009c022c473008b075c022c1df008b3cf4022c479008b39cc022cbe5008b0cdc022d055008b1f24022c3ff008b0654022c377008b38c4022c0a9008b) (ReplayFast.packedGroup 6 0x365e7800d97ae00365ea800d883a003626b800d97c60036003800d800200361c1800d8aea0036006801783de00565f08015868e005601784d2801b2fbc006cbd7001b2f3c006c41d001b2f94006c003001b0e04006c007001b0004006c00d002b005400bc0170053140c014c01b0053050c014c13100530f64014c6750053021c014c1670053007c014c19b0053015c014c41900531fec1cf401b8006006e5b3801b97ae006e580801b801a006e5ea801b83ae006e5f2801b979e006e20e801b89ae006e5f1801b957e006e003801b8002006e1c1801b8702006e2ba801b8ab2006e5f0801b839a006e011801b82b22f6200bc383002f15d400bc529002f136400bc25d17b10056006801597aa0056001801583ae00565f28015979e00565eb8015883a005626b801597c6005655f8015800e00560008015870600561c080158aea00563e480158d9e00562ac801597c200560f78015802a005e03c8017858e005e08b80178236005e2748017814e005e5aa80178116005e1f3801781ca101a00acbe5002b14a400ac1e70b0500365e7800d97ae0036003800d80060036000800d843e003612e8bd8800f078c003c00d000f001c00ac5bb002b06f40644007800e00565eb8015979e005600080158006005600a8017893e005e2878017801a005e019801783ae005e5ea8017883a005e3988017979a005e39980178e42005e5f280178702005e2ba801789ae005e2fa80178932005e5f1801797c2005e1bc80178392005e00d8017807e005e427801787b6005e0e6801787b2005e027801783d2005e198801680372f5c00dc0030037075c00dcbe50037107400dcbcf0037001c00dc5750037005400dc50f0037126400dc49d003713fc00dc49f0037003400dc001003700cc00dc3810037152c00dc32b0037071400dc84f003700ac00dc3d900370cc42b04015802a19b200bc3e7003500565ea801583ae00565f28015800600561c08015979e00565eb8015883a00560198015806200565f18015957e00560068015800200563988015979a005600380158aea005600a8017909e005e1ec80178ab2005e5f080178392005e01f8017839a005e5eb801797c6005e0e4801797ca005e1ec80178702005e04580178046005e00d801796ae005e1f38017867a005e2698017874a005e204801787b60c0a00ac00d002b2f9400ac029002b050c037400d97ae00365e7800d80020036019800d800e00365f2800d800600362ba800d8072003624f800d89fe0036284800d801a00562dd8015837a0056128801582560e5a006c1d7001b2f94006c003001b15d4006cbef001b2f5c006cbd5001b1c8c006c41d001b00e4006c50f001b005c006c007001b2f3c006c001001b3b1c006c49d001b39cc006c333001b0cdc006c1bb001b3624006c731001b3904006c733001b4154006d0a7001b135c006c5f5001b1244006c499001b2f8c006cfc9001b2f84006cf97001b0c1c006c44d001b1174006c32b001b0724006c2dd001b076c006c01d001b0244006c03f001b0714006c1a1001b3b7c006c58b001b077c006c145001b3c1c006c1a7001b1004006c3db001b0734006c0a5001b3cf4006ce67001b3b5c006c00d002b36fc00ac173002b067c00ac0f7002b06fc00ac179002b11bc00ac4c1002b392400aced3002b120400ace63002b11ac00ac107002b02dc00ac47f002b3b3c00ac075002b119c00ac5e5002b11ec00ac025002b3e3400ac1ab002b3e9400acfbf002b151400acfc3002b061c00ac015008b03a4022c4bd008b0a4c022d05b008b4164022c60b008b074c022c465008b431421d40398cda00e65f7803997ae00e65e78039800200e6019803983ae00e65ea80398e4600e620e80398e6200e65e68039800e00e60bb803997ca00e60018039870200e62ba80398e2600e601c80458a06011601480458286011609a80458282011609880458cea01160448045810e01165ec8045803e011603e8045805601160cd804581ba011619e8045808e01165f8804589a601161168045833a06ba014cbd700532f54014c0030053075c014cbe5005315d4014c3810053001c014c03300532f3c014c001005300e4014c43700531074014c43d005300c4014cbe300531564014cbe100530724014c1cd005100fe0e28bd880532f5c014c1d700532f94014c00300530e04014cbd500531c8c014c41d005300cc014c00700531cc4014cbcd005315d4014c71300530004014c1770053022c014c01b0053019c014c1c500532f64014c16b00530594014c0a700531764014c029007f05740cd40398a5200e626c8039838a2f62019c1e30067000c019c21f00672f64019cbd70067001c019cbcf006700040e24007800e00ce5f7803383be19c2003c313000f2f94003c003000f075c003c575000f2f54003c41d000f00c4003cbe3000f001c019cbe100670d1c019c205015900c626b866c800f2f54003c41d000f077c003c003000f2f5c003cbe5000f15d4003c0c5000f0c4c003c0c3000f2f3c003c019000f1cc4003cbcd000f1f9c003c7eb000f2d9c003cb65000f2d54003cb01000f05c4003c00700631364018c1b100630734018c02300630a9c018c3d90063073c018c7d100631e84018c84d00630fc4018c64301fd008e5f280238702008e04580238036008e0b5802382ca))) (q (q (ReplayFast.packedGroup 6 0x16c016c58b005b04f4016ce73005b005c016cc31005b00a4016c419005b1144016c7fb005b19f4016c023005b0e7c016c2e3005b015c016c02b005b04b4016c2c9005b124c016c2af005b025c016c093005b02ec0cd402981c600a61f3802981c200a6618802997ae00a60bb80298e6200a63d08029979a00a6366802980aa00a62a9802984e600a6016802981fa028200bc851002f3b1c00bcbcf002f263c00bcbe1002f060400bc41d002f362400bc01700531064014c45100531f7c014c7fb0053083c014c39f00530b8c014c0570053008c014c02b005304b4014c2c9005300a4249402b85c600ae5f0802b860200ae16c8029855e00a60498029832200a605d802980d2066a011c459004717dc04040179e0e005e4c7801797c2005e0c080178626005e0bb80178e62005e3f380178f42005e3cb8017979a005e72d801780aa005e0cd8017802e008e00d80238042008e16785968043414c010c40900433b7c010cfc900430084011c2c90047141c011c3ef0047053c011c1750cbd00865f08021979a008602a80219c8200862498021855e008622680218a7a00860498021a082008616e80218322008600e803480372f8400dc0550037060400dca2900370c0400dc339003717ac2684017892a005e135801780e610b200acbd5002b2afc00acbd7002b000c00ac05f002b26fc00ac1d7002b2ee400acbcf002b000400ac41d002b2c0400ac4e1002b13ac00ac061002b053400ac691002b02f400ac0df002b019400ac14f002b054c00acbef002b290c00ac0eb002b0b2400ac92b002b2f8400ac491002b124c00ac347002b081400ac0af002b076400ac2af002b0a9400ac53d002b0b3c00ac367002b0f8c00ac5d7002b0dec00ac501002b09dc0ad400f97d6003e5ea800f8006003e5dc800f8352077a006cbd7001b0e0c006c851001b109c006c0b5001b211c006c529001b0e2c006c1cb042900262708009819a16b2003cbeb000f0604003c98f000f17cc1b4400397d6000e0618003801a000e0018007800e00265ae8009975a00265f280098aea00265eb8009979e002600080098012003e0078015893e005627f80158a1200562ce80158fb200560ea8396801f0024007c5bb001f2f54007cbd7001f2f3c007c001001f0034007c007001f2eb4007cbef001f000c007cb5d001f2f94007c381001f15d4007c1bd001f0704007c1b9001f0054007c503001f005c007c135001f1674007c059001f06dc007c087001f0e74007cbd9001f01ac007c07d001f03bc007c0ed001f0374007c193001f0aac007cbf1001f00dc007c00f1799005e5f280178006005e2ba8017800e005e5d6801797de005e5ea801797ae005e5e78017883a005e1c0801796ba005e00680178002005e0048017802a005e220801797c6005e243801796c2005e5a7801796be005e2ac80178116005e5f0801787ae005e1ef801783de005e09d8017867a005e04d8017839a005e0b780178046101a00ac529002b136400ac1c517b100265ea800983ae00265eb8009979e002620e8009800200266c48009800e00265d6800997de0026199800997ca002619b8009837600268628009800600265b0800996ba00262ba8009a0aa0026853800989ae0026389800997c600267e48009802a00262878009893e002624e80099d8e00261d780098556002628480098bee002624b80098932002601380099c8200265f080099f2e0026183800988ba0026226800988a60026195800983b6002609d800985ba00260488009803a002676f8009834200262008009839a00261ed80098fb200260ee80099b7e0026010800997b20026783800982e600260088009833e00261c2800983be0026031800988e60026725800988c2002679e8009836a002673380098492002623c800982f6002608980099dae002612a80099da20026769800988de002612b800988da002623380098902002623f800988f60026083800980ea00260128009899a00262f280099f1a002600480178356005e7d28017896e005e7df80179f86005e21d8017830e005e0e98017819e005e2b1801787761a4200ac1d7002b107400ac007002b2eb400acbef002b2f9400ac003002b15d400ac015002f000c00bcbd7002f2f3c00bc001002f001c00bcb5d002f13a400bc003002f075c00bcbe5002f2f5400bcbd7002f2f3c00bc41d002f135c00bcbe3002f001c00bcb5d002f2d8400bc13b002f000400bc0170037073c00dc3f10037190c00dc63f0037050c00dcb5f0037142400dc7fb0037145400dc7c500371f4400dc7a101fd005e001801783ae005e5f2801797aa005e5eb8017979e005e20e801789ae005e5f180178002005e0068017800e005e5b0801796be005e5ae80178702005e2ba80178ab2005e5f0801783de005e09d8017839a005e0118017838a2f62006c007001b000c006cb5d001b2f5c006c21f001b010c006cbd9001b1f64284400783c6001e3368007979e001e5eb8007800e0036000800d89d2003600680178006005e0eb801797ca005e5e7801797ae005e5ea8017883a005e26b801797c6005e00080178702005e2ba8017802e006e0f7801b97c2006e1a3801b85e619c200bc00d002f2f9400bc01b002f213c1ec400d979e00365eb800d800e0036000800d89d200365f7800d800600360eb800d97ca) (ReplayFast.packedGroup 6 0x431400bd0d5002f016c00bcbd5002f0a9400bcaff002f30c400bc10d002f39cc00bcdbf002f05e400bced3002f11ac00bc47f002f01d400bcf91002f3ea400bc6d1002f396c00bce59002f051400bc79b002f07cc00bcb6d002f005c010c023004310fc5f1401b97ae006e5ec801b8fbe006e5f0801b883a006e16c801b8bee006e015801b8a5a040200cc1d700332f5c00cd0c500332f3c00cc0030033001400cc3130033005400cc2050033001c00cc0830033435400cc05b00332f5400cc98f00332f8400cc18100332fbc00cc13d00332ee400cc00f0033079400ccbd90033162c00ccf070033107400ccec70033147400cc2a500333cf400cc4d300332c0400ccaff003304c400cc2650033000400ccd89003305dc00cc73100331f9c00cc7a300331e8400cc79700332f3400cce730033396c00cc055003300c400cc19b00332f8c00cc9bf0033017c00cc01b0033110c00cc0210033005c00cc42d003330c400f400581e20016007800584c2001600a8005883a00165eb8005800600165dc8005979e00160008005801e0016132800583b6001627080058c8e001615b8005862e00165ea8005960200163488005800a00660a6801989d6006605e801980c2006615280198a3a00663fd80198832006639880198f4600663d08019803200a65e68029805a00a65b6802981be00a65f18029829e00a60a9802987a600a61ea802981d600a62808029855e00a613b8be0802b000c00acbb9002b003c00acbd5002b09840d4400f8006003e00780158b76005612f803a801f003c00ac015005315bc5f5401597d60056007801597aa00560018015979e00565eb8015800200565dc8015802a00a60148035806600d62748035800600d64c7803597c200d64c58035830200d60eb803597ae00d620e8035800200d65dc803582ee00d63988035979a00d602a8035806200d60ef8035838a00d60cd803597c600d615280358a3a00d6284803597b200d60258035937e00d64288035909e00d621380358fba00d610f8035804600d600f808680671384019c1df00671474019c7fb0a1100a600a8029979e00a60eb802997ae00a65ea8029883a00a60078029800600a60008029977200a6189802996ce00a60198029830200a64c78029840a00a65f08029854a00a628e80298cea00a60418029816a00a64288029884e00a65ec802997de00a610f8029827a00a6014800d801a00d620c80358d6a00d63fd803580d600d600f80358af60e7a014cbd90053087c014cbd7005305dc014c731005300a401acbcd006b01f401ac6b5085900ce5eb8033800600ce5dc8033979e00ce0008033802a00ce5ea803383b600ce0078033960200ce270803389d600ce0308033829a00ce3488033817a00ce00c8033883200ce3fd803383be147200ccb6500330c4c00cc41d0033000c00ccbb9003305dc00cc0190067066c019c1df00670a94019c51d006705c4019c6750067020c019c7d100671e84019c8510067109c019c0ab006706c4019c01f00672f8c019c6b500670ba4019c459006714a4019c2c9035900565ea8015800600565dc80158352077a007c0f1001f2fac007cbd5001f000c007cbcf001f2ee4007c41d001f003c00ac30f002b2f8c00ac01500670604019c98f005f00c4017c2ab179900560ef801597ae00565e7801580020056001801589c200565dc8015854a005628e8015856e005632380158ff6005633780158f461fda007cbcf001f075c007cbd7001f2f54007c41d001f003c00ace41002b435400ac003002b000400acd89002b2ee400acb01002b431400ac1db002b3b7c00ac401002b118c00ac015005f2f8c017cfcb005f0b84017c02f00670604019c98f00672614019c20500670764019cbe100673e64019cec700673cf4019c51d006719d4019c0830067028c019c2f90067172c019c02700672f64019cf0700672fbc019c05b0067156c019c4130067198c019ce73006711cc019c58b006714f4019c2dd0067018c019c03d006711e4019c0a500674104019c1a10067399c019ced7006705cc019c179006711bc019ce3100673b4c019c48100673924019c46b0067041c019ce63006711fc019c4cd006702dc019c07500673b3c019c467006711ec019c025006700c4019cbcd00671cc4019c41900671144019c7fb0067063c019c3dd006704e4019cb6d0067165c019c15300670b34019cfb300670f8c019d05307f900c65f0803180aa00c61368596805f2f5c017cbcf005f0004017cb01005f1384017c061005f1a44017c005005f077c017c003005f2f5c017c001005f2ee4017c51d005f1fec017c02d005f1cc420c402d83ae00b65eb802d883a00b6170802d800600b6041802d97de00b6226802d88a600b65dc802d8a3a00b63fd802d854a00b6580802d862600b6000802d979a00b635d802d802600b60cd802d832200b603d802d883200b61ad802d8f4600b604d802d8aa600b606f802d856200b608581d8802b2f5c00ac1d7002b000c00acbb9002b2f3c00ac001002b003c00acbd5002b107400ac1db002b431400acb01002b2bfc00ac313002b435400ac9bf002b017c00acabf002b110c00ac015005b0604016c98f005b0814016c1d9005b2f84016cf3d005b0a94016c51d005b19d4016c083005b02d4016c851005b2f64016cbef005b)) (q (ReplayFast.packedGroup 6 0x186c004c0090017104c005c01500171104005c439001739cc005d0d500170b74005c00d00171384005c1db0017077c005cedf00171004005c6470017118c005c08f001738c4005ce4900170044005c7a100171e64005c4e900171064005c25d0017396c005cb0100171fec005cf070017398c005c6910017007c005c51d001702dc005c9b700172eb4005cbb900173b3c005cbef0017016c005cbe500174154005c46700171574005c337001711ec005400d97d600363e9800d80120036000800d97a200365e7800d883a00362dd800d8d420036006801b8036007600e8023979a008e155802383b2008e5ad80238782008e0078578803b008400ecbeb003b000400ecbd1003b006c00ec9b7003b2f3c00ec6a1003b2f5c00ec61b003b107400ec031003b16a40e7401b801a006e82a801b97ca006e5e7801b8d42006e3e9801b8b76006e010801b97d6006e004801b8826006e00a801b8872006e16e801b8882006e86a801b883a006e739801b8ab6006e170801b8002006e5e8801b97ae006e30d801b9d8e006e862801b9b7a006e6c4801b8b5e006e33b801b8a22006e3d0801b8f32006e2d0801b89d2006e72d801b839e006e4c3801b931a006e0ec801b862a006e065801b824e006e0a8801b803e006e200801b8146006e79e801b975a006e783801ba086006e0c8801b80b6001e00e8006801b2f3c006c6a1001b0084006cbeb001b1074006c001001b006c006c98f001b16bc006c03117990026000800997a200265e7800997ae002630d800997d6002604f80098afa00262b780098aca00265f2800997de002600d800983a2002626d80098f4a00263d08009801a0026340800988320026580800981ce00262db800880430004010cbd100430084011cbe313990086000802197a200865f180218bce00865e780218cee2f5a00fcda5003f17046d1401b80020a6200cc1db17d5005e3fd81ce802300441d64015883a071a008cbd10023272c008c61d09d9003e5f2800f8b9e003e4e6800f97c6003e170800f845a1352003c537000f023c003c0a9000f06d4003ced7000f399c003ce31000f0294003c011000f392c003ce63000f05ec003ced3000f11c4003c481000f041c003c027000f0a44003c479000f02dc003cecf000f11b4003c47f000f01d4003cf91000f123c003c007001f0e44007c1c3001f11a4007c47b001f0094007cf8d001f01c4007c257001f0954007cedf03b5002e0d0800b836a002e76b800b9cce002e0bc800b9da6002e238800b8002002e6de800b8a6e002e047800b9c62002e724800b9cc6002e05b800b9d9e002e236800b851a002e23f800b830a002e013800b8522002e005800f8306003e7c8800f891e003e003800f979e003e6c4800f8b5e003e200800f803a0352006c09f001b15f4006c22317c9001e7c88120800b01b41524003820e02c2000cbeb0003078c000cbeb000303c4000c0050003000c000cbb900032f5c000c00f00030994000cbcf00030004003c007001b003400ac03517a9003620e800d800a0036001800d977200365eb800d979e0036000800d97aa0036019800d861e00360c0800d931e00360178be2800f2f5c003cbcf000f0004003c005000f0ebc5ea400581e200165e78005800600160028007931e001e5f080078302001e0eb8007802a001e20e800797ae001e18980079772001e00780078262001e13280078002001e102800783ca001e28e800797b2001e041800797de001e09e800797aa001e003800d884e003610f800d801a005e5f78017883a005e0bb80178e62005e5e6801780aa005e0cd8017803e005e043842c800f2f54003c015000f3904003cd89000f2f3c003c1d7000f000c003c313000f2f5c003c005000f001c00bc401002f118c00bcbb9002f003c00bc1e5002f2f6400bc58b002f029400bc173002f068c00bc205002f3cf400bcedf002f3c1c00bc41d002f3b1c00bc027002f11cc00bc479002f263c00bcbe1002f060400bc083002f2fbc00bc13d002f147400bc0b5002f0a9400bc4d3002f3e6400bd0c5002f2c0400bcaff002f04c400bc265002f000400bd0d5002f016c00bc019002f106400bc451002f1f7c00bc7fb002f1fe400bc1f1002f0f7400bc39f002f38a400bce49002f015c00bce69002f05fc00bced7002f11bc00bc481002f041c00bc4cd002f006c00bd053002f005c010ce73004305e4010ced3004311ac010c47f004301d4010cf9100433ea4010c0210047017c011cb6d004706345f1402180060086360802197b200865dc802183ae00862218021804600861c98021842a0086076802181ea00860798021808200866df8021812605b200bc1d7002f000c00bcbb9002f2f5c00bc00f002f099400bc131002f005400bc005002f060400bcbcf002f263c00bc41d002f0c4c00bc4d3002f079400bc205002f001c00bc083002f2fbc00bcbe1002f04f400bc001002f006400bc419002f147400bc7fb002f0e7c00bc057002f006c00bd053002f3e6400bcf3d002f3b7c00bcf07002f3b1c00bc027002f11cc00bc479002f390400bcd89002f100400bc463002f2f6400bc58b002f029400bc173002f068c00bc1f1002f392400bce69002f05fc00bced7002f11bc00bc481002f041c00bc4cd002f1fe400bce29002f2c0400bc451002f1b0400bc3dd002f) (ReplayFast.packedGroup 5 0x10007077c5f5400197b600065ea80018002000e0f18bea80030024000cbcf00030004001cbeb00071074001c00d0007000c002c313000b1424002c2ab000b2f34002c005000f17f4003cbe3000f001c005c1df00171fec28a4007979e001e2708007839e001e3508030800b2f94002cbeb000b077c002cbeb000b1074002c00d000b0004002cbcf000b0c14002cbe3000b000c002c313000b0aac002cbcd000b1424002c009000b1454002c4cb000b005c19c40039d8e000e005800397d6000e20e8003801a000e8628003979e000e000800397a2000e6c480038012000e008800397ca000e82a8003862a000e79e8003864a000e00280038a2a000e5db800397de000e18280038032000e5f180039dbe000e2008003836e000e2b5800397b2000e78380039ce6000e00180078d42001e2698007801e001e2768007800e004e2d0801380b6004e0e78013a1aa004e3fd801396ba1422007c6a1001f2f94007cb5b001f26dc007c00f00270aac009c3db0027064c009cbcd00270eec112400797d6001e20e80078d42001e26980078952001e19b80079b7a001e5e880078b5e001e2768007979a001e2d080078026001e4c38007931a001e16e800780c6001e0c88007803e001a001cec70007009c001c473000711e4001cdbd00073624001cbcf00071004001c4630007023c001c30500073f2c001cbe300072fbc001c33700072f5c001c4e1000713ac001c7fb00072024001c6470007043c001c50900071064001ce29000704a4001ce4100072c04001cb5d00072d6c001c79d000738c4001c0a900071a44001d0d500071444001ce5b00073924001c1a70007399c001c1550007016c001ce6300073b5c001c17900073ecc001c0b7000711bc001ced300073b3c001c481000711ac001c467000500460048011862a00ea006cbcf001b0004006cbd1001b186c5eb400b813e002e004800b97d6002e2bf82a480130024005c1e317d500265e78009800200265e880098012002e005800d801a00465f28011931e00465f0801185f200465f180118bfa004630d8bd6801b2f3c006c009001b002c006c001001b2f44006c301001b0bec006cbe1001b2f8c006cbd7001b320c006c987001b2634006c5e7001b186c006c3ad073d002e5eb800b8002002e5e8800b979e002e30d800b8012002e164800b8002002e5e8800b860a002e5f1800b85f6002e5f2800b9772139a004c001001336f4004cbd100133624004cbcf00131f24004ce4100131f4c004c5bb00130084004cbeb00134314004c41d00132f5c004cec70013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000118000010000000000020000000000000210120000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000118000010000000000020000000000000210120000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000118000010000000000020000000000000210120000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [41, 44, 52, 57, 113, 160, 183, 184, 188, 248, 253] 0x2100000000000000118000010000000000020000000000000210120000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fe6da823d9b4608f66198da48187030c6cd42399b7e08e66de82399ab208e66118d5a807b08dc01ec03d1ad108de11b8239845a354a11bc237047308946a14237844e08de11b8d32804f088c01342278446089e1138d208447088c11cc1c51a19088e1118239843a08e610c823999ee08e667c823999da08e6677823999be08e66658239998a08e66028cc6804f009c11cc227047308dc11cc03d047308b411cc225047336ec11cc0c30473366c11ccdb90473369411ccda30473348411ccd330473350c11ccd53047335a411ccd830473358c11ccd650473356411ccd5b0473354411ccd41047334c411ccd1f0473345c11ccd19047303dc11cc6ad17a1030e01e80c38446030e0e280c3844e030e11b80c3844a030e11680c3806a030e0618239819608e66b3823999ee08e66c082399a1a08e66ce82399a4208e66be82399a6608e66b182399a86354a01ec03d047308b46aa403d807a08e61128d44807b08dc01ec03d1a6908de1138237846e3492113c2270473071468742278446089e1138cfc84470874111c22319c1087666c821d8376336a065cd8b0197032c6c44027804e0876116821d844a087601e821d846e08760e2821d844e08766cf821d9b4208766c4821d9b16087601a821d9b020876061821d9ace08766aa821d9a8a087669a821d9a4a0876687821d99f6032e67680cb981a33ba061cd8b01873624061cd59018730846ad40359b1600d66c480359ade00d66138d70804f009c01ac237006b00f401ac22d006b089401ac1c5006b088c01acd85006b361c01acd6f006b35c401ac0cb006b343c01acd25006b34d401acd45006b355401acd67006b35a401acd59006b356c01acd53006b350c01acd33006b348401acd0d006b00d4061cce1018733dc061cced018733bc061c0c3043b195c5e7403599b200d601a8cda8197089c065c223019733ec065ccfd019733bc065cce10197032c66d4027843a009e1168027844a009e01e8027846e009e0e28027844e009e11180278432009e6b580279ada009e6ac80279aaa009e6a280279a6a009e69180279a4a009e68b80279a1e009e67d802799fa009e676802799c6009e0138239998a332a11bc1c5046f08dc68841c59a0a07160e28d06843b08b410ec21d1aad08b66a4822d8006352a10ec225043b08746a342259a7208960e48d3a843b00f410ec21d1a6d00f611e803d846e00f6693803d9a5200f668b803d9a2200f6682803d807a341a10ec21d044b08f4695421d844a087610e8d14844b08b4112c2251a0508b611c822d845a33aa11cc23f047308e466b423fa1fa08fe87d8cc2847b087411ec2371a250876112821d843a3402112c22d044b0894674422d847208b61168cd4847343ec11cd0f9198108de10e8237844e33fa10ec225043b08746734225845a08961128cd2845b43e4116d0f7197d089e10e82278446339210ec225043b08746684225a1ee089687a8cbc84470874111c219199d087687a821da1e632ea10cd0f3043343c465c41ff83fe42ca101d0b103ff2f9c857400b80163d8a0f8c00b1ec107a60058f5e83cf002c7ae41e580163d6a0eecf5900172f747ab40098012002e638800a83b300240eccc6f0015001e004800798da002a002c005000f319c00341d7800a075e632800683ab00140eacc63000d074600481d1987e002a001c0050007307400340018002000e60c8002839b00040e6cc170005072e00081cb982a000a0e4c0010393304c00141c5800207166078002837700040ddcc0b000506d65f481b597be2fea0d9cbe703672f745fc41b197be06c65f48bf6835f2f740d7cbe717e906b654c800a83572a5c00541a3952a002a0ccca930015065e547800a83232a34005418994e2002a0c1ca6f001505f6536800a82f329ac005416f94d2002a0b1ca6700150586532800a82bf2984005415d94be002a0adca590015056652b800a82af294c005415580160556526800882a7002c0a9ca4b001105460058151949200220a7c00b029f291c004414b8016052e5228008829326a4003413f934e001a09cc9a5000d04de4ce80068267266c003412f92fe001a096c97b000d04ae4bb8006825325840034127800e049e4ac8004824b001c092c9570009048e48f8002822b1efc001410f8f7a000a086c7bb000504263db8002820f1ed400141038e2e002a080c713001503fe388800a81eb1c3c00540f38e1a002a078c6d5000503ae369800281d31b3c00140e78ba2000a06fc5cd000503362e280028197165400140c988620022063c42f001102fe2168008817b10ac00440b9884a002205ac403001102ce200800881630fd400440af87e20022056c3ef001102ae1b3800481470d8c002409f86be001204cc3590009024e193800481230c94002408f86420012046c31d0009022e18c800481130c5c0024087862a0012041c00501070c3c0034081800a0206185800680ff0ba4000407d85ce000203dc2e5000101ce170800080df0b7c000406d836a0002035c15f001101a60ae800880cf04b4000406582560002031c12500010186049800480bf0244002405b811e001202cc08d0009014e045800480a302240024049810e0012021c06d000101060348000807f019c000403d80ca000201dc063000100e60218000806b0104000402580760002011c0390001) (ReplayFast.packedGroup 6 0xf5660f811a85a70b4c5f143d384962f5a034c06903650f461d08bf0879b2ca41e6c4e717dd0f1e1ee8be4873f0e7c1e3cc03006d0e7e5e6839f80920e7e02d802e824304845e84377873e0dde1bb82c4878b25045f143c18e461e9a1ddc7d907771f7c1d9c21517b10ec63e98bd484f32f8c13cc27905a50ebe03c83af80ee0ebe1b68be2875b12845f543a997c60ea617b83a984da0b4a1d3c11717a1068e5f181a39546068e0d1891a82ab05541d3c14b074f117c1d3c38f17dd0e965f783a5964e0e9642483a5975a2e8a157c2af17c10e7e565839f958e06d21c9c4a10fd90e3e56a838f95b206d2170c73905c10e2e5ea838b8bce0e1e55f87a687071f141c1c7d117e50de6444859086ef2b3c1bbcac903690dc63ec8bd886db2f541b6cab306db1f4c3d3436782ce0d9e0b4832686cb2f541b2caa706cb1e0c3d443639f4a0d8e7e083639f7a0d8e7eb83639fa60d8e155836385520d8e7fb83639fea0d8e8018363a0020d8e8078363a01a0d8e1ac836386b60d8e8138363a04a0d8e19b836386760d8e81f8363a07a0d8e8278363a0960d8e82f8363a0b6419a1b0cbcd06c330241afc03117990d764e682fe84af2f8c12bcbe104af222c12b43498692405a1a1c34320f10d6e1a4901886b30d2480d4357868641ea1a4d0110693075c8094343a0e60d0e0ec907485e31e0c1784341890e0d06241819a867f0e5419fc36d07b90c3e187902e86770c3c8184337861e40ca199d04106670e8c821432fa1360cbe22f909c865b0de418d432b83ae06ba194c00707f50c9e2298327889a06ca192c84910fd0c8e41f8bd886430754190c49f063502fe5f780bf8aa202fe05f832188a606ca18fcbdb0dd90c7624d831d988e125218ccbe506330bec18cc56b07b50c5e5ea83178f4e0c5e3d8831783220c5e55d81b4862b211c43f4313909e21fa188c7ab17a90c3e814830f800a40aa186cb0317ad02fe2a880bf817e1552185c9bf05ff2afc5b442f397422fba178c77b03690bbe5eb82ef8fb21fca176c7d90fe50bae03a82eb80e22fc205ac0b503650b9620d82e485d32b04174c44517c5032605e80c9819212620a2c14505d31bc45e842e789320b9e62e849285cb0c0424942e383620b8e3ee82e38c762052170c73f03690b7e3be82df8f0e06d216dc94705b70c245f242d987020b661be82d997a20b662f38be285ab1ccc16ac72103690b465f282d186fe0f6a166c6fd059b1bcc166cbcf059b2f44166c077059b027408b42cb89b60b2e59c8bee85931cd45ea42c797b20b1e59782c78d3220fa162c55717dd0b0e0ec81b285832f54160c72305831e143d742bd867a0af619881ae857715545f742b78c421fb215acbdb049d0ace87790fe855b43b487f400180023faa155c0011fd10aa60008fe6854f00047f24237846e3a6a152c2371d310a8e11b8e96854308dc74a429f846e3a4a14ec2371d21009e0138e2481830304706429b8182382a14cc0c11c110a5e0608e06852b030470242398472378a149c2391bc10a4611c8dde851f08e46ee428d8472376a01ec03d1ba10a2e01e8dce815302a46d94287815236c2113c2271af50a161138d78814b02946af4271814a3572116c22d1a9d09ae1168d4c844b089469f4269844a34f2111c2231a5d03b60768d1c84cb03b468d41c5838a342a131c1c51a11087610e8cde84bf087466e42198432333212ec2191995096e8788cb684b32fa459d425797ba0a1a12acbcd04ab00b412acbfd005d094e5f2825388ea094e29e83e0811f2f94047cbef011f0e64047c555011f154c047c08f04a711d41f0424f8dfe093e09e8bce849b21fc5ed4037806e2f32125c7230fd902361eb808d811a0f6a124cb2716d908fe228823f88b206ca000cfdf000300047f042379d1a08de0e68e8e81870f645f2403d815200f66db803d807a030a054c227015302a411f403d815200f601e8d82844f0294113c2271ac102a611380a9846e3592052cd59014b356c050c0a1014b2f44052c61f014b18a4052cbcf014b02945e640a1815202860508249979a09263118bce847f35fc11fcd97047f366411fc0351af1089e113823f845a3542113c227047f08946a042278446089e1138d30844703b4111c2231a3d03b668b80ed9a3201e603c80ed97a203b62f48bd480f301e4076cbcd01db17945ea40278182009e0138e0e81833804060c1d11c05009e01380c1807a030611b80c19bfa03066f380c1848e030607680c19b3603066c080c19b0603066b780c19ae203066b180c19ab203066ad80c1818208fe32a8bce81db08e4076c02701db088c076c22701db0894076c23701db08b4076cdfd01db091c076cdff01db378c076c24501db373c076cdb501db08fc076cd1f01db34c4076c0ed04933504124cd511ac9091e6f382479b12091e6168d8a848b379c122cdbd048b30e46df40ed844603b611380ed844a03b611680ed9bce03b66da80ed9b6e03b66d180ed9b4a03b66cb80ed9afe03b611f80ed9a3e03b669880ed9a8203b66a880ed9ac203b66ac80ed9ab603b607682458d4e2f4211fcda5047f368c11fcde7047f345c11fcd19047f03bc11fc6a917a1009e11c8027804e379211ccdd70473072c6ec4027804e08e611b8239807a08e66e982399baa08e66de82399b7e08e611c823f9ac608fe6c1823f8186)) (q (ReplayFast.packedGroup 6 0x2dc4094cb6d0253245c094c21d0253364c094c78302530b7c094c78b02531f24094c79702531f54094cb03025326cc094d0c50253222c094ccf3025336b4094cf0702533964094ce410253384c094ce9d025342d4094c1b102533d94094c1c50253371c094c41d02533954094ce1d025303b4094c291025341f4094ce6f025338ec094c223025337c4094ce8902533944094c22502530a64094c237025339ac094c22d0253386c094ceab02533a14094c0a5025338dc094cec302530a94094cd7502533934094cedb02533aa4094cd8f0253399c094cebf025336a4094ce8102533b5c094cdc302530a8c094cef502530a3c094cea702533c0c094cded02533aec094cf1b02530a5c094ced302533cac094ce1702533bc4094cf3b025338cc094cf0102533d4c094ce4902533c5c094c00b0253398c094cf2902533de4094ce7d02533ce4094c2a102533d3c094cea5025307c4094ceb702533dd4094cecf02533e54094ceed02533eb4094ceff02533f14094cf1302533f6c094cf2702530004094cf3702533fe4094cf4b025307a4094cf7302533e44094cfa902533f04094cfd702530aac094cff70253400c094d00f02530d64094d02702530cdc094d03f0253413c094d05f02530e0c094cf7f02533e2c094cfa502533ef4094cfd302530aa4094cff502534004094d00d02530d6c094d02502530cec094d03d0253412c094d05b0253419c094d07102530d5c094d0850253423c094d0990253428c094d0ab025307fc094d0bb025304a4213c41f084f42f4213d0c3084f4324213d0d3084f2c5c213d0db025743848724129a0fa04a685a8129a18a04a67978129a1d604a61568129a13a04a68678129801204a68438129829e04a68358129a17e04a68618129a19204a68698129a1b604a68738129a1b204a68688129a18e04a68608129a17204a61018129a15204a684f8129a12e04a68468129a10604a61a18129a0de04a68328129a0b204a68238129a07604a61878129a04604a61a48129a01604a67ff81299fe604a615381299f9e04a67dc81299f4204a67c381299ede04a60f381299e8e04a679a81299e4a04a678781299dfa04a6773812983b63b7a074c92701d304ac074c9fd01d342fc074d0e101d3430c074d0e501d34324074d0d321b5037e5e880df869a037e5e780df879e037e1a780df8792037e18080df97c2037e17d80df97c6037e18480df8322037e0d680df82a6037e0a780df81d2037e06f8129884a04a6213812980f204a61fb8129922e04a65ea8129826e04a60948429911210a63c18429979a10a634e8429980e10a63508429823a10a62c58429882a10a6541842997b610a65eb842990fe10a63e984298f9210a63cb84298fea10a620e84298cc210a630a842994fe10a60d8842991ae0e0e4538383913e0e0a213cbd1084f046c213c11f084f1054213c0a1084f2f6c213cbd7084f1fd4213c87f084f1e5c5ea442581b6109607282bc883f12bc1fe4415843610465ec84118f062f52206c7d90645102e0f18bea86e30fc41b843c596060f162878b70842f085c5ec41858ce22f3a0b8c1df17b505b60b8816d82da2fc20b9c173030b06140d942fd85fa0f12166c571059910266b784098c9235c2203ce27080f1d047144405883e2faa201cc07023510065f18401922a100664e891287ff0dbc1ffc37b035d0ff65f783fd96320fe21fdc1c501d90fe65d18bee86fb15f4166c34707ad099e7b28267912a3d9a114c917045322245e641e18c76078632381b082f706440bdc1ab02f728d40bdca2502f705ec5b641bf974a2fba0bdcc3d02f728640bdca3502f706440bdc19902f706b40bdc1ab02f7099c0bdcbd502f707840bdc78302f72f440bdcbd902f7087c0bdc1bf02f705ec114cbdb045315ec114417b97a205ee10f817b97aa05ee512817b946605ee1fb817b86fa05ee61e817b859a05ee5e6817b82f60fe61fc87a682f715d40bdc44102f70bec0bdc17b07f710745f543f98e622f5a0dfc1e1037f2f440dfcbd5037f1e0c0dfcbd9037f087c0dfc1ad037f06440dfca25037f28cc0dfc267037f0fdc0dfc37d037f30f40dfca19037f28d40dfc199037f06ac0dfc1bf07f30fe41fdc2cd07f72f341fdc7a707f71cc45eb43f997b606f20dfc7d5037d099e1338bd485b32f5c16cc87f05b320743fa426780f2099e61e82678f06099e3ce826785b2099e5ec826783c2099e5e88267843e099e1d3826787f2099e5f182678bc6099e5e68267813a099e5e782678dfa099a1fcc44107f302841fcc21f07f315d41fcca1907f328d41fcc19907f306ac1fccbeb07f32f5c1fcc39307f314a41fcc4d907f32fbc1fccb9f07f332645d241e18dde07865e781e18de607865ed81e183c22faa1fbc91517c5099e5ed826783be2faa0dfcbdb037f15ec0dfc1bf0453099c114c22907ef08ac1facb9f17dd0fce3768bd085bb2f8c16ec2d705bb302416e43e5872a0f961cc81ae867f158419f424f849e0f9637e83e587ca04721f8c0d907e303840d743ef926e0fbe5398afc87db2f641f6c21307db017c10b43eb97b6093a1f4c8e307d323b45f943e78dda0f9e37e83e7874e0f961c08be4845f08bc1f2c85117b50f8e4c383e3931a06c21ecc36b07b30e541f0417b838605ee3e9849082eb05d40bdc17b17e10f565e883d58232) (ReplayFast.packedGroup 6 0x3a686a80e996e203a65b680e9852603a672c80e98df203a637380e9960203a658180e9936603a63f480e98fce03a66fa80e99dee03a686280e9a16a03a670980e9853603a671080e99c3a03a671e80e99c7603a672b80e99cde03a674480e9846e03a63ef80e99d5a03a609480e99e5e03a643f80e98f3203a63e980e98f9203a63ea80e9922e03a685380e99c8203a674e80e9911603a620e80e99ca203a675580e99eca03a683e80e99cd603a676180e99d0a03a676d80e9854a03a675480e99d7e03a676b80e99dea03a678180e99e3603a679580e99e7603a67a980e9801603a67bc80e983b603a676f80e9881203a60f080e98fba03a677780e9850a03a633880e9836203a678080e99b2603a62d280e9916e03a678b80e99b5a03a65f980e99efe03a679480e99b8e03a607483639f260d8e79c836385220d8e85d83639f5a0d8e7a783639be20d8e0ff83639f8a0d8e0f8836385320d8e85583639fb60d8e7ba83639c360d8e851836380020d8e7c783639c6e0d8e84c83639ff20d8e7d483639c9a0d8e84783639f820d8e7338363a10a0d8e7eb83639d020d8e1ab836385560d8e1518363a0e20d8e7fb83639d4e0d8e80183639d760d8e80783639da60d8e1ac83639dd60d8e81383639dfe0d8e19b83639e260d8e81f83639e4e0d8e82783639e6e0d8e82f83639e960d8e833836383d20d8e82d83639ee60d8e82583639f160d8e81e83639f4a0d8e19d83639f7a0d8e81283639fa60d8e1ad836385520d8e80683639fea4002094c0df02532f44094c1ad02530644094c30902530bec094c30102532f84094c3c902530f3c094c33102530cf4094c3f1025308a4094cbd702531f7c094c1ab0253087c094cb7102531f9c094cbe302531054094cbdb02532f54094c78b025320c4094c86702532144094c7a7025301e4094c5e30253047c094cbcd0253026c094c2bd0253083c094c4e50253213c5f740df879e037e6f380df867a037e80280df869a037e6c480df979e037e1a780dfa03e037e1de80dfa082037e1e480dfa06a037e19880df8602037e7cb80df97c2037e17d80df9f92037e5f180df8612037e7f780df9e3e037e87580df855a037e0bd80dfa0aa037e0c880dfa126037e0cc80dfa13a037e0d680df9f66037e0d580dfa19e037e00480dfa10e037e0a780dfa0d6037e75780df8252037e5e880df9b7e037e06f836385160d8e11c83639bf20d8e0608363804e0d8e215836397b60d8e79e836390ce0d8e42883639d3e0d8e77b83639e5a0d8e5ea83638f060d8e3c5836397b20d8e78383639cb20d8e1f883639b460d8e1148363850e0d8e7398363843e0d8e6e5836397ae0d8e7638363a1aa0d8e5b8836396da0d8e149836396020d8e581836393660d8e6fa8363a18a0d8e85a836385360d8e71183639c7a0d8e0ed83639dbe0d8e204836383c20d8e4278363850a0d8e5f78363a1c20d8e6c98363a1ca0d8e6d68363a1b60d8e6e38363a1a60d8e1488363a1920d8e6f8836385320d8e70f83639c760d8e72b83639cde0d8e7448363846e0d8e75583639d860d8e76d83639de60d8e78183639e360d8e79583639e760d8e7a9836380160d8e2168363a1860d8e85d836383fe0d8e2178363922e0d8e3d3836391160d8e39a83638fd60d8e39183639eca0d8e70883638ce20d8e72083639ef20d8e70d8363916e0d8e46583639ca20d8e71b83639efe0d8e83f836395fa0d8e73583639c9a0d8e7c98363a14e0d8e74283639cce0d8e7d68363a1560d8e15283639d020d8e7e28363a1460d8e754836385460d8e7ed8363a1320d8e75f83639d4e0d8e0008363a11e0d8e76b83639d760d8e7fc8363a10a0d8e77783639da60d8e1ab83639e020d8e7758363a0e20d8e78b83639dfe0d8e79483639e260d8e79c83639e4e0d8e7a783639e6e0d8e0f883639e960d8e7ba836383d20d8e7c783639ee60d8e7d483639f160d8a217c079085f1e74214442da17a10b625790be885704a4215cbd108570f3c215c33d08570f24215c33108570c04215cbe108570bec215c30908570644215c1ad08571054215c22908570fc4215cbd908571e0c5ea4129869a04a65e781298dda05c206fc33d01bf401406fc34d01bf362406fcbcf01bf0d3c06fd01f01bf0ef406fd04101bf0f3c06fc3c901bf0cc406fc30101bf3e5c06fcbe101bf0bec06fc30901bf05ec06fd05501bf064406fc1ad01bf06ac06fcbd101bf037c094cda502530c8c094c3f1025308a4094c41502532f6c094c12910fd08a65e8822997c608a608d8229823a08a603c8229980e08a2094cbd502533abc094c79702532f5c094c7f5025304a4215c7d3214d10a65e88429823e10a605084278fea2f5a094c87502533cf4094cef702531b9c094cde7025336fc094c28b025308e4094cdf902530304094c02702530a1c094cdcb02530a4c094cdf502530a6c094ce23025338f4094cbd102533cbc094d03502533f24094cbe302533fbc094cf1f025343ac094c2ad02530644094d09302530664094d09d025306b4094cfb3025306ac094d0cf02530024094d0870253053c094d06b0253054c094c0a102531984094c61502531884094c62502531954094c11d0253047c094ccef0253331c094cd710253087c094c07902530974094c28502532f54094ce7302533b1c094d0d50253))) (q (q (ReplayFast.packedGroup 6 0xf6076803d838a00f610c803d99e600f6676803d807a03166fc80c59bce031614280c5818a35ba10ec21d047302a411cc03d047337e411cc2471b25087601e821d9bf60876149821d9bf208761228dca8197032c10ec035043b0a146ca40cb8196087610c821d99e608760e2821d81da0876111821d844a0876116821d814a087601a8d748433087410cc2190473096c11cccb5047332cc11cc25d0473331411ccc01198d00f611c803d807a0a2e143828b9b4a0a2e6d1828b851610b66de842d986636fa215ce9d0857070c74f422b885608ae5ec822b885a08ae5ed822b9e5e08ae1158f2c885710ac217cbef085f3cbc217c85d1e5910b6797842d90a23cb2215cf2f085708bc796441fa00a107e0ea900687230e4420fcbe3083f10ac20fcbe5083f26fc81b4391883e0e465e88391a06e0e461c890348857107c215cbd1085740dc215c3852069107e81b841f93a640d220ad069082b001c8354405a0fe1016202907c8823421c208c00921111036866840da19e1036206840f96622f62206d0cf081b0f3486643fda16a0ff618690b686c742f41b1d0bf06c70d8c1e0cb1917dd0d8e2168bea83230e040c8c38516d9045e0d98117864e045e207849281bf0c9c162408997a2022608d8089822e022660d808987ae02261ed8089811a022604480df814606ba019c0df17d500c60198031980e00c20bdc04717e103ee0c080fb82ee2fc207ccf6501f3222c7b340f79efa03de7bf80f7915a03de4518bf281d318543f840df8602037e5f080df98c2037e17d80df8612037e0bd80df8322037e0d680df8356037e06f80e981d203de5e880f7828e03de1b180f796da03de1c280f787ba03de07b80f9882a03e607d80f981f20f065ea83c197b60f061e083fd979a0ff604d83fd814e0ff61f283fd97de0ff6427887e83a7312c26940f9835603e61b180f9832203e607480f997a203e606f80f9828e03e663080f982f603e65b680f9870a03e61ee80f981ee03e607d80f981f2074e20a81d397b6074e5b881d3861a074e17d81d397c6074e4e381d39366074e18081d397c2074e18481d38332074e0d681d390ce074e1fe81d397aa074e3c581d38782074e5e681d3813a074e05381d3883a074e0ed81d3979e074e26981d383c2074a1fec78317a903ee07480fb97a203ee06f80fb828e03ee1b180fb98c203ee0bd80fb835603ee0c880fb96da03ee1c280fb87ba03ee07b80fb81f60ff608f83fd98620ff65ec83fd8f062f521a7cbd9069f1a4c1a7c7e3064503ee07480fb97a203ee06f80fb828e03ee1b180fb98c203ee0bd80fb835603ee0c880fb96da03ee1c280fb87ba03ee07b80fb882a03ee5ed80fb96e203ee18680fb85f603ee5f180fb938e03ee4d980fb860203ee5f080fb861203ee0cc80fb835a03ee03c80fb81f60d3e48b834f97aa0d3e444834f91160d3e3c1834f8f160d3e5e6834f86360d3e5ec834f97ae0d3e20e834f89a60d3e625834f83c60d3e5e7834f83c20d3e0e9834f909e0d3e428834f90ce0d3e5f7834f8f4e0d3e297834f87ca0d3e3f5834f8e6a0d3e107834f80060d3e030834f87c60d3e018834f8b7219c20e9cbd903a70ff40e9c41f03a7150c0e9c52f03a70f940e9c81503a7074c10741bf869e2f5207bcbd101ef06ac07bc19101ef2db407bc38501ef2dc407bc30d01ef0bec07bcbe301ef271c07bc30101ef2f8407bc30901ef066407bc1ad01ef08a407bc40d01ef01e407bc0f7037f245c0dfcbd5037f222c0dfc783037f0c6c0dfcbd9037f0fc40dfc39b037f0e640dfc1bf08230fd4208cc9917dd10360d6840d83221036184840d85f61036180840d97c210365e8840d835610365b6840d870a1036114840d814610360cc840d874e103660d840d97aa10361e0840d979a1036053840d835e10361f2840d873610365f7840d837e103664c83f487832f8c1e0c8890783178c48b436386020d8e5f0836385f60d8e5f1836386120d8e0c88363835a0d8e1b183c1979a0f0644483c1922e0f062f18bd486c706b41b1c19106c70c241b1c2fb06c70c041b1cbe106c703a41b1cbd106c70e041b1c14706c70d8c1e0c2290783037c1e0cc61078305ec1e0c3dd078310341e0c3c108232f64208c78317a90f065e883c187820fc2206cbd1081b2f8c206c1d5081b127c206c0a7081b0c6c206c3a7081b0a04206c079122d0f060cc83c183560f061cd83c187320f060df83c187ea0f0664c8bee86c7087c20840e981d20d8e5e781e2869f1f241e0412997b204a6423840c81d31bb40b840df869a037e5e780df81be03a6376817081bf037c074cbd901d31e0c5ea40df879e037e6f380df9b7e037e14580df8472037e6fc80df8182037e01380df97a2037e06f80e9867a03a680280e9869a03a66c480e9979e03a61a780e9a03e03a61de80e9a08203a61e480e9a06a03a619880e9860203a67cb80e997c203a617d80e99f9203a65f180e9861203a67f780e985ea03a678f80e9a1d603a615680e982f603a682a80e9832203a684980e9833203a684e80e9835a03a67d980e9835603a686780e9801203a684380e9829e03a683580e982a603a641880e987e203a678380e99b4603a611480e9850e03a65ea80e99ce603a620a80e9843e03a66e580e985be03a63bb80e98f1603a65ed80e99e7a03a65eb80e99d8e) (ReplayFast.packedGroup 6 0xa9a23bc4771f3d11c62388f8488ef11c47c041dd83ba3db2238c1dd1ed1002e7aa800a88df3d4c00541f19ea207c2236cf4f03e107a67a581e883cf3d1c0f341e588da0792111cf4303c9077611181dc88db088c7a242a19e3a0a82235cf1b05410a7e78c829e88d33c5c14f429d9e2a0a72233cf1305390a56788829488cb3c3c14a422b88ca08aa146cf0b0455088e111828c88cb088c78644639dea11c2230cef308e11166778847688ab3bbc23b44519dda11e2227ceeb08f1112677484a4888b3b9c252443b8876129a138cee3094d088e111827088773b94111c2231d9110d6766822384463ac2215c2231d6908de744823684d73a1c135441f9d0a09aa134ce8304d11056740826884cb39fc13244119cfa0992131c41104c5097e73c82628447088c12f44119cf6088e1118e5c880b3984111c2231c850ff67238223844638aa1fdce2f0447088c70a43918446386214dcdf505350a666f88298852f0e4414b422d9bda0a5a111c22304590e461118dee8527373414943639b960a4a148cdc905210d6e6e38290851f0d6c14742259b860a3a111c22504450d6e6e28225844a369a113c2251b55030611380c0850b0a140604225844a36321accd91044b08946b94357844a35da10cc21907f50ab687482ac869343ac156425b9966096a1a1ccb504b507fe0ff84348407080c1b141ff83fe10ea101c20307f90cee19d844e866f0cdc208433b8676114219bc33708090cee19d8356866f0cdc1a1433ba0ce115219bd06508290c3e1878458854b0a9423042a385460e42187c349066d0a96152833a85470a8c18743498692409a152c2a520490a8e15190228693107c1ac42a5854a0d6a151c2a30691107e8018462854b400423242a39ffe107a0eecf4103b90a862358444853f11b4233429d88de11a214ac48d090908ae24a822a851b120c146cf09091509c677084a0846f08dc224426b854a11ea134c2a30901099615084ae84c70a7c258425f8856097e73b829c845b37ac14a42239b820a32052c2230149089611282708447088c116422584be09aa111c2230449097e134825f9a5a097e132825f99e2098a12dc25f04b7096c664440f879a103a1a5c34b0a0b09745f042b3a1ce0ace1598505a1c614168708505a1be14161568505a1d6141663e90e88a03076c5f542d985b22f6a044c08917c90f9e37f83e6849f093c5e8425398ea094a1f5c14307d50f661ec8be4859b0b345f24315862a2f6a27ec6fd17b50cb60ea832c85db0bb45eb403180622f320e9c1d317d50d861b08036867f0cfc5f24369800a0da204ac003012901160dd80448427084c5ec416583a20592107c20f17b113e62a88bee89ef210c5ec44f58f5e2f52279c7a917a913c63d58bd489df20ec5ec42b185622f82276cb9d17dd13ae5cd8bee805f00bc5e644e990822f62273c7f317ad138e3f88bd689c3244c5f144df80122a6a26dc1d71301135e46c8be0839706ec2d04131839604c2269c55317dd08461088bd889a3153c5f744cf8ab22fba266c91717c5132648d8be2898b23745f041c9800e2972042c1c9010913062698bea87c30f845f2408d811a2f9208dc11b17a112fe3f68bd6823b04745e8411f823e2f4216bc2d717c50f5e1eb8be48637075418d43df87be2f9208cc11917a100b60168bcc897b236c5f044bb91ae2f821bac8d517c106660cc8374896f15d425ac2fb0921017602e84b58b562f3a08ac115096b2b345f9442f92222f8a165c3cd05970b2c5ec42dd94f60b7653b81b4813f07544b640998132027e04f82dc87832b741e0cadb17e50dd60bc842e839b0dd41e041b7839a06da259c2fb07ad086610c8cf2885710ac75044b188563a8a257c42b1d49129e77b8efa894b3bdc77e44a19dee3be224acf1f1e45123678f8f2489173c7c790422b84563cca242c22b1e69120e1158f30883f107c8054391872240ea20ac41520dd101620290828823104484643fd87fa42e21b1c3632181103620690d0890310ac753447b88563aa223ccef71dfd11de77b8f0088e33bdc781446f9e3e3c9a236cf1f1e5111ae78f8f2a88d308ac79b446784563ce2232c41f2019118e20f900e88c30e4481e4459872240fa22ac41520e111462029084889f1044847444988563aaa222c22b1e75110e20690d2807b00f4710443b87fa42ea21ac3632185009e0138e3c88671f4c219c7d5092110c63c584318efe06d21bac4af17d508561f8821486a32f441a8c37506a3038408e425d932209765f2825d932a09761a88bce81eb2f5407ac0ed01eb1eac07ac0f504b910be08081b4885b2abc5f143dd8fb60e3a1edcbd707b71f741edc6150fe90a2e3ed87f484bb06640da424b97de092e26c8bd8848f092c5eb40e997ae03a63ee80e8848b1f643fa42398d0208e634381b0843b077c5f541c587b62f92076c7a717a903965ea80e58ef61eba065cbe501970f7c065cc6107b9031607281ae8183032c6c94027804e00f6060803d843a00f6113803d814a00f6116803d844a00f6111803d81da00f60e2803d843200f6679803d99de00f601e80c5979a031602b8cec807b087401ec227007b029401ec22d007b089401ec223007b03b401ec1c5007b086401eccf3007b33bc01ec03d018b2f3c062c5ab19d900f610e803d844e00f6052803d845a00f6112803d8446)) (q (ReplayFast.packedGroup 6 0x5de5e88177870205de37f81778806093a0bacbeb02eb05d40bbcbd502ef1f4c0bbc1df02ef092c0bbc24d176d05d637e81758dfe05d6376817597a205d65f28175870205d627d8175823a05d6055817597d605d62b88175874e05d61648175859605d620e817582ee05d617a8175860e05d65ea81758e6205d63998175979a05d60bd8175803e05d65ec817582ea060628b8181805206060ed81818496060609481818a3a06063ec8181884a060606d81818f0606061e381818642060616a81818a2206060d7818197de06061cd8181962a060627581818332205a0bac2cb02eb06040bac1750a4505ee37e817b97ca05ee17d817b97c605ee37f817b8dda05ee5e8817b870205ee28d817b97c205ee16d817b860e05ee17a817b823a05ee055817b8ae205ee033817b874e05ee01d817b80f205ee37c817b8dce05ee165817b838605ee0dc817b82f607ee5f881fb97b207ee0dd81fb8a7207ee16a81fb849607ee09481fb8a3a07ee3ec81fb869e07ee21281fb8d3207ee34b81fb81b607ee3cf81fb8eea07ee1f181fb97e607ee45081fb83f608164458205910a08161908205865606c20fdc4bd03f710bc0fdc66103f72d9c2714175807605d61658175830205d626a81758a3e05d60ba8bee80cf2f94033c06703f7033c286417597b205d609481758fb205d63a78175962a05d606a817582ea205a0c0c03b030302d40c0c0d5025105ee0de817b838605ee26c817b97de05ee125817b849a2eb20bbcbe502ef15c40bbc38102ef0b2c0bbc3d702ef02340bbc33d02ef10940bbc3f1025103ee0b680fb81f606ca00fc075003f00ec00fc4dd003f081400fc209003f034400fc1fb003f007c0bbc49902ef02d40bbc34102ef11cc0bd40b580ea02d60b680b5836602d60c080b582ee0baa00fc075003f02d400fc19b003f011c00fc01f08af0bac22bc16508af115c0d94473836e11ce239853b88ae14ee0cd853b836614ee00f81648a732a9c29cc783062114de02b819a8a6b1e0c0da451d97b21476165851d84961472298c9fb036113ee37e84fb97ca13ee37684fb97a213ee1c084fb8dfe13ee16584fb97aa13ee39884fb8e4213ee39984fb979a13ee04d84fb814e13ee60384fb823613ee05584fb8a2613ee29884fb90e613ee43384fb8fa613ee3ea84fb8aea13ee5f584fb857a13ee28884fb883a13ee1e384fb97de13ee04884fb873613ee1fa84fb871e13ee24c84fb89f61302298c6ed0a632f44298cbd50a631cc4298cbcd0a631bf4298cbe50a630e04298c6ff0a63301c298c11b0a632fac298c6ff0a631bb4298cbd10a6302ac298c6fd0a632f94298c3810a6315c4298c09b0a63029c298c5110a632fbc298c531175902d60b680b48a63092c298c1df049900fe01f8531801e2fc2296c639036114ae7d9852b91d63ec2293cf910a4f3e34293c5050a4f3ea4293cfa50a4f3f04293cfbd0a4f1204292c47b0a4b3fdc292cff50a4b141c292c4a10a4b416c242424b908e092e427824a8a470024291c2d517a914861f484de8a3f135428fc4dd0a3f2fbc28fc84917b114763ec84e88a372f941bec30106f9145e624819a8a2b01545e6405d80f210ba02bc05700bb01745e645138136144e05381ae8a232f94288c3e50a1b0af41e3435586aa2faa182c30517c107960f28fba88ef3e747dd44719f3a3ed2224cf6b1f0508ae7b58f88844708ac111428d851a088a21dcecb089109c6765827084c7098c759425f84be3aca1c8c3911cbd10d67228e5e88570e4473244059c8a39921fece171c5908b670b8e32843308641164225844a08b20f2c47703bb11c40eec1dd03cb0794115c22b07fb10ec1fec43507fb10ac131c26307f710141c8c3fd052f0fec14bc391051f086414b424f8dda093a10cc227051d029610c80a48a17086428540a9843202a225cc2190a2111de10c847688e3086423841dd843207720f2c21903c908ae10c822a8877086421d4435843210d2215c2190855098e10c8262880b086420243fd84320ff21fdc21907f50e4610c8390852f086414b428f84320a3a1abc21906ad0d6610c8358844f086411343b584321432142c21905090a265048a068487090c1da40c189720a22054c0c1015114460608dac8a1b03042884285850a1432285c2850a150d5e1ab8da886b30d646d440a5814a36a2288c3571b5d14361ac8dae8a1702946d74227814a089a221c44321b9123624690dc8a13123486d41ffa14a07fa245d0a509151296851848a86770cec84c4485890a4262187c30f0949141e187904e80033f1c00044839f8e120a282cfc5090512c67ca8fac895f3e4c7d6446f9f2a3eba005c00b1ef1118e2378f788543118c150446b88c611aa230c46108d5129e7618eda86c73b0c76e42379ce208da013c0271cad0a4e0138e54850f0a1c14940a981520d8a1abc3571b1d02960528d8e86b302941ac4495a1be439212dccc704b50d0e6638342866f0cdc84b42a5854a1252252c2a520a11286152904a85470a8c823449585464132052c0a51ae9030605280c086af02941ab4443a196110a246d0c908851036863840c83ff42b40ff448ba15607fa101d0a904050cee830833a890b417c19d430f9ff60c3a000cfdd0001120e7ed800085573f6415544819fae0aaa154cfd5055111ee7e982a8854f3f4415344799f9e) (ReplayFast.packedGroup 6 0xc0e1c683a6854f011c0cd40859f6602164778fb0808300bc020c255008301045f8404d860601360268084813f221404f407f88f201fe153807f86aa11c2011c02300ff01fc5f84293883a1242143c221050f0de45eb423d965e2db2013c03d004f0a4c013ce41004f009c11ece27047b310c71440a983a202a6054823d9b7e08f66de823d847a0a1a1aacfc906ab155c7e5425da03a097612e835597c20d561aa901e84bb407412ec25d203d1536849854d85d2424201ec03d02d715340b5cbcd02d7384c0b5c16b1c2115365ea854d9c26153639b8e10804f38e4013428789720a1a137c26f0a9b15545f0451d80f21532165c2a505970cec165d05b05974174165d05505971474151426d9eca09b613b8f66842b2f8410ac5b7042b169c10ac2cb042b09b45e640bb842a2f6205bc0b7017702ec0d7403b874e00ee01d811c81bf037c5f743b5886a097a142c285076b00d41da4583979a160e136802c85ef2f9417bc2f70b070dfc1eb44b397ca12ce1bf84b28b03106c2bdc301092115e66d285798d26368a2bbc1e1030915ce5ec857385e213a22b7c1a5042515a60d28569835206ca0bac4a502eb42740bac1752135141e7c885079f52141e7e085078902141e24185079fee141e28385698a4e15a624285699ede15a682d856983ce15a6250856988ca15a67fa8569888a15a623d85699d9e15a67de85699d6e15a67d28569882215a67c585699cc615a67bf85699efa15a645582f8847f3fbc11fc2db1fd905d60ba823e8ac73dfc2b1cc551ef915767b2855d84fa3d9a2adcda50ab71a246d1447388ca11ce731847388e611122acceb71d9d11ce2398ece8aaf3ecc2abcc5b1f6115567b28555911a3d9a1b9c3730aab0fc408d455380f2154e29a854c8aa30eb45ec454f8a1a153e076854d8d820e9a29dc1210a77304408e43899d9e14ea1b9c37307130e240d74531926e14c215fcfb3057f0afc7d845419ade15063268d708a771114232453593a614d64e28535939e14d65e8853197ca14c61bf8be28a4b08ac292cfa70a4b3f0c292c4810a4b1124292cfa30a4b3efc292452f8e622f32291c1d70361147e5938b708a3b410428ec9f32085143603c80ec8a072a94281cab9036913763a784dc89f738a427dc1731c4d13ae82084eba08613ae1cb84eb873606ba26ec74703691356444842e88e7104475b4457894a1422137cf6504df09bc7b34419965a10665518b7087631f545ea43ad97a20eb61f8811c86f3186c5e843298f220ca63c681b485f3396c17cc4311cb10b7e2eb82df85be13ca165cbe105970be415741d199da074602b8cee83873ab40e1c7df1d5d01ce7d980739f6201ce03981c391ca2fca0bfce2902ff05fc71341779882066a0bac1d1071d02ae27a80ab81ca14d2048cda50123038c6d140739f6601ce4788fb0803f007c5eb404997ca01261988090803f140c00fc049003f0ec400fc049003f219c00fc873003f1bf400fcbe5003f2fac00fc571003f05d400fc6ed003f2f4400fc381003f1bfc00fc2cb003f146c00fcbe1003f2f5400fc7c9003f1f5400fc41d003f12dc00fc499003f124400fc073003f0c2400fc1c3003f2f3400fc177003f02ac00fc393003f127400fc3ad003f127c00fc0a1003f139c00fc3a7003f132c00fc3c7003f14cc00fc7d9003f2f6400fc3f1003f007c194c39b0653059c194c23f07e902ae37680ab97a202ae37e80ab97ca02ae1c080ab82ea02ae5f580ab8ae202ae02480ab8dfe02ae28d80ab97c202ae5ea80ab8faa02ae20e80ab896e02ae24880ab861202ae0e180ab979a02ae0bb80ab81560ca6433832990e60ca6165832986f20ca625f832996020ca61948419867a1066212841983f604a2194c2cb06530f6c194437997a20de60558379883a0de65f283798c4a0de630a837986520de619e8379884a0de60fd812886530f1c194c4c106530814194c1cd06532fbc179c2c905e5070e5f181c38c42070e44481c38bc6070e55f81c3885e070e5b384be80931bf4024cbe500932fac024c571009305d4024c6ed00932f44024c38100931bfc024c41d00930de4024cbcd009305dc024c0ab00930ca4024c3ad00932d94024c0ed009301e4024c3e7009301240e1c1c30a250ca637e83298dfe0ca6376832997a20ca65f2832987020ca60ba832997d60ca61bc8329979a0ca65ea8329865210661d3841980f2106603b841981da10665f18abe88074104201c2c920850e1e84e8387871e426a1bccbd506f32f941bccbd106f30e041bcc57106f318841bcc34f06f32f8c1bcc2fb06f302241bcc07906f303b41bccb65097d0d3e2f1838686430c845e6432b93660cae55f8b728653028425f43218b520de2166c5e306d90b264ff8530849f0b345f0417582ea093e3918bd484972f94125c57104970e04125c0d9049707ec125c2bd0497029c1904205878e081629784c0830309ec194417582ea06065f581818832060624e81818dfa06065f281818ae2060616481818dda06065e881818702060637f81818596060621e8181865206065ea81818e6206065e6818182ee060613f8181815606060fd81818302081615e8205812206ba0fdcbe503f703640fdc3f103870af4048c3c701230244260418197a2060606d812882f72f940bdc3c702f7315c0e241778dfa05de5f281778dda)))) (q (q (q (ReplayFast.packedGroup 6 0x17ce5588b708be30d2c2f8c99317c917be1a385ef869a17be5f085ef8b6a2f3a2f6c5270bdb0c9c2f6cc5d093117ae25e85eb990a1312007c00f002b00545f845e9801213722f3cf990bcf158c7cb437386e62f622c3cbd90b0f054c2c3cb2d0ae50d4e1a3835386a6161e5f285878dfa2f3a2a7c7d317a9036e1f880db835e036e5ec80db81b60dce593837390920c8a0a2cbdb028b09340a2c191028b15540a2c847028b213c0a2c40f028b05141b9cbef06e712ac1b9c399045d05165ec814586f605160c8814587e2051620783b2827b04f40a2c145179d077607c81dc83f707ec5f5424b84962faa19bc5350a9d07fe19b81fe807b00f4729430f807a3942054c0a90b0d053639a8bd6827b04f40a6cbd1029b1bd40a6c14d17b5051637f8145828a2f6a16fc37317a102d603880b482b7056c187406785be2f52031c06300cd02ae0558bd4809301245f545998b322fba210c7d308410c0e1818bd0842b16d410a45398a722f52166c2cd17a90d3e1a78bd4896b1cb425a450d8762143229dc53b17a117963ef82168bc33dfc2f0c8b11ef9173e7d085cf9f46173e2e78f988ba73f242e9c22b0ba73e9c2e9cfc30ba712042e9cbe30ba70fec2e9c4850ba73dfc2e9cf7d0ba73fd42e9c47b0ba73ef42e9c52b0ba701cc2e9c8b1036104be423812e8b3308c42e9412f8fb204ba2c0c57d0b0112d655b84b5910e1662219c57d096903e613780f981f22f8a0e3c491038f10cc0e345df861a177e27f85df881e2dc21d8c3b1038f071c5ed45db97b61bf22ecc1cd0bb3103c2eccb89045f2fbc117c22f057513465f784d18576134663a84d0892f124424bcc75092d175e55f85d793662da22eac2db0bab28741cd45d3895a0b121efc3df17a114765e8851d8b6e147628e84f08b6f2f442dbcc310b6f16dc18845d1889a174621c831c8b9f3e5c2e7c563089117367df85cd855617362d8823e861f06d4187c30f0b9b03fc40c43d187a2173617a8bf08b732f442dccbf10b730bac2dc43d197ca0f462b583d189260f460e283d188ba0f4622d83d08b97163c2e5cbe50b970ffc2e5c39b0b9707142e5c395057904c61d081308b93078440944d789ae172664e84ba847f166c11fc23f0b8f3fd424245c5957e17164d98b6c8b8710e414945c180f213ca2dfc2f507ad16f603b83de852715f414945bb823e031606d80c48b73035c08f45b780f2047a2d9c2ab0b6712142d9cff50b6311ec2d8c2a90b630d547dc44218762108624984208b5f09d40d9451f81e6147e08084f48a17211c285c1e1103108f64d9823c87bf047c1efcc31074d0e6e5f2839b87be0e6e63483d685870694161439787360e5e1cb850b8592142e00181ae8a072f64281cb2709d10ade39882b68917140c245c1b509172c8c5b843f983be2faa19dc5310a15014602881ae82fb05bc0bec17d07f10c3e0ad830f81e606d2097c817025f04bc40c430997ca0c2618483d684bb2eb428f41d1861e074682a81d197ca074685381d183a2097682d825d86760976245825d866e097682c825d85460976199825d97de097624a825d84ba1422245d0a70917122c2d7c5090b5f0acc2d7c4950b5f43642d7c32f0b5f10342d7d09f04050b0e17c82c38b420b0a1dac465076b0a541dacf07076b09c41dac5a7076916b682c85ab866e427a2c4cbcd0b13096c2c4c01b06850a6614c85888b4f396c2d3c7851cb112167fb8485861e121625084848a9b15347bf455d8a8e030a1b5c36b17c915364558f7c86d70dac2a6c395038902665f2809997c6026604c854c84df1574137c26f1799121682d84848b4738a42d1c4dd1c4d167e5eb859f8b3e06d22d0ce5b0b4339642d0c7850b4306a45ec459f85aa167e3f084e68b3b1cec2cec73d0b3b0fa4170459ba14e166e19784a48b3329ec2cccaff0391165e7bf859791523df22cac7d9103114965f185258bae149212ec1d104bb09742cad05b0b2b12942cac48b0b2b0cdc2cad09d0b2b41642cacb810b2b410c151410d83c2043658b84da82130424086c10d09e9164e0c285938fd220522c8cbe30b23175c2c8c7b30b23039c200458b8b1604822c7cbe50b1f0cc42c7c399018516365ec858d8fb20b1a2c5c37b07e114c64a185308a9b0dac0e24413887e104e20984908a4f124c293c4910a4f10fc19342e985d21242292c8e908010bf617e852592962f9225bc441096d142e4a4850b92860f5a283cbe50a0f0e541e342cb85fa0b2e49e83d684bb0974165c54d05950fee2a683fb84ba1492152c54d054b097429341dd84ba07762a6850683a30974152416b82d607460e881dc852f074414bc16b07f50a3e0b5828f83a20a5a11bc1d1051d009e0138236814b0744052442b83a2142a1abc1d106ad0d660e88358844f0744113428583a20a1214dc1d1053705ac215422d82d608b210cc1d1043102a6054829a8973074425c41e582d607960e881e4861f0974187433b8a9a0cea1fec16b07f912162a68484866f153419b44a184ba1282151c25d05450e460e8839182d60e42111c1d1044705ac111426383a2098e0b582628b1305ac70d458782d6387201ec03d1c7510b61bf842d885a0e122c2c4e70b0b20bc27a4385870a16161c08b688aaf078440a4555845e15564278bee88e3004c5f84379926e0de649d849085270bec149430380ee) (ReplayFast.packedGroup 6 0x182c0b8c1710c4f007c313cbdb03bd05c65ea8171956605c603c8171881e05c65b881718fd605c61b681708c17182c313c61b0c4f0284313c6270c530e04314c3a7028d189e3058627828a189e30d86278142189e2f986278a6a189e1d381468c172fac305cbe50c17182c0ef461f9efe187e4578f7c8c2f3f0c30b460b8dfa2f6a302c1670c0b05a40d94335866a18122f9c40f0be72abc5b6414597d605160a285f397b6077a2e3cbef0b8f0dec2e3c5c707fd12266d284898122182a1cfcbcd073f016c1cf414597d605165db81458c3e051630d8145814205160a2848983be122631384898dfa12265ea84898fa612261268489856a1226423848989122f620a2c14503bd0b2e03c81be828b18540a2c625028b188c0a2caaf028b187c0a2c621028b2f340a2c61b028b02840a2c627028b0514165c07905970ebc165cbd505971ccc165c7e505971fac165c5d705971f4c165c5f305970e14165c1db059706c4165c24d05970ad4165c31105970474165c1ab0597209c165c2d505972f64165cb1b05971804165c5c905970cf4165c16105970664165c2cb15f9051655781458c2a051631281458c46051631381458c3e051630d81458142051609e8145874e0516090814586f60516300814597b2051611e8145836205160eb814587fe05160a286298fa62f520a2c05f0289189e5ea86278fa6189e427824c8c472f9437e461f8afa187e5f286fc89132fbc244cbe509130e04244c11d09130364244c6010913172c244c49f09131224294460197de180606c86008b8f0f942e3458b8b160e9a30ec2d505d917e67c885f988de0a922b7c56f17b117460a684e6890b2f34242c275090b05a401642a58bfa0a967c882a59f1a0a967d582a59f820a9624082a580020a9624282a5854a17467fa85d18bce17e22b5c2fb0ad715ac2e846199f0e185e7d0830e8c2715942f6430f8bfa0c3a03fc47700fd184617c8bd48b6702a42d9c5590b67070c2d9c0f90b6717f42d9ce350b6739342d9ce670b6710542d9cebb0b673b4c2d9c44f0b6710ac2d9c35b0b670a642d9ce310b6739242d9ce630b6710442d9ceb70b673b3c2d9c4450b670a742d9c1e90b673dcc2d9cbd90b673c1c2d9c0910b6711942d9c0a50b67079c2d9c2250b673dbc2d9c3fd0b673e342d9c4350b673e942d9c25f0b673f0c2d9c2710b6700042d9c28d0b6708ac2d9cfa1061f3efc2d942a997b20aa606c83b284df02a4137c02704df00f4137c1c304df03e4137c5fd04df39ac137c41f04df3afc137ced704df0d8c137c46b04df118c137ce4104df38dc137ce4d04df399c137c41504df3aec137ced304df1164137c46904df11b4137cf7504df12c4137c22d04df3924137ce6304df1044137ceb704df3b3c137c45104df119c137c1e904df3dcc137cf9104df3ea4137c17f04df1194137c1e704df3dbc137cf8d04df3e94137cfc304df0004137c26704df3e1c137c35504df3e84154417f838605fa133c0a904cf00f4133c02704cf17f4133c0f904cf070c133c4a704cf39ac133c41f04cf3afc133ced704cf11ac133c46304cf12bc133ce4104cf38dc133ce4d04cf399c133c41504cf3aec133ced304cf1164133c46904cf11b4133cf7504cf3e3c133cfa904cf120c133c22d04cf3924133ce6304cf1044133ceb704cf3b3c133c45104cf119c133c1e904cf3dcc133cf8b04cf3e94133cfc304cf1204133c48504cf3fd4133c47b04cf3efc133cfa104cf3e1c133cf6f04cf079c133c46502ff11140bfc43b02ff3b7c0bfc25f02ff05fc133c3fd0869009e01e80279ce6009a01ec0a9007b00f4133ce3504cf0c3c133c4071c81070e0e18bd681f303e4133cbe104cf09bc133c26717c505de3b3817780ae05da054c0a90ab304f46f3426d8bfa09b65eb826d838609b6763826d9cc609b6134826d9d7609b6769826d889e09b6233826d83d209b67b9826d854a09b67b7826d83ce09b6232826d886a09b6222826d84ca1562133c26704db09b45e6460f9f4a183e7c3860f9f86183e7d0860f80021732306c59b0a11106e5f2841b88361836172860d86021836260860d8a7a030a304c61b0c130284304c3a70c1318242e0428b97ae0a2e38e828a803b096c00ec01d0685182e34c8bd88c131dec5ea460781b2181e1f88607857a181625584c08c0739cc20a45639f22158e7d485639f56158e7cb85638ac63e2a2bbcbcf0aef0f8c2bb45ad894216b615185ada0b616b2300c0e10c030f94300c1af0b8f12ac15d42a99f7a0aa67dc82a985560aa615485c68bff10dc2ffc43d036517f67f785fd85b63fb20a6c14d17a917ee5b785fb994a2dc22fccf870bf311ec2fccfa71f7917de5dc8b688b0714d42c1c6c1023d11ce5ec84739e0a11ce2d3847281472f64051c2f10147028c2b945158a2a160a2fac3b909a511c65e68471806e11c6012847088432f64210c84708431f64210c129084306ac27b43d1806e0f46601802e82932c94195403b97ca00ee08e803b8076052603283d08147052427b409386021082028c0a300a3024c02842fd97ca0bf62b082fd87320f1a15bc2b717ad093e17e824f927a093e49b824e8bd314d42f4c37f0bd30e042f4cbe305fd15562f4817284a309442aac3b10aab1554126430589ae2f8204fc625013d04c60688131826a04c216dc2db0609)) (q (ReplayFast.packedGroup 6 0x1b66c4806d9ae201b67e4806d9cb201b61eb806d878e01b62cb806d814a01b6862806d85ea01b6164806d875601b6112806d8a1201b6121806d848201b60ed806d847601b603683f79d8e0fde84d83f784ce12921e8cabf17a90bb62be8bea850f16145b5424f8c720a9210ec4891b45079621a825e82f72fac0bdc17b03cb2f6c0ef417b97ca1bf20acc3d11799055e55f8bd4828b2fac0a2c57f17b5048e592847281470514051c12301470a1c051c21f01472f6c051cbd90147211c051c12301470874051c14501470a1c051cbdb01470fdc051cbb101472fbc051c56101472fac051cbd501472acc051c7d30147087c051cbd901470e04051c13d01471994051c66301471984051c6550147093c051c0a302af0c340abc7eb02af13d40abc17b02af16540abc59302af07340abc18302af0bc40abc15702b305640f2c37503cb108c0f2417b83b62faa051c1450147048c051c28701472f6c051c3f701472fac051c21d01470e04051cbd501471f4c051c13d0147093c051c65501471984051c66301472ec4051cbef01471584051cbbb0147087c051cbd901471884051cbcd0147186c051c62501471854051c0a101471064051c59501471f64051c2ed01471744051c81501471ccc051c1830147028c0bdc59f02f706c40bdc53902f710840bdc1d702f704b40bdc07902f7047c0bdc42502f703140bdc17b094f127c253c32d094f0a0425e441997d6076a1fbc14507ef048c1fbcbd507ef0a1c1fbcbdb07ef1f4c1fbc21f07ef0c545ec43af858e0ebe09f83af87ee0ebe03b83af86fe047a1c8cb2f072326cc5b5412397d6048e09181de86db07841b6cb1b102907fe20c861c82470874091c14702472f6c091cbb70247048c0ffcbd903ff2f540ffc7d3062907961a384c082472f6c091cbb702472abc091c21d02470514091c61b02470284091cbd502471f4c091c24d0247048c0f2c82903cb20b40f2c1910b6d048e0a28123955e048e5ed8123976e048e5ea81238fa6048e10e81238bfa048e37381238dfa048e32a81238cc6048e2e981238c36048e31281238c2a048e05081239e0e048e0f281238fca048e3f581238e66048e1c281238bf6048e2eb81238b6e048e20781238356048e0d8812384b2048e16a8123968e048e14481239636048e0ff81239026048e0c481238332048e0b0812389b6048e57e81238746048e0918a0483ff076c5f541e59e7a07960a281e59d8e079673981e58c3607966df81e58122079625c81e586b6079614c81e5815207965ed81e5976e07965ea81e58fa6079632a81e59ae2079633281e59b12079605281e5844a079611681e59c9e079631a81e5883e079631881e59dae079601381e588d6079623181e5955e079661881e58cc2079686a81e5869207962e981e58256079686281e58a12079610e81e58bfa07965f581e58ace079637e81e5a0aa079637381e58df2079633181e5849a079619981e58b9e079631081e5979a079631281e58c2a079605081e5875e07961b681e589ea07961ef81e58b06079608781e586fe079621681e5832207962f981e59f92079657f81e5835607962e381e58b12079614781e59c96079673481e58c06079631981e59da6079622c81e588d2079623681e58c5a079630581e59dbe07962d181e5889e079614d81e588ce079620881e583d2079631d81e58c5e079676781e59f22079622281e588de079623281e583ce079631c81e59f1a07967d581e58722079624181e584be079613881e5851a079625381e5845607967d381e58ab207967e181e59f7e07962d881e58902079631581e58c52079625081e58c7e079682d81e59f66079629581e580e607960ff81e591f6079647f81e5836207962f081e5a0b2079622481e58546079631b81e588f2079603f81e59f32079645381e591be079653981e594fa079630881e59c8207921c8c5a307230a5c1c8c3910c833904320c2f90c8329d4311463f845618fe7d3863f8ab218fe7de863f8b6218fe7dc863f8c5618fe23c863f894218fe31b863fa0b618fe151863fa0b207fa311c2e10ee5182e0ed8bea8bfb2fbc2e9cbdb0ba72edc2e9cbd50ba71f4c2e9c84f0499173e5ed85cf976e173e42885cf849a173e3e98bd482f72f340bdc05502f70e7c0bdc17b0b9f00b42e7c27307c907fe0ff85cf865e16aa10ec623043b2f6c10e4145828a173e0ef8bea88e706c4239c1e104d905160a2847397b611ce2398bb68a9f04742a7c3510a9f0364288447397b611ce42884738a9e0932136cb17102905165f58145828a182a07cc0f904d9070e0e184728ab303e42e742998ab20a62253c5fd094f03e42e943b583860ed21fdc0f907f717f41fd41dd838607762fe81dc82d7070c0b5c55902d703e40b542978ab20a5a147c559051d0a6e2ac829a8433156410c42258ab20892005c0f90015079607c81e5838607962ac81e4889303e4224422b81f208aa1c8c5590721088e0e182238ab2088a231c0f908c5098e2ac82638386098a12fc1c304bd009e01384a78386129a1b1c1c306c7009c1b1463b83863ada31cc0f91edd18de2fe8ff2807b00f473540a9815238da31ac03d1cd918ce0e18eba8c63070c75f462f81f23dca316c0f91ee918ae2fe8ff48c5317f47fb4627815238d2305cbb70c172f6c0ef4171861a139a0a2c14502e3) (ReplayFast.packedGroup 6 0x9428b442197b2108662884218466108611a8421979a108603b842180f2108608e84218a6a10861b7842186f610861fb8421884211d61728475892611d65f0847585b611d617a8475877211d6217847585d611d62678475911611d60238475895611d61af8475801a06ba210cbcd08431134210c45b084314fc210c2eb0843011c210c517084302d4210c025084300c4210c0b1084302bc210c4c108430f2424b43f786ce0fde2e883f789260fde3ef83f787720fde10883f7899e0fde06483f7895218121b1cbd906c70cdc09e423d808e08f201ccf07007300f401cc41f007318c401cc3630073118401cc46300732f6401cc091007312e401cc35b00730a6401cc0a90073390401cce4d0073399c01cc415007318cc01cced90073115401cc469007311b401cc62d0073029401cc225007308b401cce490073398c01cc411007318ec01cced50073113c01cc467007307a401cc62f00733e4401cc46f00730ccc01cc36700733b1c01cc2e50073124c01ccbe100733e5c01cc2f50073158c01cc26f00732fc401cc5b300733df401cc0391c4d0f4629983d188ea0f821d2c45b074b0bd4249433782320cde070833781b20cde15e833781a20cde06e8337957e0cde1768337979a0cde1d383378b960cde25983378a6a0cde1ff833785b60cde1808337860e0cde17a833787720cde5b5833783ae0cde255833797c20cde207833783620cde2e38337899e0cde09c833784660cde264833797e20cde445833784aa0d9a0bec62502fb18540bec5fb02fb05f419bcb2f066f06c419bcbdb066f2f5419bc1db066f1f6419bc847066f0db40ff417d8bf605f6032817d8c2a05f6312817d82f605f6176817d8c3605f6050817d97b205f65ea817d957e05f6185817d85fe05f62f4817d8bae05f60d8817d83ae05f60be833787620cde09e8337866e0e9628e83a58a360e961d683a58cc60e9633083a58caa0e9639983a58e420e960d583a597c20e9619e83a5836a0e962ea83a5878e0e9645283a589760e961d183a582be136a0bec13d02fb18840becbcd02fb02840bec61502fb18940bec61b02fb028c0bec17b02fb2f6c0bec2ed02fb01940bec5fb02fb103c0becbd902fb05f41d2cbd5074b17a41d2c5d7074b2afc1d2c23b074b0e941e8c07707a33f241e8c1b107a3075c1e8c30b07a341541e8ce7307a30ab41e8c12b07a336fc1e8c09107a312e41e8c35b07a30a641e8cf0707a30ccc1e8cf3d07a343541e8c11d07a3146c1e8c3ad07a303441e8c0d907a32f841e8cf9707a30cf41e8c5cb07a3165c1e8c2f507a310241e8c3d107ef10641fbc225078701dc1e1cfc907870ab41e1c12b078743141e1c5090787166c1e1c3f707870c6c1e1c029078700ac1e1c27f0787145c1e1c0b5078716841e14419814a10660f18d8887ef128c1fbcec707ef09bc1fbce5b07ef39641fbc1a507ef130c06f43d189720f461ad83d185320f4679e83d1a1aa0f460fc83d19cb20f4633283d19b120f4686283d1814a0f4628483d1844a0f462cd83c39d8e099a1d2c3a7027908f628b823d804a00da10bc493042f0f0c269417d8bf605f6032817d8c2a05f6312817d82f605f65ed817d85da05f6310817d979a05f630d817d814205f65c8817d971e05f65c5817d964605f6592817d87d605f6126817d836205f6331817d8caa05f637e817d8dce05f60eb817d89b605f65ea817d957e05f617f817d8bd205f62a9817d874e05f628d817d875a05f603b817d97c205f619e817d914a05f61c1817d861205f616a817d80ce05f6279815d910e057607384cc80cb2fac032c06502bb2bfc0aec7eb02bb2f6c0aecbef02bb2eb40aec17b02bb18940aec61502bb02840aec21702bb0eac0aecb2702bb08f40aec24902bb21240aec13d02bb198c0aec66102bb1bf40aec19102bb06c40aec55302bb18240aec51b02bb0d940aec1b502bb2f840aecb1302bb05f40aec3a502bb057426b43ab883a0eae0bd83ab8c2a0eae31283ab97b60eae17683ab975a0eae18683ab8fd20eae5ec83ab842e0eae30d83ab81420eae12183ab86620eae19e83ab83b60eae42783ab87d60eae09183ab83220eb208cc1190241090e5ed824383a6090e2608243839a090e42782418caa205208ccc370231085e55f8bd480cb2fbc032cbdb00cb2eb4032c5fb00cb028c032c17b00cb0bb4032c6fd00cb0f44032c38500cb019410bc1db042f189410bc615042f2c9410bc1b1042f075c10bcb27042f2f6410bc40f042f2f6c10bcbad042f186c10bc0a1042f213c10bcb17042f078410bc3eb042f093410bc123042f198c10bc6e7042f0f7c10bc3ad042f146c10bc7e5042f1f7c10bcbd5042f0cf410bcbe1042f170410bc21704830f1c120c78904830b24120c38309b508ee30d823b814208ee165823b828e0e9a036c3df00db0474036c3ad00db0344036c33d00db16fc1754065a0aa019630d80659b7e01965f78065964e01965ec80658122019625c806586b6019614c80658c4a019630a8065964a01960d8806583ae0196783806597b601962018065855a019624a80659e7a019686a8065a14e01963108065979a0196050806590a201961f5806587be019608e8065875a019628d80658cca019632a806580ee019616580659ce60196070806580ca01b60fc806d867a01b65f0806d9f2e))) (q (q (ReplayFast.packedGroup 6 0xbba0fec1d703fb08340fec3ad03fb03440fec0d903fb07f4103c2070417082c141c1db05070cf4141c5cb050704bc141c2f505071f64141c84705070784141c5d105072054141c1cd05070b14141c4c105071134141c45d0507128c141c083050705cc141c03f02c90826051820982f608265ed82099e7a082630a82098c4a0826176820980ca08260be8209807208265ea8209957e08261c88209811608262d382099ce608260d8820983ae082686a8209855a08265d682098256082686282098a1208262cd82099772082682a82098666082630d82099b7e082631082098142082619b8209874e082678282098a6a08261bf820986f608261ff82099f9208260628209881208262c482099b4a0826142820986b208261ad8209844a082614c820984120a0e141836397c20d8e7cb83638b2e0d8e763826685072f34141c2e505070d9c1cf4209957e08265ed82098e4608263e4828681171894045c615011706c4045c5a701174354045c2ad01172eb4045c12b01174314045c5090117166c045cbb901174154045c3330117186c045cdbf01171884045cbcd01170284045cda301170464045c53b01170474045c07901170b2c045cfc9011714d4045cb6b01171024045cb2d01171064045c2250117022c104cf0504130824141c2e505070d1c141c30105071604141c41b05070154141c44d0507116c141c3670507030c141c0ad0507145c141c3a1016908267cb820997c2082630d82099b7e08266d18209897208261ad82098532082616582099ce6082631282098c2a08260d882098b2e08267638266817b0b9405ec347017b0c042ae408b906a022e416808b9072022e279808b85aa022e0ed836c8107037c041c4a9036501b6172806d868e01b61e8858080b3079c31c4039827a00e6051803997b600e60be8039807201665ea8059883a016655f80598762016630d80599b7e01665ec80598122016625c805986b6016614c80599e0e01660328059a1aa016630a80598c4a01660bd805985da01661568059975a01660958059a18a016628480598b3601665dc8059a0aa016619980599e7a01663108059979a01660508059866e016603c80598596016628680599ce601662788059829a01663f280598e6601660dc80599d8e0166118805980b201b61e6806d89ca01b65b5806d8a6a01b64d9806d823a01b628d806d836201b606c806d841201b65f0806d9f2e01b60eb806d8b2e01b615e806d835e01b672c806d80da020e102808384de020e02380838116020e11280838816020e01880839b12020e008808386860d5a02cc1b900b32afc02cc50d00b3053402ccbcd00b301dc02cc07900b32f6402ccbad00b32ee402cc0590107134c041c2c501071664041c39d01070e84041c1cd010712a4041c2eb0107011c041c083017b0c0405ecbe1017b0fdc05ec1e1017b2054436408397b2020e5e680838b96020e24d808381b2020e1f68083801a020e2b78083817a020e1af8083815e06ca02cc1b900b32afc02cc50d00b3053402ccbcd00b301dc02cc07900b32f6402cc47d00b3116c02cc5cb00b3163c02cc08300b3036402cc3ed00b30aa402cc05905070eb4141c56f05071de4141c43105071e24141c1cf05070184141c131050714d4141c32705070bac141cb6b050706ec141c04705070d7c141c28306c709d41b1c4e106c710bc1b1cbe106c704e41b1c92906c724e41b1c1b106c70db41b1c84d17e508c676382318e6608c63f28231957e08c630d82319b7e08c625c823186b608c614c8231a0aa08c631282318c2a08c6428823184620d8e33283638caa0d8e6c483639ae20d8e40a836390320d8e052836383060d8e11283638c220d8e16a836383560d8e5b583638a6a0d8e4d983638a360d8e0d8836397c20d8e7cb83638b2e09ba0fccc51099d00e630d8039814600e603280398c2a00e6312803982f600e65ed803985da00e60be8039975a00e65dc80399e7a00e63108039814200e65ea8039957e00e620e803986c600e616580399ce600e601c813c816306845f84025826a00965e68025889a009622d80258a7e00961758025808e009628b8025816a009601280b186be02c605881f9815e07e626081f9879e125a01ccbcd007301dc01cc07900732afc01ccdbf00732f6401cc091007312e401cc35b00730a6401ccf070073435401cc2ad007304ac01cd0c50073142401cc59b0073415401cc333007300e40fcc1f9078703f41e1c0e1078703441e1c0d90787146c1e1c51107870af41e1c5cb07872f841e1cf9707870bd41e1c409078710641e1c22507870fdc1e1c1b10787165c1e1c3c308430824210ce5908433b1c13743f793660fde5b583f7827210020fccbd903f32f340fcc11d03f314d40fccb6b03f3103c0fcc5c703f3084c0fcc3b303f30fdc0fcc06b03f301840fcc05903f304c40fcc1f9084317d424941f9979a07e603b81f980f207e622d81f988ba07e619381f985d607e602381f9806207e605781f9850607e624b803b85b610ba01ccbcd007301c401cc07500732f6401cd055007336fc01cc231007308d401cc23300733b7c01cc4090073108401cc0fd0073038401cc0d9007307e401cc511007300ec01cc2bd0073396401cc04700730f1c01cc5430073102c01cc4c10073362401cc08b007300e423ac35f08eb) (ReplayFast.packedGroup 6 0x153403fc07f019f0fc4067c2c7019f08340d8407f8b4e01fe01e807f883e01fe318807f9dae01fe22a807f8c4e01fe726807f9cce01fe20a807f8c6601fe769807f889e01fe14f807f88da01fe316807f9f1e01fe7d4807f9b7e01fe215807f86b601fe14c807f9c6201fe724807f9cc601fe208807f8c7601fe767807f888a01fe14e807f83d201fe317807f9f1601fe7d2807f9f8601fe240807f8c5201fe013807f854201fe231807f895e01fe241807f866601fe86a807f9b4601fe08e807f814a01fe29a807f879601fe1ff807f844a01fe82a807f8b1201fe1fe807f844601fe1da807f889201fe0f3807f8c7201fe7c3807f87f601fe2ac807f8b3601fe7df807f8b6201fe03f80cf8a12033e31580cf8c6e033e09580cf83a20922011c0a3004705ec011c62500472f6c011c2ed00470194011c03900470c34011c7e900472bfc011c03b00472f54011c62100473b1c011c7eb00473cf4011d0d50047186c011c0a1004704f4011c1190047055c011d0c5004736fc011c08b00470e9c011cf0500471024011c023019f1304067c1d3019f0734080402386f6008e1b780239ce6008e2d380238666008e1568023979a008e1988023868e008e1a680238796008e21280238792008e15e802381b6008e7cb80239b12008e82a80239b4a008e24980238b12008e067802380b6008e06b80238256008e215802388ba008e11b80238a12008e1ad80238b36008e14c8023820e008e137802386ce008e7be8023806e008e0258022820f0d1c083cbe1020f0d2c083c7c9020f17bc083c0ab020f29dc083c773020f062426b4101908e0406163855681fb13dc07ec4ef01fb103c117403b807200ee3f5803b861a00ee0bd803b80ca00ee176803b8c3600ee050803b97b200ee5ea803b957e00ee20e803b807603f628680fd811604f201dc03b027901d672d80758586396201dc0a30077019401dd0d5007700e401dd0c50077185401dc625007705ec01dcbdb00770bb401dc2ad00770eac01dc12b0077142401dc59b00772f5401dc41d00770e9401dcabf00772f6401dcec700772bfc01dc7e900771fac01dc30d0077188401dcbcd0077186c01dc0a1007739cc01dc08b007701e401dc075007701c401dc07700770b2c01dc5c1007703b401dc10700771f4401dc1010077038401dc0d10077036401dc0fd0077181c01dc2bd00770c6c01dc4c10077074c01dc029007700ac01dc27f00770a0401dc1cd0077145c01dc16d0077155401dc3270077172401dc493007726cc01d41019e7a04067838101804e04066df810197b204060488101897204061ad81018532040605481019c82040672681018c6a040620f81018c62040676b810188d604062318101979a04065ed810185da04061868101883a0406045810180ee04067e4810180f2040657f81018666040608e81018812040620c8101844a040611681019c92040673481018c06040631981019da6040622c810188d2040623681018c5a04060be8101839a040625681019dbe0406227810188ce04060f481018c5e04067c8810188de04061038101a0aa040614181018822040631d81019d9e0406222810188ca04060f381018c7204061528101810a0406295810183c204062e48101902a04060808295909a0a1e0da82878e9601ca141ce6305071014141ce5905070ff4141c78b0b45081e5ed86fc82fb3c1c0becbd902fb02440bec4b902fb0d6c0bec29902fb02a40bece4d02fb18d40bec41f02fb18c40beced702fb39a40bec60302fb18cc0beced302fb11640bec46902fb11b40bec62d02fb0dbc0bec53502fb009c0bec46b02fb118c0becfc902fb2afc0becaff02fb0c340bec4c102fb102c0bec1db02fb0d1c0bec3cb02fb0af40becd8902fb3b7c0becbe102fb3e5c0bed05502fb16240bec44f02fb10040bec4b102fb0a3c0bec46702fb06b40bec40502fb07a40bec5a302fb10440bec62f02fb0a5c0bec63b02fb158c0bec1dd02fb097c0bececf02fb120c0bec5b302fb14ac0bec27102fb10ec0bec2f902fb06c40bec29502fb0a340bec61f02fb079c0becf8b02fb18e41fd408b8232022e1d3808b81c2022e1bd8606807304f401cc6250073185401cc03901172f54045cabf01170e44045c1b101172f6c045c08b02fb0ec40bec17b02fb186c0bec62102fb02840bec17d040f081c141c07905071434141c53905071f94141c2d50507076c106c84706d9082e052820b844a09ba104cd6f0413192c6b84207957e081e1c882078362081e0eb82078762081e1d382078a6a081e1ff820780b6081e0fe8207806e064a0fec14d050d05f6312817d8c2a05f601c817d97aa05f655f817d872205f60d8817d811605f61d8817d82f605f630d817d814205f608c817d823a05f603c817d8a1a05f629a817d8a7205f6278817d8fca05f65b5817d85aa05f6413817d83b60db2045c08b0279034e05a851681171894045c615011700e4045cbd501172afc045c391011706c4045c0a301172f6c045c41d011705f4045cbad01172ee4045c065011705ec045c2ed01173cf4045c62101172f34045c61b01170284045c08b01a70824069c07501a703f4069c1fd01a7076c103406381a6018a103c1b1040f1f64103c847040f0db4103c20704172cb4105c2d505dd081e42382078fb2081e2b982078e66)) (q (ReplayFast.packedGroup 6 0xde4056c493015b172c056c0b9015b0c9c056c447015b0064056c44b015b00bc056c0c104ad0026204800986fe00267e480098a6a00265f78009866600260488009897200261ad80098532002673980099d8e00262be8009979a00262e8800986ce00260b3800989260026064800985b600261dc80099cb2002626780098fb60026254800989560026302800987fe002600480ad8b1202b61ac80ad844a02b613380ad8a9a02b62cb80ad836a02b60d880ad910e02b609c84c880d315f4034cbcd00d30b94034c05500d31134034c45300d30d9c034c48500d300dc034c0690a2d01b65f7806d97b201b6618806d97b601b620e806d957e01b62be806d8e4601b63e4806d89ce01b627a806d8fbe01b606d806d97c201b6172806d868e01b6180806d8b0201b605e806d80da02b612980ad87c202b626080ad8a8e02b605680df841e037e0d280de817b160405ec347017b2fbc05ecbd9017b30c405ec57d017b14d405ec10b017b2dac05ec0bd01cf106c073c40f01cf083c073c0ad0219036e5ed80db837e036e25a80db81b6039e5b580e78b0604f206dc5b501b713d406dc10301b706ac06dc2dd0c45035e30d80d79b7e035e5ec80d78122035e25c80d786b6035e14c80d78152035e01180d79d8e035e01380d79ce6035e78380d78146035e5ed80d797aa035e20e80d7957e035e79e80d782f6035e2be80d7855a035e86a80d78c42035e5e680d78c4a035e30a80d78bf6035e18580d78bd2035e2eb80d7881e035e82a80d78362035e10480d781ae036e5f080db9f2e036e2cb80db81b6039e72080e79c9a039e31a80e7883e039e31880e79dae039e23580e788c6039e25780e781e6039e03b80e78832039e7e480e7844a039e11680e79c92039e73480e78c06039e31980e79da6039e22c80e788d2039e23680e78c5a039e7c780e79f52039e24180e781fa039e073810186660406080814b8256052e0ed814b9dbe052e227814b88ce052e0f4814b8c5e052e7c5814b9f4a052e7e1814b829605460a881578506055e20881578c76055e7678157a18a055e22281578a12055e23281578b9a055e0f381579f42055e31c8f8682a318940a8c33302a33f240a8c61502a306c40a8c59702a341540a8ce7302a33b1c0a8cf3d02a343540a8ce5b02a3099c0a8c59b02a34314284414b855a052e095814b9ce6052e763814b800e052e399814b8b82052e862814b8a12052e2cd814b84de048e72c810d834a0322080c62102032f34080c077020301e4080c5d702031854080c3e302031894080c1b1020317ec080cabf02032c8c080cb8f02032e2c080cb9102030934080c6550203136c080c8a50203122c080c2d50203221c080c1c902031704080c8b9020103260f580c98192020a080c5fb02032afc080cbdb02032e3c080cb8b02031954080c6e70203136c080c8a502030e0c080c15d0915039e5ea80e7957e039e07980e781fa039e0bd80e78bd2039e31280e78c2a039e2eb80e78362039e18580e781ae039e5f080e787c6039e5f780e781ce04062458101914a0406589810183b604065f0810197b60406427810183c204063308101902204060b084d681cf1894073c61501cf2fbc073cbd501cf175c073c1b101cf05ec073cabf01cf17a4073c0f301cf008c073c10501cf0c2c073c0d701cf2f84073c3e301cf15f4073c73301cf221c073c1c901cf039c080c2db020322e4080c1c502030b2408640fd8e4203f62e080fd8206139a073c62101cf2f6c073cbcd01cf01dc073c07901cf2f84073cabf01cf0544073c14b01cf1ccc073c88701cf0c5c073c5c101cf1334073c0e701fb198407ec6e701fb0e0c25e40f397aa03ce05080f382f603ce2f480f397b203ce30d80f387be04f206dc61b01b7028406dc14701b70b2c1ef40d786fa051a045c3c9023d01fe052822480cb04bc032c2ef00cb1f64032c0f300cb08340da402397d6008e01181de807714d401dc385007732c45b54039975a00e64278039824600e62e2847280472fac011c41d004704f4011c065004700e4011c7e9004700ec011c02300ff033c03fcec700ff1fac03fc30d00ff028c03fc17b00ff2f6c03fc2ed00ff3cf403fd0d500ff186c03fcdbf00ff188403fc0a100ff2f5403fcabf00ff143403fc11900ff022c03fc07f074d033e5ed80cf839a033e25680cf908e090203fc37b00ff0dbc03fc40900ff0dfc03fcfc900ff3c1403fc5a700ff431403fcaff00ff0c3403fc33300ff0ab403fc4c100ff0cc403fc34700ff0d3403fc3cb00ff0edc03fc42500ff0af403fc0db00ff2f8403fcf9700ff362403fd05500ff369403fc58900ff04ac03fc42b00ff08dc03fc50900ff0d6c03fc59b00ff0a6403fc0fd00ff0bc403fc54d00ff065403fce7304cd008e09e802397b6008e051802382f6008e30a80238c4a008e176802380ca008e01c80238fd2008e57f80238076008e5ea8023804601fe3f5807f8c4201fe5e6807f82ae01fe03c807f8b8201fe178807f859601fe720807f80ee01fe7e4807f9ce601fe1b2807f9d8e01fe79e807f8c3601fe050807f80fe033e0e680cf895a033e42380cf902a195203fd0c500ff2bfc03fc30d00ff0ab403fc4c100ff102c03fc1db00ff0cc403fc33d00ff0d1c03fcd8900ff3b7c03fcbe100ff3e5c03fc40900ff211c03fc5a300ff) (ReplayFast.packedGroup 6 0xa64060c0a901833934060cec701833c1c060cbdb01832afc060c0b901834154060cf3d018314d4060c37f0183013c060c0bd01832dac060cfc901830894060ce5b01830be4060c40f018306ac060c259018308b4060c8a501832d1c060ce4901830a24060ce690183180c060c63301833b4c060c0c101cf3ecc073cfb101cf2394073c1e101cf2c6c073c4db01cf0e8c073ca0501e1032627380c9906213d2004cbd500132afc004c62500131854004c00901930e44064c61b01930284064c0c901cf1894073c61501cf06c4073cbdb01cf076c06bc0d701cf1ccc17740d780ca035e42380d78fb2161a064cbdb01932afc064c391019306c4064c0c901af01e406bc1db01af0bbc06bc7d901af1ccc06bc20d01af019406bc1ff01af14e443940c997b6032655f80c9872203260d880c980da03261ef813c817326fc2fb406d8a6a01b603680b996d602e639980b9906a139a036c53500db2dac036cb2d00db076c0324009814600265ed800997aa002620e8009957e002679e800982f600262be8009855a00260118009a1aa002630d80099b7e00263108009979a002631280098c2a00265ec80099e0e002604880098972002676380099ce600261ad80098532002606b8009975a00265dc800997de00260958009a0aa002686280098666002628480098b360026004806d80f201b603b806d822601b6082806d859601b61be806d97c201b67cb806d87ee01b60d8806d87c601b6104806d8b2e01b620c806d844a01b6137806d9cb201b605c806d83d601b60f9806d800e01b617c806d914a01b60f0806d963601b626d806d874601b6065806d898e1342004cbdb0013035c004cbad00132fbc004cbb900132f54004c023001305ec004c0a300131884004c0a1001301b4004c06900132f84004c0a100131884004c0a3001305ec004cbdb0013035c004cbad00132fbc004c61500131894004c02300132f54004cbb9001301b4004c06900133e5c004d0d5001315f4004c2ad001304ac004d0c500131424004c59b00131074004c3a500130ccc004d0550013186c004cdbf00132f64004c091001312e4004c35b00130a64004ce7300133b1c004cf0700132afc004cf3d00130024064c3df019304ec064c141019304d4064cd890193039c064c0b9019302c4064c1b1019326cc064cb6b019303cc064c0c901fb089407ec409014903267e480c98272032676380c98152032672080c99c9a032673380c9882a032631980c99da603264d980c98b36032655f80c984de032606480fd9efe03f639980fd910e03f60e480fd91721322079c57d01e70e94079cbcd01e70a4c079c2fb01e70b3c079c61301e7124c079c16701e71174079c04101e7005401740b99cb202e60f980b881cf01a4073cf9701cf12e4073c35b01cf0a64073c0a901cf3904073ce4d01cf166c073c33301cf3b1c073cabf01cf2f34073c00701cf05a4073c04101cf02bc073ce6701cf1054073c63301cf3b4c073c0b101cf06c4073c9b301cf2dac073c0db01cf3f24073c0c901cf0894073c4090149037e13f831a81b715f406dc2fb082502c625c80b186b602c614c80b1841202c62cb820a815f396c057ce59015f069c0584041847a2f32004c0a100131884004c0a3001305ec004cbdb0013035c004cbad00132fbc004c61500131894004c02300132f54004cbb9001301b4004c06900133e5c004c61b001336fc004cbd900130244004c4b900130d6c004c299001302a4004ce4100133934004d0d5001315f4004c2ad001304ac004d0c500131424004c59b00131074004c3a500130ccc004d055001339cc004cec700133c1c004cabf00133cf4004cbcd001314d4004c37f00132dac004cfc900131024004c0090083001c020c1690083013c020c225008308b4020ce49008339a4020c603008318cc020ced300830324020c1b100830f8c020c1d70083165c020c0bd00830ffc020c0c10083396c020ce5900830be4020c1eb00830684020c77900832294020c041015f222c057c0af01b70de406dc4c501b710bc06dc4bd01b7076c06dc15f01b7058406dc5dd01b7195c06dc5a501b7204406dc84d00e501065e68041805a0106017804180960106029804182620102064cec7019314ac064cb2b01930304064c54d01930b54064c1b501931f6c27340c1804e030605480c19c82030672680c18c6a030620f80c18c62030676b80c188d6030623180c188b2030623480c188da030631680c18962030628280c1845a030672480c18b36030613380c19f1e030672d80c19f5203067e080c18902030611f80c188f603067de80c19f4a03067c580c18c5e03060f480c188ce030622880c19d9e030614180ad882218ea027c0a5009f078c6c44009957e002629a800996d60026207800986f60026204800986fe00267e48009821600265f7800980d200267cb80098666002682a80098122002625c800986b6002614c80099ce6002676380098afa00265e680098012013e056804f8172013e05e804f8362013e09c804f9656013e264804f910e013e445804f805a013e02780c19b12030605280c1844a030613380c18a9a030616a80c1836a03063ed84e6817b12e405ec35b017b0a6405ec1d7017b165c05ec3ff017b09bc05ec589017b0d6411240b997de02e60918e5a815b2f34056c2db015b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d4041c41f010718c4041ced701071164041c469010711b4041c62d01074354041d0c501070ab4041cbd501072f6c041c039010704ac041c50901071bf4041c02701073904041c4b901070d6c041c299010702a4041ce4d010718d4041c41f010718c4041ced7010711ac041c46301073e44041c46f01070824041c06901073624041c0a501070894041c22d01073924041c59b01070ccc041d05501070194041cbe101073e5c041c5970107158c041c0b101073e2c041ce5b0107013c041c283010718e4041c4110107079c041c63b071101b60ed8bea80d3078c5f5406597d601962be8065868e01960348065820a106a027cbe1009f3e5c027c5970c1d001e5f58007800e077a01dcda5007703146d14007800e2f52004cfa50c31001e0048007832a001e004800797b6001e55f80078172001e011800782f6001e31280078c2a001e003803b872200ee0d8803b8076013e5ed804f83b6035a01dc6250077185401dc1b100772f6c01dc25d00772fbc01dc1b900770ec401dc57d0077188401dcbcd0077186c01dc0a1007707b401dcc31007707bc01dc1f50077032401dc06d00771f9401dc7330077033c01dc2c50077134401dc47d0077116c01dc3a100770e5401dc13d00770f7c01dc5b700770f5c01dc5cb00770bac01dc78300770cf401dc00d0077019401dc0b70129001e00480078762001e5ed8007957e001e05c800782f6001e30d80078c4a001e30a80078142001e5ec8007800e00ee5f7803b975a00ee01d804f8bf6013e2eb804f856a013e126804f9646013e0d8804f8cc6013e32a804f87be013e1be804f9712013e5c6804f8a1a013e5f0804f89b6013e45282d4800f028c003c17b000f15f4003c2ad000f0024003c3b1000f0304003c12b000f2f6c003cabf000f02e4003d055000f008c003ce73000f3cf4003d0d5000f186c003cdbf000f1884003cbcd000f0284003d0c5000f02f4003c509000f14ac003c9b3000f166c003cb6b000f04e4003c007009f013c041c079010701dc041c10501071004041c37d17c1013e5ec804f87be04f2003c333000f3c1c003cbd9000f3b1c003c027000f3904003c091000f12e4003c35b000f0a64003c0a9000f3934003c635000f107c003c631000f3b5c003c46b000f118c003c57d000f0dfc003cfc9000f1024003c04f000f0894003c22d000f3924003ce69000f180c003c633000f3b4c003c459000f11a4003c46d000f18b4003c0f1000f020c003c00701cd03c672080f19cc603c620880f18c7603c676780f188a203c60bf80f188ce03c623280f183d203c60f380f18c5e03c631c85f881cf0ccc073ce4101cf396c073c1db01cf3b7c073c28301cf113c073c41101cf119c073c63b01cf07a4073cecf01cf18bc073c44501cf3e44073c46501cf11bc073c1e7049d03065ed80c1975a03062fd80c19722093205ec625017b185405ec1b1017b431405ec17b017b0ccc05ec023017b2f6405ecec7017b024405ecf07017b2f6c05ecabf017b02e405ec009017b39cc05ec0a3017b0ec405ecf3d017b15f405ec2ad017b435405ec61b017b188405ec0a1017b04ac05ec509017b166c05ec0bd018301e4060c11301830414060c50d018313c4060c37d01831ccc060c23101832f84060c3e301830df4060cbe101833e5c060c333018336fc060d055018339cc060c0c101cf02c4073c1e31b1103061be80c197c203062be80c19cb2030617c80c183e6030645280c183c2030658d80c189b603061d180c1838a030623e84d2817b435405ed0c5017b15f405ec2ad017b04ac05ec509017b166c05ec1b1017b082405ec1d7017b3cf405ecbd9017b36fc05ecbdb017b2afc05ec0b9017b2f3405ec0bd01830d1c060c30101830154060c48501830304073c3df0279020e72c808383e6020a060cf0701832f64060cec7018339cc060ce4101830244060c4b901830d6c060c299018302a4060ce4d018318d4060c41f018318c4060ced7018315f4060c1db01833b7c060c455018311a4060c46d018318b4060c3330183009c060c46b0183118c060c1c1018306e4060d055018314d4060c10b01830dfc060c3ff0183013c060cb6b0183030c060cfc901830894060c40f01830e84060c39d018308b4060ce49018339a4060c603018318cc060ced30183113c060c467018307a4060c62f01833e44060c46f0183020c060ce6301831044060c63b01833b3c060c17f01831194060c1e7018318e4060cf8d01833eac060c48301830304073ce2701cf0ff4073c43501cf097c073c27101cf0a34073c3fb01cf08ac073c5e701cf3e9c30b40c1830e11c2041ce5b01073964041c5a1010502f686a80bda18a02f62be80bd855a02f609580bd8a1202f62cd80bd836202f610480bd97b202f65ed80bd957e02f605c80bda0aa02f673980bd9e7a02f66df80bd97c202f67cb80bd818202f605e80e787be04f205ec333017b2f6405ecec7017b024405ecf07017b15f405ec535017b02f4073cb6b01cf396c073ce5901cf1684073c40f010707ac041c1a5010503060d880c197c203061f180c19f2e03066df80c197b2030673980c1800e030606080e787be04f2060c59701834354060d0c5018315f4060c2ad018304ac060c5090183166c060c20901830ccc060ce4101832f64060c091018312e4060c35b0183) (ReplayFast.packedGroup 6 0x194041cf0501070b1c041c5730107161c041c4690107368c041c1d90107168c041c46d01070294041ce31010718b4041c22501073924041c3fd0107398c041c435010709a4041c265010718cc041c63b01073b4c041cecf0107113c041c4450107119c041c465010707a4041c1e7010718bc041c63901073e44041c46f01070a94041cfc9010715ac041c07701071814041c515010739cc041cbe101073e5c041c54d04dd019679e80659c8201966df8065881201965f580658afa019620e806580d201966c48065885601961ad80658532019605480659c9a019631a80658b4e0196733806584d6019631880659dae0196013806588aa0196150806588c601965ed8065908e019605080658122019605280659ce601961128065882a019611680658c66019672480659da601967318065889e01962088065853e019631d806588da019676780658c5a01962228065853a01960f480658c5e01967c8806588de019603280838a1a020e067808381061302032ce7300cb30c4032c59b00cb14ac032d05500cb3904032c33300cb2fac032c06501630054058cbe101633e5c058cfc901631494058c5630163120c058c2a501633f04058c63901631204058c1e7016308fc058c3b5016311ec058c3fd01633ef4058ce290163168c058cfa501630424058c78301630d94058cf8b01632114058c5dd01631a3407b409597d602562be8095883a025603680959c8202566df809588120256186809580d202566c48095885602561ad80958532025605480959c9a025631a809597b6025642380959dbe025619980959e7a025615680959d8e02560138095a18a025657f8095824a02560eb8095825e02563238095841a025640a8095816202560e68095962e025609680959cce02562608095825602567bf809584d6025619e8095868e025628480958c62025601d80959f2e02562cd80959dae0256052809588aa0256112809585420256116809588c602567248095895e025604a8bd48163396c058c3291cb102565f58095868e02567cb8095867a02565ed8095908e025679e80959d8e025657f8095957e02562d3809585e2025673180958b82025613480958c6602567698095889e025614f809588da0256316809581060256782809589d202562c3809589ee02565a480958b4602560da8095818a025618a809587d602562ed809587fa02563a280958e8602563e88095823e025682a80958dce0256039809586fe02567e480f8810707b4041cc31010707d4041c4d101070edc041c3bf085100be204802f9dbe00be5f5802f8afa00be034802f9b1200be720802f9e7a00be5ed802f855a00be013802fa18a00be86a802f9b7e00be5ec802f9e0e00be048802f986200be25c802f97aa00be739802f86b600be55f802f853200be054802f9c9a00be31a802f883e00be318802f9dae00be235802f88c600be01c802f825600be284802f8b3600be041802f88aa00be0d8802f814a00be234802f8a5600be112802f88da00be116802f8c5a00be724802f9cd200be301802f8c6600be769802f889e00be233802f83d200be317802f9f2200be237802f805e02561d880958a1a025627a80958506025620880958c7602567678095888a0256232809583ce025631c8095812a02c682a86fc812b0ccc04ac2a5012b3f2404ac37f012b10a409e400997c200267cb800981ee0022017cf3d005f009c017ce73005f3904017cdbf005f0244017c4b9005f0d6c017c299005f02a4017ce4d005f18d4017c41f005f18c4017ced7005f11ac017c463005f1154017c469005f11b4017c62d005f39a4017c603005f18cc017ced3005f113c017c467005f07a4017c62f005f3e44017c46f005f14ac017cbd5005f30c4017cbeb005f2f6c017c015005f3f24017c6fd005f0ccc017d055005f0194017cbe1005f3e5c0ee40158afa005620e8015874a00565e680158526005603b801586fe005617d80158a4e0056167801588520056249801582ce0056017801584aa00560a08015826a005622e801481074354041d0c501072fac041c57d01070ab4041cbd901072f54041cbdb010700e4041c12b01071424041cf3d01073c1c041c027010739cc041ce4101070244041c4b901070d6c041c299010702a4041ce4d010718d4041c41f010718c4041ced7010711ac041c46301072afc041cedf010701a4041cd8901070494041c20901070294041c225010708b4041ce49010739a4041c603010718cc041ced301071164041c469010711b4041c62d01070784041c44f0107119c041c1e9010718bc041cf91010711bc041c083012b0ec404ac50d012b13d404ac0ed012b0a0c04ac5dd012b104404ac63b012b3b3c04ac445012b119404ac1e7012b18e404ac0950163415437e40959f2202567c680959f5602561d880958b3602565f58095883a025619980958afa02560278095868e02562608095831a02560e680958a2a025640a8095902602567e480959096025642680958a3e02561528095810a0a1a041cf3d01073c1c041cbd901073904041c091010712e4041c35b01070a64041c0a901073934041c20901072fac041c57d010701a4041cd8901070294041c225010708b4041ce49010739a4041c603010718cc041ced301073b7c041c44f0107119c041c1e9010718bc041ce730107)) (q (ReplayFast.packedGroup 6 0x2f605c813c804b00e4012cabf004b001c012cbdb004b0284012c025017b0b2c1f340258fd200963f280258072009600380258146009631080258c3600960508025804a02f63ec8bd8804b2fac012c7df004b2afc012c2ef004b009405ec0bd0183157c060c3a501830e04060c4d9018314a4060c437018310f4060cbcd018302e4060c021018303bc060c5c101830844060c1a5018317fc060c117018312a4060c3cf098100865e680218abe00861c0802189b200862948021887a008621b80218172008609a80218282008608c802181c2008606c802181ba00863038021857a008607d8021865a00862608021895200862ff80218c0a00860cd80218082008601080c1833a059205cc38101730e9c05cc11d01730d4405cc0d10173036405cc607017302d405cc2bd017302e41964025893a0096287802589b200961c080258abe009605e8025979a00961d280258932009624b8025889a009622e802586ce00961938025860e009601280c1874e030608e80c18b82030606880c1807e03060d280c1816a0592012cbcd004b0d9c012c45d004b0e94012c135004b0104012c0ef004b1704012c0250add02f65ed80bd8a1a0f9a05cc02b017300a40cd40418232010602080b981ba2fc205bc4790c6d01960eb8065829206c201cc00700732f6c01cc21f00732f6401cc03900cb1fa4032cb5500cb2bfc032c06d00cb01a4032c84700cb15cc032c66300cb1984032c65500cb01942c94039800e00e610f8039807202de05880b783b62faa058cbdb0163139c058c73301632f64058c8470163161c058c2d501631954045c81500cb060c2ca4039800e00e610f80398fb22f62003c00700732fac0ef4007800e2f5200acbdb002b2eb400acbd9002b212400ac24d002b0ec400ac13d002b0dcc00acbeb002b15f400ac61b002b028400ac243002b0cc400ac33d002b109400ac08b016d001e0038015802a00e65ed803997de00e63f480398c4a00e630a8039807201965f581da805f2c942e24015802a2f52011c60d025500560368015805e00565ed8015800e005657f80158fd2005600a802397b2008e42380238b0e008e17080238caa165200ac0a3002b435400ac007002b431400ac17b002b2fac00ac57d002b0ab400ac615002b189400ac06d002b2f6c00ac7e9002b00e400ac12b002b142400ac59b002b00bc00ac7c9002b13f400ad055002b2afc00ac2cb002b107400ac407002b102400acedf002b3cf400acec7002b2bfc00ac7eb002b0c3400ac023002b186c00ac621002b028400ac4f5002b019400ac52b002b02c400acf07002b39cc00ac627002b36fc00ac091002b12e400ac35b002b0a6400ace31002b393c00ac635002b107c00ac631002b3b5c00ac027002b115400ac2a1002b118c00acc31002b0ccc00acbeb002b15f400acbcd002b01a400acd89002b029400ac225002b0ff400ace4b002b39a400ac603002b18cc00aced3002b113c00ac29f002b11b400ac62d002b005405ccfc90173119c05cc1e9017318bc05ccf91017311bc05cc2a5017318e405cc1e70173119405cc44501733b3c05cc63b0173104405cce6301730a6c05cce5901730d0c05cc25b0173162405cc1eb017307cc05cc1a70173068405cc0110173171c05cc4290173065405cc141017304d405cc3a517e102c65ed80b197d602c608380b1819e1302055c467015702540ee401597d600560ca801480cb001c032cec700cb008c032ce7300cb00bc032c06d00cb186c032cbdb00cb2afc032c1bf00cb1f24032c7eb00cb30c4032c0a300cb4354032d0c500cb05ec032cbeb00cb15f4032c2ad00cb1854032c62500cb1fa4032c03900cb04ac032c50900cb166c032c4fd00cb0b2c032c41d00cb2bfc032c30d00cb06c4032c0ab00cb3c1c032d05500cb0ccc032cbeb00cb15f4032c06900cb0194058c34701631304058c19501630b94058c5810163106c058cc3704a5019679e8065880e019631380659b7e01960488065897201961ad80658532019671880659c9e019631a8065883e019631880659dae019601380659dbe019622a8065854201962318065881201966c48065814a0196112806587fa019672580659cd2019630180658c6601967698065889e019614f806588da0196316806588ce01960f480658c5e01967c8806588de01960d880658bba01965f080659f2e01961f180658162019603280b99f9202e60ee80b99f6602e62ce80b991f602e647f80b98b9202e609685ea8157083405540b797b202de5d680b7964e02de1b980b787d602de0c885ba81632f6c373409583d218ba032c37f00cb10a409e402f82f600be051802f800e00be763802f95fe00be3f4802f8fd600be186802f804600be86a802f8c3600be310802f8c4a00be30a802f814200be036802f805e01962ed8065812a01960d8806580ca2f52045c08b05d1020e3a78e2680cb0284032c02f00cb2cbc032c9b300cb14ac032d05500cb3904032cdbf00cb1024032cbeb00cb15f4032c06900cb3624032c42b00cb0d6c032c29900cb02a4032ce4d00cb18d4032cbdb00cb211c032cedf00cb0ccc032cf3d00cb0ab4032c02700cb4314032d0d500cb2f34032cabf00cb169c032c03900cb399c032c12b00cb09ac032c50900cb18c4032c59b00cb3b5c032c45500cb0a84032c46300cb) (ReplayFast.packedGroup 6 0x2fbc027cbad064900565ed8015883a00563e4801589fa00565f280158866005639180158afa005617d801585d2005627a80158f060056160801581ca005621c801580e2005606d801586fe00565e6801580ee00562f68015827a005628d8015823e00562e5801597c2005602f801580b6005616e80158ee60056027801582e60592008cbdb00231074008d0c500231884008cbcd0023001c008cbe3002301dc008c61b00230284008c011002b2eb400acb27002b04f400ac6fd002b2f9400ac37f002b0bec00ac57d002b10cc00ac3df002b0ba400ac3c5002b1f6400a4011a1aa00465f780118aca004615680118256004628480118b36004600880b18bb62f92008c56500232f6c008c41d0023169c008cf3d00231884008cbcd0023001c008cbe3002301dc008c61b00230284008c37f0023036c008c2fb0023170c008c5ed0023076c008ce730023059c008c4090023176c008c84700231f64008d05500230044058c13d01631954058c4b30163047c058c5cb01631654058c4250163017c058c05b016305cc058c4f701631e140b2401183b6004676f80118aca004624980118666004672080119b7e0046048801187be004609d80118282004609a80119b12004676380108147028c058cbdb01632f9437e40a397b2028e31080a3979a028e00380a397c6028e03b80a38c36028e05080a386fe028e1ef813c80e317bc10a406597b2019603880ba802300f4008c42b00230d6c008c299002302a4008ce4d0023399c008c26b002318c4008ced70023009c008c45500230a84008c46300230294008c225002308b4008ce490023398c008c269002318cc008ced30023113c008c29f002311b4008c62d00231044008c63b00233b3c008c17f00230a74008c1e9002318bc008cf91002311bc008c45d0023116c008c44d00230044032c4fb00cb0a3c032c22300cb0ed4032c1e700cb18e4032cf8d00c901c60e781ae800f2fac003c1df000d01ae0f3806b8c7201ae7c6804080732f6401cc3f1007101967d58040809f063c027c167022d005e22d801785ea126a008cbcd00230d0c008c25b0023004400bc01717e1010611580419f4e01062ac80419f86010200ec01d179900fe5e6803f897200fe142803f9b4a00fe6d1803f84b600fe06a803e80432f84010c5630043429c010c32f00431294010cf8d00430a94010c04f00410106000830e807302ec01cc06b042500ae6d1802b807600ae2448522804b12240d840218a5606c2003c025000f2f6c003c00700432f9437e400797aa001e5f5800797b6001e003802187020086010802b97de00ae5d6802b807200ae55f802b847600ae2ba802b8c3600ae312802b8c2a00ae050802b80560106020806597b201965938065803e01962948065861a01961958065836201960ed80d6808315d4020c38100832f6c020cbad008304f4020c01f008314a4020c30d0083127c020c065075900ae01c802b800e00ae1c0802b97b600ae010802b97de00ae310802b979a00ae30d802b8c4a00ae30a802b814200ae0ed802b909e00ae09e802b8caa00ae37e802b87ce00ae08e802b805601065ec80418b1a01063ec804184da06c2015c381005715d4015c063005710dc015c43d0057143c015c0e100570364015c2bd00570f5c015c2f5005702d4015c24b005700ac020c029068100e60518039800e00e62ba803997b600e6010803997de00e65d680398c4200e65e680398c3600e631280398c2a00e60508039843e00e628c803997b200e65ea8039909200e655f8039827a00e61268039838e00e616d803997b200e65938039909200e63ec803986e600e627480398f2e00e63cc803989ce00e65b3803995fe00e61d780398ae600e60d880398a020832010c021004b10745f5402197b60086010802597ca1bf2010cbd50043001c010c38100432f6c010cabf004300e4010c23b00432fac010c021004b0094020c0390083001c020c3810083157c020c04100e302c4038c30d00e102c65ed80b18a52007a038c1db016101065ec8041800e01061c0804197b6010630d804181420106287804183b60106423804187d6010632a8041823a010640a8041839a0106260804181620106212804196aa04a2010c0390043001c010c61b00430284010c02100832fac020c4d900830e04020c55f00832f6c020c04100e314a4038c49f00e3157c038c13d00e31bf42a74041870201062af804197b601062438041827a010637e8041823a010606c85ca80432fac010c0a30043001c010c025004300e4010c6210043186c010c0a1004302f4010c14d00430084020c55f00830e94020c4d900830e04020cbcd008314a4020c4990083125c020c49d0083127c020c44d00831174020c30700830104038c071017304d405cc0b501730a9c1754071870201c65ed80718a9e1bf2020c119008303440204021886e008621e80218a1e00862af8021874a008626c8021979a00860508021817200860a08021826a0086010807180e2030605a80c18336030602380c197e2030622e80c18466030624980c1842e03061e7824280432f34010c55f004302e4010c13500430504010c11900430084060c04101830374060c201018307dc060c45d018303ec0db40bd8abe02f61d280bd89b202f61c080bd979a02f60b880bd8a5202f621e80bd886e))) (q (q (ReplayFast.packedGroup 6 0x30622a80c188d2030608380c1804e030623080c188c603065ec80c18b4e030673380c182ca030676980c1889e030623380c1812a03067c880c188de030621580c1809e030671880c19c9203060e180c180b203067c680c19f56030600080c19f2e030606081d19f4a07466df81d19f86074633d800881a3007c294402380460342095c12b01a1073e24a80d0838f071c2d1417b84e205ee0bd81e481a30ab4068c0d1069105b6733816c839338c405441c7810a02aa05cce5b0173396405cc5a101710716423824c836f0e340dbc4410a51067611585588047008c5f7418f866a2faa05fcbef017f0c9c05fc1f9017d05c63488bf282db18d40b8403d807a05b20c3c63502d902a60548e4e830702a4726417f8c4e39320bec225045905ee10c83fc82ef0aac314417383e218b20b8c26b0c6105b620f863082cf09a43194165882a18ca0afc291053103165e880c5818a04720aec5350a39055e07081fa82a30384125414f88362faa0a5c3f717c50496092836c8247048c5ed41498dda2f6a0a2c24517ad04ee0ed8bea813f263404f4131829e161a08cc11917a104be1d88176825b08d40984123908e093208bc84704990436820810d872e410a085c2650c7504262408628820f11b43164105902204160c281058aaa14da064cf0701933904064cbd901930244064c4b901930d6c064c299019302a4064ce4d019318d4064c41f019318c4064ced701930294064c225019308b4064ce49019339a4064c415019318cc064ced301931164064c469019311b4064c62d0193113c064c467019307a4064c62f01933e44064cfa90193009c064c46b0193118c064cbe301933f2c064410197ae040627181018fb6122a03fce7300ff2f5403fc1c300ff0ed403fc09100fd03f66b780fd9ae203f610480fd8c7a06c2012cda3004b15e4012403586ae00d601a83588023004407ec57f17d5004607e801197d600462be801180222f9207ecbcf01fb078c5f540018906000600080fd86aa3f0207dc54101f706c407ccd6f01f3194c6b840d18ada03460688bee81e708ac079c55901e73e9c079cfbf01e73ee4079c5b101e711e4079c62b01e718dc2d640f180f203c629a80f18d820f7a077cbdb0df9039e1898bda81cb191429640dd807a037620f80dd8c62037676b80dd804e037622a80dd8542037623180dd8c4e037625c80dd86b6037614c80dd9c62037672780dd9cce037620a80dd8c66037676980dd889e037623380dd83d2037631780dd9f22037623780dd9c92037673180dd8822037631d80dd9d9e037622280dd88ca03760f380dd8c7203767c680dd854a03767d580dd8082037614680dd84e2037612f80dd886a03761fe80dd844a037605280dd9ade03766b880dd8c9e0376328807281b301e42c140d797b6035e3e4824c81ab0c6c1d6405d80ba0e9a068cbad028901461128050819f38a4067c5551c4d032678380c98962032672080c98b66032607880c9857e13ea063c35b053103065f080c19e0a030631380c19c9a030631a80c197b203062d380c19cce030613580c18c62030676b80c188aa030623480c188da030631680c1885603061ad80c18532030671880c19c92030673180c184d2030631980c19da6030622780c188ce03060f480c18c5e03062b180c1804e030623080c188c603067cb80c1896203060e180c183ce030631c80c19f1a030602080c19f4a030614680c19f86030613880c18002030612f80c1886a03061fe80c1844a030605280c19b4a03066d180c18d2e03063478008817b0184154407f80fe0ff205cc1a5036502ce3c48e5881472fbc051c3f5014713b4051cb2501472c5c0d840a1867202861a283f081332f9404cc36f0a0d01ee16e862280b7001c02dcbcf00b7078c5f5405187fa01460f28270809f0a64027c35b009f0a44027cdbf009f156c052404788f618aa022c22507f9010e0f18bce800f2fac003c1df000f2f54003c00700872f94027401197b61bf2003c011000f02e4003cbdb000f1bf4003c621000f2f34003c00700872f8c021c07700870e34021cbdb0087186c021c0a10087010c022c7d3008b028c022c21f008b2f64022c315008b198c022c661008b0ea4022cbe3008b0bec022caf7008b2bcc022c2d3008b09f41ba40438ae2010e5f18043871a010e09e804397c6010e5e6804380ee010e17d804385a6010e13d8043863a010e16b804380f6010e063804384f2010e14980438382010e0dc8043823e010e25980438132010e0e2804380c6010e0218045857a0116028804581f601165f8804580b601160238045806e011602280b38166181205cc0110173001c05cc44117c502c637e8bda81470c0c0a34071889e02aa008c6210023001c008c61b00230284008c0a300230044038cbdb00e30ec4038c01500e32fbc038c04f00e32f94038c56700e32f8c038c37f00e32f34038c07700e3211c038c24d00e304f4038c3df00e3047c038c06300e30bec038c1b900e30704038c31900e312cc038c5cb00e30e74038c42500e3016c038c5b900e304a4038c04700e32d34038cb4b00e32d24038c1fd006d013e37e8bda802b013c5ed401197aa0046051801197b600460088015976e00563e983148023028c008cbdb0023001c008cbe30023186c008c62100230284008c011002b1f2400ac01500e3) (ReplayFast.packedGroup 6 0xde5db80378dda00de0738037816200de5f280378e6200de5e6803795fe00de39080378fce00de126803790a200de5808037802600de0eb8037956200de207803796a600de01b8043839a010e021804b836a012e025805383ea014e03c805380ee014e200805397c6014e09c804d87de01360bc85c880972fbc025c53100970edc025cafd0097117c26940438356010e0cb80438b6e010e2988afc806f103c01bcbd7006f1cc401bcbcd006f1c8401bc21b006f02c401bcbe5006f1f4c01bcbb7006f093401bc851006f1bb401bc013006f075c01bcab1006f00dc021c37700870aec021c1b500870fbc021c3b700872f8c021c07703e900ce5eb80338e6200ce5e68033802600ce10d8033816200ce5f28033869a00ce5db80338fa600ce1a9803397c200ce3768033960200ce2f88033800e00ce0eb8033956200ce650803394e600ce16a80338066010e5a980439656010e0d5804383c2010e2db8043830a010e1bf80439196068a019cbd70067086c019c0e700672fbc019cbe50067087c019c00700672db4019c191006703c4019c15d006707d4019c1ad006700cc021c07700871334021c5cb00872f8c021c8cb0087000c021c5c50aed00de2078037835600de15d8037876e16da009cbeb002500b65f2802d835600b6019802d83220f5a009c0110027010c009c013005b1f4c016cbb7005b077c08b4013806e004e5f0801383ae004e5db801397b2004e10d801381de004e5f28013802600b6216802d86020f5a009cbd7002700dc009cbe10027075c009cbd90027086c009c0ef00270bdc009cbe300270064009cbcd00272f94009c7d300272edc009c013005b0444016c09b005b029c016c3c7005b0f940f240198e620b32009c7d300272f64009c21b002700dc009cbe10027108c009c30d00271304009cbb70027039c009cbef002712a4009c4ab0027075c009c0ef0027146c009cbd90027086c009c7d300270c34009c1d300272f5c009cbb7002703bc009cbe50027039c009cbef00270934009c4c100270734009cbe10027075c009c2f700272f8c009c851002730c4009c00700272ac4009c5350027070c009c11300270ffc009c40f0027012c009c14d00271cc4009c02d00270564009cbcd00270b6c009c0190027004c026c00d009b0184026c053009b0154026c2b1009b030c026c20f009b04b4026c485009b01f4026c1b3009b067c026cbf1009b0704026404b97b2012e27a804b869e012e213804b979a012e3ef804b80aa012e107804b890a15a2016cb01005b2ac4016c14d005b1f9c016c731005b2f34016c055005b00b4025c27700971324025c1a3009704e4025c2d500971724025c161009705e457e4037802200de5eb803783e600de5db80378fa600de0eb8037883a00de0998037861a00de260803783be00de058803781ce00de5f2803797de00de04c8037895600de01b804b8222012e289804b87ae012e5e6804b8e62012e1a7804b85f62f8a01bcbd7006f04cc01bcbb7006f1f4c01bcab1006f075c01bc33b006f107401bc30d006f130401bc1df006f074c01bc0e7006f2fbc01bc4a9006f12ac01bc1f3006f071401bcbd9006f30c401bc6f9006f02c401bcbe5006f093401bc84d006f212c01bc31f006f073401bcb01006f2bfc01bc1e3006f001c01bc1f7006f14d401bc37f006f070c01bc113006f0ffc01bcbe3006f000c01bc01b006f1f9c01bc03700970b54025c3ef009705e4025cacd0097204c025c5c90097190c025c52517e500de5958037832e00de0d1803787c600de0f0803795fa00de465818480372ac400dc1d100372f3400dc40f00372f8c00dcbef0037214400dc84d00372f6400dc7d300372edc00dc4f50037109c00dc591003706ac00dc7db00371fec00dc7f900371f7c00dc1b50037083c00dc3ef003706a400dc1a10037069c00dc45f003705bc00dc1150037181400dc4d3003706ec00dc5a50037072c00dc39d00370e8400dcbf10037006c01bc04b006d07de5f281f787ae07de08f81f78b6e07de03c81f7806607de07681f785aa07de28d81f785f607de3f381f794e607de5f181f795fa07de0bc81f782de07de40981f78cb607de32e83048267075c099c1f30267078c099cbd70267001c099cab102671f4c099cbb702671bf4099cbe5026710b4099c3c70267077c099c4bf0267138c099c2b702670c7c099c24d02672f34099c85102671b9c099c6f90267039c099c315026703a4099c7fb02671f7c099cbef02672f64099c09902670e64099cc310267087c099c51302672dc4099cb690267047c099c5b70267103c099c13303ef01dc0fbc1ab03ef083c0fbc3e303ef2f8c0fbc2d503ef1e240fbc18503ef0fbc0fbc5a5022907d610d81f5863e0f7a0f9c1e3179d075e61a82b4831f0d1c0c7c1d3031f13040c7c1cd031f103c0c7cbd7031f07c40c7c867031f063c0ebc1e103af0b8c0ebc81503af075c1b8418f97ae063e592818f8b1a063e5f7818f831e0fc20f8c0e703e3048c0f8c24d03e321440f8c60117b107be5db81ef885a07be1d386ec83d7177c0f5c4c3058907a64e3809e83cf1f6427141e581ce2fba0e8cbe303a3178c26a40bf97de02fe5f580bf836602fe25480bf898202fe1df80be83870dfc0e1cbe303872edc0e1caaf0321030678280c182fe03060c380c19dae)) (q (ReplayFast.packedGroup 6 0x663e9801997ae00665db8019849a006642880198066006600c80318e6200c65e68031829a00c65ec8031861a00c60098031956200c605880318dda00c65f28031806e00c65f08031884600c602a8031898200c6427803197de00c604c8031895600c625480318a2600c62c5803180f200c618880318a3600c65e6803197b200c60e1803186f600c61ff8031881e00c61f68031807200c605e8031835200c62d78030806f2f5c01bc0b1006f2f9401bc7d3006f2edc01bc6ed006f093401bc731006f2f3401bc7e7006f2c0401bcaff006f0c3401bc013006f2ac401bc41d006f074c01bc4c1006f073401bc84f006f2fbc01bc099006f12ac01bc513006f162c01bc079006f01dc01bc311006f2f8c01bc02d006f00dc025c51b00970b54025c5350097070c025c3ef00971004025c199009704e42e44037867600de5eb8037805a00de16a803794e600de57e8037833200de0b78037902600de32d80378cba12ea019c033006f077c15a4033806600de6178bce80672f5c019c01900671f9c019cb010067077c019cbd700671cc4019cbcd00672f64019c01300672ac4019c7d300672edc019c24d006702c4019c6ed00670d4c019c85100672f94019cbe100670cc4019c33d00670fc4019c01b006701e4019cc07006701dc019c31100670eb4019cbe3006714d4019c1c300670edc019c36f00671004019c40f006706ac019c5d900670194019c1390067013416a40198032077a00dc1210037046c00dc535003714c400dc37f00370dbc00dc1d10037144c5e640198032006e5e781e280331f4c00ccbd700332ac400cc0ed003301e400ccbb700331aec00cc01b0033093400cc85100330ad400cc4f500332f6400ccaff0033004c00cc007003302c400cc42700332f9400cc02d0033040c00cc1b5003300cc00cc19100330e9c00cc11b00330f5c00ccbe500332f5c00cc30d0033107400cc2fb0033055c00ccbe30033029c00cc019179900ce0ec803397ae00ce5ec80338fbe00ce5f280338fa600ce558803381da00ce03c803389ea00ce5808033861a00ce0098033976e00ce207803396a600ce1d980338bca00ce0708033834a00ce0d48033836600ce019803797c200de17b8037882e00de5f18037831e00de00c8037810200de1bd8037979a00de28983a680672f94019c33b006729cc019cafd006712cc019cacb00670744019c60100672f34019c37b0067029c06f401b856a006e5ec801b8026006e558801b86a6006e5f0801b803600ce5e78033869a00ce1a28033867200ce050803397ca00ce090803387aa00ce4a18033812e00ce04e80338a6a00ce16f803383a22f3200dc7d300372f5c00dcbb70037093400dc85100370ad400dcbd90037004c00dc007003702c400dc42700372f9400dc7df00370cc400dc33d00370fc400dc0bb0037046c00dc40f0385004e008801397d6004e009801b803600ce6178bce80372f5c00dc0070037006c019c033006f2f5c01bc7d909c500ce009803397ae00ce5db8033956200ce37e803397ca00ce1a3803397c200ce19e8033869a00ce21680338be200ce003803383ae00ce3e9803397b200ce6188033843600ce10f8033856e00ce25f803389c600ce12680338dda00ce5b88033979a00ce39980338fbe00ce07580338df200ce4288033881e00ce107803390a200ce5f2803397ae00ce0038033909e00ce3fd803397de00ce0c280338b4a00ce0198037813600de2e5803787ca00da019c7d3006707d4019c5b7006701dc019c43100671e24019cbe3006704541f7401b9562006e3e9801b976e006e5eb801b95fe006e580801b803600ce019804b8e42012e3f3804b83b6010e5eb8043862a010e42380438442010e10d80438262010e0da80438116010e0f08043965e010e0948043826e2db2019c01b00672f5c019c0070289006e5eb801b95fe006e3e9801b8066006e5ec801b800e006e213801b976e006e10d801b849a006e009801b86a6006e5f0801b8162006e5f2801b869a006e19e801b8662006e428801b8be2006e0eb801b81ce006e3fd801b97de006e0c2801b8b52006e5e6801b8036010e04d80438a26010e2e5804387ca010e272804388fe134a00dc01300372edc00dcbd700371f4c00dcbd90037086c00dc35300372f8400dcab1003703b400dc4f50037033400dc24d003703ac00dc10f00371be400dc007003702c400dcbe500370d3400dc5f10037109c00dc7fb0037061400dc5a500372fcc00dc9310037039c00dcbef003701e400dc3310037087c00dcc310037075c00dc0d9003707d400dcb6d00370edc00dc37f00370ffc00dc40f003708bc00dc4a9003500ce0ed803397ae00ce3988033979a00ce009803397b200ce10d8033816200ce5f28033867a00ce1988033976e00ce3e98033849a00ce428803383ae00ce073803397de00ce01980438136010e28980438b96010e1f2804389ca00de23f84d28067004c019cbd700672f64019c21b006702c4019cbe500671cc4019cbcd00671f9c019cbb700671f4c019c35300672f84019c6ed0067087c019cb0100672bfc019c1d700672ac4019c033006f00dc021cb6d00870644021c0f100870574021c1f5008701dc021cbe3008724dc021c5c500872bf4021c1e1008703d4021c1990087058c4094037843600de5eb80378fa6) (ReplayFast.packedGroup 6 0x2c04032caff00cb001c032cec700cb2f94032c34b00cb0cf4032c34700cb0194041ce410107019c041c0830279019e0ef80679e7a019e783806783b6019e76f80679ce6019e5ec80678122019e25c80679b12019e5e780678812019e052806782be019e0c18067830e019e76b806788aa019e2348067820e019e7cb806797c2019e5eb806797aa019e03c8067800e019e86a8067a0aa019e5f280678026019e853806797de019e0e7806781ce019e08680678a12019e37680678df2019e37380678762019e6df806782fa019e72480679cd2019e0b280679da6019e22780678062019e03e806781b6019e04081748063009c018c4610063118c018c4b1006339cc018cbd500632f8c018cfc900632afc018c02f00630134018c03100cf02ac033c4a500cf4274033d09b00cf0e1c033c15500cf0f04033c72100cd020e5f28083868e020e7cb80839d8e020e00d80839e0e020e0ed80839dbe020e0ef80839e7a020e739808397b2020e04880838972020e6c48083979e020e2048083814a020e0af808397ae020e003808397aa020e03280839c82020e5f080838696020e03c8083a18a020e57f8083a1aa020e82a80838026020e199808380ae020e1bf80838632020e03e80838106025e01180819b1202065e780818dda020637c80818dce02066df80808107039c041c54901070ec417340819e0e0206739808197b20206048808189720206052808182be02060c18081830e020676b808188aa02062348081820e02065f0808182fa020672480819cd202060b280819da60206227808188ce020604a80818ac602067cb8081808a02062028081815a02067678081888a0206232808180b202067c680819f4a02067e18081804e0206230808188c602062588081800202065ea80818b66020600480818166396a03ece2700fb033c03ec18b01b5015e76380579dbe015e79e80579c82015e0c18057830e015e76b805788aa015e2348057820e015e86280579602015e57f805797c6015e7e4805780e6015e55f80579b7e015e0be80579c92015e734805782ca015e7698057889e015e2338057812a015e2b18057865e015e7638057804e015e76f805788c2015e79e805788c6015e25880579c82015e5e7805780f2015e86a8057a14e015e37c80578dce015e026805783ba015e7e080578046015e25280578212015e017805781ce015e42780578a12015e0f080578062015e1598057830a015e86c805780ae01f6206807d840601f603e808187b602060d88081962e02062cb8081902202067c580819f4a02067de8081808e02062508081a0b602062d58081a0b202061518081816e02067dc80819f4202067c3808180b202062328081888a02067678081815a02067318081880a020617c80818106011203ec3b100fb053403ec7e700fb1e5c03ec19b00fb205403ec81900fb2e2c03ecb9500fb148426e40798f8a01e6425824c80cb1c8c032c0d700cb019403cc7fb084d01ce5e786ec80df2f34037c73100df178c1904065869601962f7818480a74104029d04300a727ec029c9ff05c5006e034801b97ae006e5e7801b800e006e00d81e680970ec4025c1bd038900de58080378fb200ca00dcbd70037004c00dcbe500372f5400dcbcf0037001c00dc05300372c0400dcaff0037076c00dc1df003704f400dc03700370ec400dc7c500371f4400dc84700371f6400dc1450037052400dc14d0037012c00dc7a300371e5c00dc6e700372db400dc191003713a400dc845003704dc00dc51b0037038c00dc1e10037142c00dcbe10037205400dc08b0037073400dc2d50037006c032c34b00cb0614032c03100cb015c032c19b00cb1554032c0db00cb2f8c032c3e900cb137c032c06100cb2fbc032c47300cb2b4c0b84061839a01865ca806188be0186249806185b601861de8061845201860f684f880a71f2401b404d8a560136018807280971f64025cb0100972cb4025cb2f00970784025c08b02b500de0ef81228027004c5ea4033839a00ce2568033902a00ce32382e280632f3c018c0e5006316940c2401b861a006e62484c080330b24051401397d6004e00880138026006613082b48027004c00cc1e3179d004e009801983be02c2009c7d300272edc009c0130033077c18a401383be004e01880138032004e5db801397ca004e216801387ae004e009801b86022f82009c7d300272f5c009cbb700270934009c85100271bb4009c03300271cc4009cbcd00271c8c009c14d00272f64009cab1002700c4009c01900272f94009c42d00270f5c009c41d00270f1c009c06f0027001c009c0130037138c00dc0e700372fbc00dc09900370e8400dc3990037144c00dc01b006f07bc01bc079006f0c4401bc48f006f11fc01bc1eb006f081401bc0d5006f179401bc029006f09fc01bc1a901a500ce5eb8033803200ce00384be8063077c018cbb7006300c4019c7d3062900c60188033985e2f3a018c0310067077c058403197b200c600c8031802600c655880318fa600c65db803197ca00c61a38031885a00c61a68031866200c619e803197c200c65e78031803600c60ef831e80370fc400dcbd700370eb400dc01b006301e4018cc07006314bc076401983be006600c80318fa600c65db831480330064018c1df05690066018801983be0062018c1e3179d)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4029c31f00610136376803186d600c6289811e805f00b4017cbd5005f2f94017c5e9005f00bc018c51b027900be5eb802f979e00be5ea802f806200be5f7802f805e0136003804d805a013625f804d89c6013607f804d8e6601361c3804d8bf60136591804d839e013600d804d8bae013617f804d938e013607e804d9e7a0136123804d9c820136763804da1aa013682a804d80260136853804d809a014e76f805381d2014e2d180538806014e86280538102115a026c4bf009b2f84026c14d009b0134029c12f01cd01365e7804d81d215da018c02d00632f54018cbd700630bfc018c9c70063175c018c5fb00632f3c018c007006312fc018c73300632f94018c5e900630ccc018c13b006300c4026c0e9009b0404026c1e1009b213c026cb8b009b2e3c026c1b1009b04f4026c811009b146c026c189009b2f84026c3e309b500c600d8031805a00c6018804d9e7a0136783804d9d8e0136739804d97ae01365e7804d800e01365ea804d848e0136720804d97b20136048804d897201361ae804d9b7e0136063804d830601360c3804d9dae01366c4804d8bae013617f804d938e013607e804d814a01360be804d9c920136734804d82ca0136769804d88b20136234804d820e0136013804d88d60136231804d897e0136399804d97ca01362f4804d8026013676f804d81d2013603c804d889e0136233804d812a01367c8804d88de013602680538a3604f2026cbd7009b2f3c026c007009b4354026d055009b2f84026cf97009b0f8c026c13d009b1be4026c6e7009b12cc026c04d00a74314029cfc900a70774011403197aa00c65eb803185fe00c64e38031979e00c60038031848e00c67208031897e00c639980319d8e00c6018805397ca014e1a38053867a014e1a58053a18a019a018cbe500630ccc018c34700632f84018c34b00633cf4018cf0700633b1c018ce7300632f5c018cbcf0063001c018cbd50063091c018ce4100632f64018c091006312e4018c35d006336fc018c0c70063060c018c18700633b5c018cd890063175c018c2ff0063271c018c0fd00630294018c17d00633924018ce6900630594018ced300631164018c4690063041c018c5fb006312fc018c73300634354018c0e900630784018c1b1006300c4029c10100a72c5c029c8a500a72e3c26d4031979e00c65f2803183b600c65ea803180f200c686280319dbe00c61a3803181fa00c679e8031a0aa00c600980318062014e7e480538046014e03e808080633cf4018cbd50063004c018c1db00633b7c018d0c5006301e4018c44f0063020c011402f8f8a00be429824c805b2f5c016cb01005b2bfc016c30d005b006c016cec7005b076c016c1df005b0194016c02d005f00bc018c4b3027900be5f2802f860200be260802f839a00be0ed802f83be00be5ea802f97ae00be5e7802fa1aa00be5f1802f806200be5f7802f81ce00be427802f805e014e04b8053827a014e049805383c2014e09380538186014e40a805387ba0062018cbe300631304018cbd700632f3c018cbd50063077c018c0790063004c018c13d00631bb4018c14f006336fc018c3b100630654018ce4100630034018c031179900360ef800d9e7a0036783800d83b6003676f800d9ce600365ec800d8122003625c800d9b1200365e7800d88120036052800d82be00360c1800d830e003676b800d88aa0036234800d820e003602a800d895600365f2800d866600367e4800d97c60036009800d860200365ea800da18a003682a800d97ae003609e800d8df200360a7800d81320036061800d8b9600361d8800d831a00360e0800d83160036289800d874200362a2800d873a0036713800d8046003606e800d80ea0036057800d84ea0036006805386be00c6398834e805b0c34016cbd7005b1304016c1cd005b2f3c016cbd5005b01e4016cbd9005b0244016c4b9005b3624016c409005b0294016c15f005b3cf4016cedf005b39cc016d0c5005b2c04016caff005b001c016cf07005b3b1c016d0d5005b4154016c013005b429c016cbe1005b3e5c016c02d00632fbc018c1cf0063039c018c84f00631424018c13d00631bb4018c6f900631b9c018c7c90063014c018c4b3006336fc018ce4100632f8c018c17d0063060c018ce490063025c018c187006339a4018c98700633b5c018c16500631154018ced3006311a4018c44f0063041c018402d805a015e259813c805b2f94016c333005b3e5c016cbe1005b0c34016cbd7005b1304016c1cd005b2f3c016cbd5005b01e4016cbd9005b0244016c4b9005b3624016c409005b0294016c15f005b3b1c016cf07005b3b7c016cf3d005b39cc016d0c5005b2c04016caff005b001c016d0d5005b4154016c013005b2f8c016cfc9005b01cc016cabf005b36fc016c17d005b02a4016c187005b3b5c016c455005b11a4016c107005b00b402bce4100af015c04ece49013b261c04ece69013b059404eced3013b113c04ec097013b008c0414097909e025e01782e281073e5c041c02701073c1c041c4610107118c041c4b101072f84041cbcf01071024041ce7301072f54041c1c7010100b65ea802d97ae00b6003802d97ca00b60a3802d8f9200b6391802d851600b62da802d89ea00b6016807a80cb006c032cbcf00cb077c032cbd500cb2f5c032d0c500cb) (ReplayFast.packedGroup 6 0xccc001cec70007169c001c06d00073b7c001c7d90007211c001c40900070914001c0250007013c001c72300071cc4001ce410007000c002c3f9000b1304002cf3d000b12ac002c033000b0014018c21d006300dc018cbe300633f24018c52b00631bb4018cdbf006100de259813c80630294018cbcd0063144c018ce73006300f4018ced700631154018c1830063399c018c16500633b4c018c44f00630a7c018c1070063009c018c2a10063002c018d05500632f94018c17d00633924018ce63006302b4018cecf00631114018c29d00630254018cf91006311bc018c2a500630164018c3b5006301fc018c28f0063033c018c589006306bc018c3ff01bd000e5d6800396b2000e03680039692000e5ad800383be000e5eb800397ca000e5f780038666000e5e780039b12000e57f80039602000e7398003908e000e02b80038082000e39180039c82000e39880039dbe000e2d38003800600c65f180318dda00c65e6803180ee00c65f2803186fe00c61a380319f2e00c67398031807a00c676b8031804e00c622a8031854200c66c4803197ae00c65808031804a00c65e78031881200c60278031830600c6733803182ca00c67698031889e00c614f8031801600c679e8031820e00c62588031867a00c6198803187e200c601d8031814a00c65f08031908e00c65f78031802600c66df803182fa00c672480319cc600c605680319d9e00c62228031853a00c604a80318ac600c60188037827a00de01b80538136047a018ce730063398c018c0ad00633b3c018c44500632f94018c56b00630bec018c33300634154018c5270063036c018c01d006313ec018c07f0063088c035400397ca000e1a380039f2e000e2d38003807a000e76b8003804e000e76f800388aa000e15080039b12000e5eb80039602000e0128003979e000e2048003809e000e39180039c82000e0c180039cce000e0b280039da6000e2278003853e000e00580039e7a000e08380038962000e1988003867a000e01d8003814a000e3988003979a000e423800397de000e1998003a0aa000e009800380a6000e6df800382fa000e72480039cc6000e05680039d9e000e22280038062000e14e8003812a000e09e8003806e000e04d8003800601867e4806186fe16f201bcbe5006f0cf401bcbef006f2f5c01bc2bd006f172c01bc3e5006f001401bc4e5006f11f401bc037099d00c65eb8031979e00c6580803180a600c679e8031908e00c657f80319b1200c60098031806204f2029cbcf0dd900c65f28031867a00c6198803187e200c65eb80318e6200c65e6803180a600c61bf803185f600c603b803080a73b7c029c5a700a70094029c40900a7013c029cbd700a71c8c029ce4100a7060c029ce6700a70594029ced300a7113c029cbe500a70cc4029c33d00a700ec029c0a500a736fc029c17d00a73924029ce6300a702b4029cecf00a71114029c29d00a70254029c34700a73e5c029c03d00a73b5c029c02700a71154029c2a100a70a7c029c00b00a7041c029c4b100a70fc4029cbe100a71cc4029c7d900a70ccc029d05500a73f24029c00300a70af4029c3e500a70ffc029c00500a71394029c36900a70784029c08b00a72054029c15b00a70bc4029c8ef00a7018426f40038006014e2c480538042014e1478053876a0162020cbe500830d1c020cbe100830cc4020cbd700831cc4020cbcd00831c8c020ce4100831c84020c40900831f64020cedf00834154020c573008304c4020c4e900830c8c020c08b00830494020c5a300831dd4020c78100831e74020c4250083014c020c1e1008308e4020c0c100831004020c00500833cf4020c37f008301dc020c5130083050c08f403582fe00d60c380359dae00d622a803588d200d60838035804e00d6150803588c600d6733803582ca00d67698035889e00d62338035812a00d67c8803588de00d625c8035806a01060af80419c62010672480419cc6010605680419d9e0106222804188ca010602c80419f1a010615280419f56010602080658a560196146806581f605ea012c4b9004b10ac012c0f90049014601e80519dae014622a805188d201460c180519cce01460b280519da60146227805188ce01460b98051804e014623080518016014604a80519f220146237805182fa014672480519cc6014605680519d9e0146222805188ca014602c80519f1a014615280519f5601460208051810a014614680518b46014202bcbcf0df1014e3ec8053827e014e0d6805383c2014e04581b4805f2f94017c2e5005f094c2c0402d823600b608c802d86de144a00dc1e30037077c00dcbd7003700b400dcbcf00372f5400dc2b700372f3400dc007003712fc00dc7330037091c00dcbe5003717a400dce730037138c00dc0ff0037362400dc01b005f2f64017cec7005f4354017d055005f004c017d0a7005f3cf4017c02f00a72f8c029c07700a7014c02bcbef00af073c02bc38700af076c02bcedf00af102402bc0e700af431402bc13d00af1bb402bc3b100af1e5c02bc50900af12cc02bc51b00af0f7c02bcdbf00af036c02bce5b00af129402bc33d00af3e5c02bc09b00af13ac064405397c6014e0298057896604f2029cbe500a72f8c029c2fb00a72f54029c5e900a72f3c029cbd900a70cc4029c33d00a70fc4029c07700a7)) (q (ReplayFast.packedGroup 6 0xf8c006c1e1001b3154006cb1b001b136c006c13d001b0e8c061400b97ae002e5e7800b800e002e25f800b8e66002e5d6800b97de002e763800b83b6002e76f800b899600c2004c3e50013172c004cc3707c1000e5eb800397aa000e5e78003800e000e86a80038036000e00080038fb2138a000cbd700032f3c000c00700032eb4000c12b00034314000c5090003004c000c02300032fbc000cec700030c34000caff00032c04000c00300032f64000cf0700030004004ce7300130024005c42700170f6c005c7db0017002c006c4b30279002e0e9800b9dbe002e260800b97b2002e048800b8972002e6c4800b979e002e204800b814a002e0af800b9e0e002e007800b9c82002e005800d9b7e01ca005c01300171304005c1df00173cf4005cf070017074c005cedf001739cc005cbd900170244005c4b900173624005cbcf00171024005c0a50017057c005c1830017061c005ced700171154005c4690017041c005cfc900172f8c005c02700171184005c46300172f94005c33300174154005c17d00170144005ce490017396c005ce59001739a4005c77900171e2c005c1650017168c005ced300170114005c44f00171014005c467001702b4005c09500173b3c005cf9100171114005c46f00171194005c05900170084005c00b001b0ec4006c34f001b2f34006400f9f92003e5f1800f804e003e230800f8026003e0ef800f9e7a003e231800f9ce6003e5f2800f8666003e82a800f8f92003e203800f832a003e1c5800f9c62003e0e4800f8016003e6df800f830e003e5f0800f9f2e003e022800f9dae003e2da800f9c96003e22a800f80f6003e734800f88d2003e042800f82ca003e083800f9da6003e258807080132eb4004cbef00130c34004c4c1001312ac004cbd700132c04004caff00132f94004c01300130534004c7e700131c8c004c73100133904004cbcd00130094004c37f00130bec004c4b3001315ac004c3d900130024007c3e1001f04d4007c141001f02fc007c513001f0e74007c53d001f0b9c007c1b9001f064c007c00f06c100961fc80259e7a00965d6802597de0096260802583a6009676f80258122009625c80259b1200965e7802588120096052802582be00965eb8025804a00be6df86ec804b3f24012cbe3004b060c012c187004b3b5c012c455004b11a4012c107004b009c012c461004b118c012cbcf004b2f94012c333004b4154012c17d004b0144012ce49004b396c012ce59004b39a4012c78b004b0594012c5a3004b3b4c012c045004b113c012c405004b119c012c0ad004b0254012cecf004b3e44012c445004b11bc012c465004b0164012c2a5004b14ac012c03310d9002e5f2800b829e002e61b802e80032f64000c091000312e4000cd8900032f3c000c40900030294000c15f00033c1c000cb5900032f5c000caff00030c34000c00700032f94000cbad00032fbc000c33300033b1c000c06d00033b7c000c0310003109c000c7db00030004005ce410017077c005cbe500172f3c005c031001739cc005c34700173e5c005cbe100172f64005c33100170cf4005c3f100170d2c005c40900173624005c33300174154005c01300173cf4005c005001715ac005c0250017002c01bcdbf0dd900965f280258026009617d802597ae00963ef802597c200965e780258812009600380258666009682a802581b6009621f8025801200961d88025893600965e6802589ea00962d48025827a00960c2802585a2009640080258a6600962a380259c52009610780258ef20202005cbd9001701d4005c4fb001500260b48024800b00145f14001804e000623080019ce600065e7800197ca00061a3800197c2000602b80019f2e000682a80018f92000620380018bde00060df800180f6000627a80019c6200060e4800190f2000637380018dda0006066800182a600063bb8001835a00060c380019e7a00066df800185f2000607b80019f66000676b800188c6000602280019cce0006257800188aa0006725800182ca000623480019cc600067698001820e00060568001889e00067c780019d9e000623380019f5200062228001812a000600080099f82002623280099f16002602c8008806300c401bc1df1e7900c6739803197b200c66c48031979e00c6204803197ae00c639180318e6200c65e68031829a00c65f28031868e00c67cb8031866600c682a8031806200de5f18037804a00de03a8037819200de6df86ec80632f5c018c73100632f34018c72300633904018c14d006339cc018cbe500630d1c018cf9700632f84018cbcf00631024018cbd900633624018c33300634154018c01300630014018c56b00630094018c075006313ec018c00b006336fc376400b804e002e783800b88c2002e5ec800b8122002e25c800b814a002e0af800b8306002e0c3800b9dae002e22a800b88d2002e0058031820e00c6258803182fa00c672480319cd200c60b280319da600c6227803188ce00c604a80318ac616ca012c43f030100167398005979e00165ec80058122001625c80059b1200162048005814a00160af80059e0e00167e4800580e600166df800580a2001672d80059cb200163bc80058f1600162d1808080072f5c001cb0100072bfc001c30d00072f3c001c00700073624001cbe500072eb4001cbef0007) (ReplayFast.packedGroup 6 0x2f5c007c41d001f0024007c00f002f2f8c00bcabf002f001400bc007002f1cc400bcbcd002f000c00bc575002f005c00dc84f00370fac00dc51b00372f8400dc025003701cc00dcbd700372f8c00dc1e900372f9400dc3eb00370e0400dc0490037003400dc00b00372d5c00dc3f100370cf400dc4c100370f1c00dc1cd003703a41794017803604f2002cbd7000b2f3c002c007000b0024002c003000b2f94002c001000b15d4002c01f000b127c002c4ff000b138c002c005002f0ec400bc1bd002f094400bc1f107750016009800597ca001600080058aea00165f7800597ae00165ea80058e46001620e8005803e00162878005802e00160018005979e001600380059d8e001624e80059ce6001619780058666001609580059b12001639880059c8200163998005a0aa00168538005896e00162bd80058922001624c80059f9200165f080059f2e00161838005889a001622e8005864e001627d800583b6001600e8005807e0016012800583ce00160bf80059dbe0016048800583be001603a80059e0e00160c38005881200160398005814a001679e80059cce001676b8005800a008e6df802382be008e0be802382d6008e111802382ca008e22a8023894a008e72480239da6008e23480239cc6008e2278023820e008e056802388ce008e7678023812a008e22280238ac6008e232802380b2008e7c68023833a008e7d280239f7e008e23b80239f86008e0bb8023808e008e05b80238942008e1518023a0b6008e82c80238b56008e10180238886008e862840c803f2fbc00fcbcf003f002400fcbd7003f2f5400fc731003f2f3400fcbe5003f000400fc381003f15d400fc023003f06f400fc13d003f094400fc31f003f034400fc01f0053023c014c00b0053121c014c39b0053172c014c33d0053017c014c04b0175008e5f78023827a006e5eb801b8002006e5f2801b8aea006e1c0801b8006006e004801b979e006e003801b8036008e21b8023887a008e0398022804b079c5ec402397ae008e009802397ca008e00080238702008e5ea80238e46008e20e80238012008e00180238e62008e5e680238aea008e1d28023800e008e0a680238092008e005802380c6008e0f3802397b2008e0ab802382a2008e05380238b16008e0148023816a066a00dc5290037136400dc1e717b100260f180098002002610f800997b200265eb8009800600265e78009800e079a001cbe500070004001c38100072f5c001c30d00072d94001cb6700071f9c001c00300132fbc004cbd500131074004c1df0013002400dcbe10023146c09e400997ca00260008009870200265eb80098aea00260348009979e00260088009801e00265f180098e6200265e680098012006e039801b801a04f2008c2210023087c004cbd900132124004c01500131e5c2814003861a000e5f280038002000e1c0800397aa000e034800380da000e5e780038012000e007800397c6000e001801197c2004628d813c801f15d4007c44101a1000e5ea8003883a000e0ef80038002000e5eb800397ca000e2ba800380da000e186800380d2000e5e780038012000e3988003979a000e3f3800396ce000e5b2800396aa000e001800f89b2003e0db800f80e6003e09e800d97ca00361c0800d80920036005800d82ae00360a8800d810e0036053800d91160036184805c80170474005cc070059000e5ec8003908e000e001831480132f5c004c72100131f9c004cb6500132d54004cb0100132bfc004c21f00132f64004c0430013211c001c79709d1000600880018002000e20e8bea80032fac000c1e300032f54000c0130003006c000d0c500034354000cbad0003008c000cbef00033b1c000cbd700032f3c000cd890003001c000c00100070adc001c3d3000712fc001cbcd00073904001c7330007000c004cbd900130244004ce730013077c004cf3d00130024005c40900170294005c00b001b04ec006cedf001b0034007c4b3027900365ec800d8122003625c800d82be0036783800d97ae00365f2800d97de0036199800da0aa00365f1800d9f9200360f4800d97c20036180800d80aa0036157800d84ea003603a800d80a200366df86ec80172f3c005c1d500172f64005cbcd00172f5c005cbe500170cc4005c34700170fc4005cbe1001707a4005cbe300170bec0054009803600265d6800997de00265e78009a1aa00265ea8009800200260018009856e00265e6800980120036006800f896604f2006cbe5001b0bec006cbd9001b2f3c006c331001b0cf4006c3f1001701dc005cbe500170dfc005c13d00990026009800997ca002600d8009975a00265f7800997ae00265e78009800e002686a800997aa00260008009897e00261e98009800600265ec800983be002679e80099ce6002604880098972002678380098e6600267208009856e00265e680099b1200261998009a18a002601180099d8e002682a800997c600267e480098016002609d80099dbe00260748009881200260028009814a0026180800980aa00260af8009801a0026157800984ea0026139800980ea00260678009806a00262c48008801b2f8c006cabf001b3f24006cbcf001b2f94006c333001b4154006c073001b36fc006c051001b396c006c075001b0be4006c79d001b09d4006c14b001b0ae4006c1b1001b))) (q (q (ReplayFast.packedGroup 5 0x392c007c405001f3cf4007c16d001f399c007c263001f118c007c167001f042c007ced7001f09c4007ced1001f3b4c007c455001f0a34007c451001f1114007c469001f119c007c465001f041c007c095001f0164007c4b1001f158c007cf8d001f0084007c19d001f3e94007c48d001f3efc007cfc3001f1034007c177001f080c007c0f3001f0214007c52b001f0b54007c3e3001f06c4007c1e1001f2c6c007c86d0209002609e800980020026009800997ca00265ea800997ae00265e78009883a002625b800997c600260038009800a0026001800996c200265af800996ba00261c080098aea002628d800997c20026037800980e60026006800983ce2f62002c003000b0004002cb5d000b2f5c002c21f000b016c002cbd9000b1f64271400383c6000e001800597ae00165e78005800e001625f800597ae00160008005800600165e78005800e0016002800987620026004800f827a003e1c9800f97ca003e1c0800f8aea003e5b2800f8a1a003e376800f81a2003e243808880130884004c21f00132f64004c4bf00130b64004cb6509e900165e7800597ae00160018005800e001625f800580020016009800597ca00165e7800597ae00165ea8005883a001625b800597c60016003800587020016002800980de00265f08010800b2f94002c3eb000b0004002cb67000b2f5c002c00500132f54004c01300132f94004cbcf00131074004c4b700132f8c004cabf0013000c004c00700130e4c004c381001315d4004c51b00132f84004c07300130034004c14517b100165e7800597ae00160018005800200160038005843e00161228bd88007078c001c0050007000c004c3b1001306f40734003800600265eb8009979e00260038009800200260078009893e00262878009800a00260048015802600565ea8015883a00563988015979a005639980158e4200565f28015870200562ba8015896e00562bd8015893200565f1801597c200561c7801583d2005600a8017804a005e427801781d2005e039801787d6005e00c80178196005e1988016802b2f5c00ac001002b004c00acbe5002b107400acbcf002b000c00ac575002b003c00ac50f002b126400ac49d002b13fc00ac49f002b001400ac007002b002400ac381002b152c00ac327002b079c00ac039002b0fac00ac33105f9003e002800f979e003e004800f97ae003e5ea800f8e62003e5e6800f97ca003e000800f8702003e2ba800f801e00561d88015837a005609e8015802a006e18f801b81a2006e5ec801b890e006e1eb801b811a006e19e801787e2002a007cbd5001f2f94007c001001f0e04007cbcf001f) (ReplayFast.packedGroup 4 0x2e000800b8006002e5ae800b979e002e004800b856e002e5e6800b800e002e271800b893e002e002800b97ca002e1c0800b8662002e3ec800b97b2002e1f8800b8dda002a004c13d00132f94004c001001315d4004c00300132eb4004cbef00132f54004cbd700132f3c004c41d00130e04004cb5d00130014004c00700130024006c00f001b1104006cbe3001b121c006cb61001b2d3c006cb5f001b146c006c049001b2f84006c3d7001b172c006c06f001b0cf4006c09b001b01cc006c0c5001b0034094400f8a52003e26c800f83ce2f62004cbd50013004c004cbd700132f3c004c41d0013001c004cd890013000c004cbad00132fbc004c32f00132f94004c333001304ac004d0c500130004004cb6100132d74004c57500134154004d0a7001312dc004c3a500132f8c004cfc900130024007c50f001f127c007c49d001f0e4c007cec7001f0f4c007c2b7001f138c007c581001f125c007c499001f0534007c733001f009c007ce41001f2f84007cf97001f0c1c007c45d001f1134007c453001f0c9c007c1db001f027c007c4fb001f00fc007c01d001f3b7c007c17f001f1024007c073001f03a4007c7d9001f089c007cdbf001f00ac007cbd9001f3c1c007c15f001f0114007c17d001f0a5c007c1df001f02e4007c461001f)) (q (ReplayFast.packedGroup 2 0x65e780018002000e27e81de80032fac000c069000304f4000cbd700032f54000c0010007000c002cb5d000b2f3c002c009000b0adc002cbcd000b001c002c4e3000b127c002c00500172eb4005cbef00172f94005c3810017002c006c33f001b0bf4006c513001b1f64006c0730aa1002e5eb800b97aa) (ReplayFast.packedGroup 1 0x10007077c5f5400197b600060018001979e000600083f28007078c5f5400197d600060f1800197d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000118000020000000000020000000000000210120000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000118000020000000000020000000000000210120000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000118000020000000000020000000000000210120000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [41, 44, 52, 57, 113, 161, 183, 184, 188, 248, 253] 0x2100000000000000118000020000000000020000000000000210120000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

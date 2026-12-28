import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1438d6)) (leaf 0x1141b3)) (.fork (leaf 0x1c218428821) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x2023846e861)) (.fork (leaf 0x15a24446885) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1706d929e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f43c841) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762b45588b) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1488e0)) (leaf 0x1101b9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1131a5) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18c7112ae)) (leaf 0x1151c5)) (.fork (leaf 0x1ee1e43b837) (leaf 0x119882))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x10f1dd)) (.fork (leaf 0x12e23c43883) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x14d69328a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219431825) (leaf 0xd212414809))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639c71863)) (.fork (leaf 0x340580a012223044010) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1e2384688cd)) (.fork (leaf 0x10817b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc748b9)) (.fork (leaf 0x15a29451885) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e6f52a6)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21d42a835) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14a25442883) (leaf 0x12581a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1626bd296)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1ac3184b) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13e2644b817) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xced96242))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023f47d87d)) (.fork (leaf 0x1722c4548a5) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b2344648c5)) (.fork (leaf 0x1f21e43b869) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1be27c4b88f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x19226448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x42004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 58 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 84 [82, 88, 92] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x148e8a288)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x15a2744680d) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x112a23)) (.fork (leaf 0x1c629c51883) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1776e72a2)) (leaf 0x1171bf)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b45686d)) (.fork (leaf 0x1762744d81b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11621441803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x108159) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x15b6af55c)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1d21e434849) (leaf 0xc216428849))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fe2043f86f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ce2a453827) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2b7)) (leaf 0x1ce32463847)) (.fork (leaf 0x1021e43b875) (leaf 0x11a804))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4688b1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6785f)) (.fork (leaf 0x15226444887) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x2023f47c8f1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [60, 36, 116] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1478de)) (leaf 0x1722d454899)) (.fork (leaf 0xee1a433863) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1021f43a86d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d45c879)) (.fork (leaf 0x1ca2a452885) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1857032aa)) (leaf 0x19231442845)) (.fork (leaf 0x108175) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc5786f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x3105209411821441004) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1622b44682d) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1696cb29a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722644b895) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22a444829) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f22043c869) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6e861)) (.fork (leaf 0x19623c45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xc3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x146685286)) (leaf 0x1ea2d459835)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x107131) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x173ee02a0)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1151d9)) (.fork (leaf 0x12621c42883) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1576a754c)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf21a432849) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15229c51827) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x18ff182b0)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee19c2b837) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18e25c47887) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 63 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14fe9828c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19431825) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e234464891)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x181efc2a8)) (leaf 0x19a32462845)) (.fork (leaf 0xfa1d42a835) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x11519b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x18a25446885) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1622b45288d) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x165ec4298)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xde1ac3182b) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a454869)) (.fork (leaf 0x16e2644b817) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd0599244))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1722c454829) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1f22043c875) (leaf 0xb7567236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x5a034)) (.fork (leaf 0x1e2304588a9) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1458da)) (leaf 0x17e2e45b837)) (.fork (leaf 0x1c61ac31823) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x760d419813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1a22444788d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x17aeee2a4)) (leaf 0x1822fc50841)) (.fork (leaf 0xfa1e43a855) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17626c4988b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11a22442883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x15eeb6294)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x105169) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c49887) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1141fb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2bf)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1021e43b869) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xce12423807) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15226444885) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(start h 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x153ea053e)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xde19c31827) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c718c7)) (.fork (leaf 0x13a2644a893) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fa2043e85d) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23a45c879)) (.fork (leaf 0x1ca2b452885) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x188f0a612)) (leaf 0x1ca35462885)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746689d)) (.fork (leaf 0x11e22443883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x16ced229c)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfa1b43284d) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1722844c895) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021fc3c861) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15e2b45582b) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1151cb)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11c808))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1c22844e821) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c68861)) (.fork (leaf 0x15a23445885) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc216428821) (leaf 0x73)) (.fork (leaf 0x16a2cc51893) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 46 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(prev h 61 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x145683286)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x380400610bc16028020) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x104131) (leaf 0x1c2364688a1)) (.fork (leaf 0x19a2744888d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1f43d85b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c629c528a3) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x150870)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10c16d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1b23244c859)) (.fork (leaf 0x2022043e841) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x156ea654a)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a2644a885) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x158880)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x18e23c43883) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 47 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1468dc)) (leaf 0x1822e45b899)) (.fork (leaf 0xda19431825) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d638c51863)) (.fork (leaf 0x1a626c4a893) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e234466851)) (.fork (leaf 0x1fa2043e87b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0x1548f8)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1e23bc738af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14a25444885) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61bc35863) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13225c43817) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1722a452829) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462849)) (.fork (leaf 0x1021e43a869) (leaf 0x11b806))) (.fork (.fork (leaf 0xb214424847) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0x10aa13) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456891) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [82, 92, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x149e8c288)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1c61ac33863) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4780f) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1161f7)) (.fork (leaf 0x1c62ac51883) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1528f4)) (leaf 0x2023045f8b9)) (.fork (leaf 0x10c16f) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1b634c6589b)) (.fork (leaf 0x12621441803) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1622b4558a5) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x14a8e4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe2043f83f) (leaf 0x121812))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10f1fb)) (.fork (leaf 0x16e2bc53827) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2bb)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21dc3a859) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4688b1)) (.fork (leaf 0x14227c4d88f) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13224444885) (leaf 0x12781e))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x2023f4788e1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(start h 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x15369f28e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xee1bc33863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ae35469853)) (.fork (leaf 0x1fa2043e875) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023e45c879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1887092ac)) (leaf 0x1ca33462885)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2744d895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45288d) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14e8ec)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x19231444885))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e861) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x1f21e434859) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x19216424809) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c23045089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6c861)) (.fork (leaf 0x19626c4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 46 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1448d8)) (leaf 0x1722d452835)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x10b131) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x15a2344280d) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x151872)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1de1fc3784f) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x10e21441803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1762ac5182b) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x157ea854e)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219424829) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2644a885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ea354698c5)) (.fork (leaf 0x1fe2043f877) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a453827) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b3)) (leaf 0x1ae32463847)) (.fork (leaf 0x106a0b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc688b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x13222443885) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x2023fc788e1)) (.fork (leaf 0x17e2c45788f) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(bitC h 23 0 5 (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x150e9a28c)) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a625c49883) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1e238468891)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f23d474879)) (.fork (leaf 0x16a2a452885) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1558fa)) (leaf 0x1aa32462885)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1422744d895) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x18a2944a885) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1622b45282d) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d8ea)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac3182b) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1422644b895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b235c64899)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd159b244))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722a444829) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1f21e43a859) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1422744c891) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15623c4688b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x60040)) (.fork (leaf 0x1e22c454891) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14c69128a)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xea1a432863) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x1a224447889) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c2344668c9)) (.fork (leaf 0x102a03) (leaf 0xc057923a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x15229451885) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1538f6)) (leaf 0x1822e450841)) (.fork (leaf 0xf21d432855) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x17626c4581b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1c23746d89d)) (.fork (leaf 0x18a23442883) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x14b8e6)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xde1b435863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394648a9)) (.fork (leaf 0x13225c49817) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1be35c69897)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1131a7) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d2324638c5)) (.fork (leaf 0x1f22043c877) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13222442809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1546a1540)) (leaf 0x1f22e454899)) (.fork (leaf 0xee19c31827) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ca2d452885) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1578fe)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xf21dc33837) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1ba2744d81d) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x14e23c44887) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14f8ee)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23846c899)) (.fork (leaf 0x1021fc30841) (leaf 0x123896))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3446688d)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1141f5)) (.fork (leaf 0x1c230450899) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2374688a1)) (.fork (leaf 0x19a2744688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1c220430859) (leaf 0x7c078)) (.fork (leaf 0x1762cc51893) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 46 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x144e82286)) (leaf 0x1722d4598a5)) (.fork (leaf 0x380400610b816028020) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1c237450861)) (.fork (leaf 0x15a2744888d) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1101a1) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1706d95b0)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10616d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2744d893) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f236464899)) (.fork (leaf 0x1021f430841) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x156ea6290)) (leaf 0x1111b9)) (.fork (leaf 0xf21a433849) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a25449885) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1161a5) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c711620)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xb0559232))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3846f8db)) (.fork (leaf 0x14e23c43883) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 42 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 47 5 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 62 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x14685c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1b432863) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ce38c51863)) (.fork (leaf 0x1a625c4a893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43d875) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a29451885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x154878)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ea1e43a855) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18a23444885) (leaf 0x12589a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1da2b45588d) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14c868)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23c474869)) (.fork (leaf 0x1ae2644b887) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1d22e4548a5) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1f21e43b859) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xb212423845) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1922a44c889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x4c018)) (.fork (leaf 0x1e2304588ad) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [60, 42, 122] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 84 [82, 92, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14968b288)) (leaf 0x16a2944a835)) (.fork (leaf 0x1c619431823) (leaf 0x5209404805))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x400708de1b836050060)) (.fork (leaf 0x19e23c4380f) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1141f7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0x108a0f) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6989b)) (.fork (leaf 0x14624c42883) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1131ab) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x14a864)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e434829) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c648a9)) (.fork (leaf 0x1aa2744a885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe2043f85f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16e29c51827) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2b9)) (leaf 0x19231c43847)) (.fork (leaf 0xf21dc3a869) (leaf 0x11a884))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19226444887) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x152e9e28e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219c31827) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1101d1)) (.fork (leaf 0x1021f43a85d) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b452885) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15687c)) (leaf 0x1aa33462885)) (.fork (leaf 0x10a175) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3105209411021441004) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c45682d) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14e86c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722844c897) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021fc3e879) (leaf 0xd259d244))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023f46e87d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1f22043c859) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x15626c4788b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x64048)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 46 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [75, 80, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x144858)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x10a131) (leaf 0x20238450861)) (.fork (leaf 0x19a2b446885) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x173ee05be)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1de1fc37867) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a26c4981b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x14621c42883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1d62b45582b) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x157ea8290)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf21a432829) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2644a815) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35469895)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18ff1862e)) (leaf 0x1ae32463887)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3185309611021c41006) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1622bc5388f) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 55 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x15069928c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a626c4b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e234464851)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23d4748b9)) (.fork (leaf 0x15a2a452825) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x15587a)) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1942a835) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11719b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x18a23442805) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14d86a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0xf21d434865))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2644b817) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c23646b899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1622a444829) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21d434859) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd214424845) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13623c4688b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x5d03a)) (.fork (leaf 0x1822c454831) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14be9028a)) (leaf 0x1722dc53897)) (.fork (leaf 0xda1a432863) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1ce39471863)) (.fork (leaf 0x16224447889) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1e2384688cf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x153876)) (leaf 0x1822e458841)) (.fork (leaf 0xfa1e43a835) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17626c4981b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3846e8db)) (.fork (leaf 0x12a23442883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1622b45582d) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14b866)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x107169) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1161fb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x63e)) (leaf 0x1ae31c43847)) (.fork (leaf 0x1021e43b859) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x17e27c4d88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444885) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x2023e4788e1)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 44 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(finish h)⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1546a128e)) (leaf 0x1f23045c899)) (.fork (leaf 0xee19c31847) (leaf 0x10218420821))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x13225449885) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23645c879)) (.fork (leaf 0x15a29442825) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15787e)) (leaf 0x1ca31442845)) (.fork (leaf 0xf21dc33857) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1131ef)) (.fork (leaf 0x13a26c4681d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3746685d)) (.fork (leaf 0x12e23c44887) (leaf 0x12681c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2b44682d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f86e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22e44c895) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc3c841) (leaf 0x123816))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1762b4558a3) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1181cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c888))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10f1f5)) (.fork (leaf 0x1c22844c891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746c8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x129822))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf3)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 46 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x145e84286)) (leaf 0x1722d459835)) (.fork (leaf 0x380400610bc17028020) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x106131) (leaf 0x1c236468861)) (.fork (leaf 0x15a27446885) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1f43d83b) (leaf 0xbc571238))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1736df2a0)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a26c4988b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x1021e430841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1d62b45588b) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1576a7290)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd219c24829) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2744c895) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe2043f87b) (leaf 0x120890))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15229c51887) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x158900)) (leaf 0x19e32463847)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14e25c47887) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x14f69728c)) (leaf 0x1722dc54899)) (.fork (leaf 0xea19431845) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a625449883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1e2384688c9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc5c879)) (.fork (leaf 0x15a2a452885) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1816fb2a8)) (leaf 0x19a32462885)) (.fork (leaf 0xfa1d432835) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23bc7386f)) (.fork (leaf 0x11219b) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x14a25446885) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1da2b45582d) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1656c3298)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1ac3184b) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a464869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x122894))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x15229444829) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b234464849)) (.fork (leaf 0x1021e43a859) (leaf 0x11b886))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1151df)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x54028)) (.fork (leaf 0x1e22c456831) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 51 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14585a)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1c619c31823) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760d419823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x12223c46889) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1181f7)) (.fork (leaf 0x1c62cc51883) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a6ed2a4)) (leaf 0x1822fc5c841)) (.fork (leaf 0xfa1e43a865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f636c6989b)) (.fork (leaf 0x14621441803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1622b45588d) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x15e6b5294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x121892))) (.fork (.fork (leaf 0xb215429845) (leaf 0x110a1f)) (.fork (leaf 0x16e29c43827) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x2bd)) (leaf 0x1ce35c63887)) (.fork (leaf 0x1f21e43b875) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2844f88f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19224444885) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1de2fc5788f) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(start h 6 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x153ea028e)) (leaf 0x1822e454899)) (.fork (leaf 0xde19c31847) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635469853)) (.fork (leaf 0x1fa2043e86d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x16a2b452825) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x188f0a2ac)) (leaf 0x19a31442845)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2944682d) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x16c6d129c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22e44c897) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a23445885) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x70060)) (.fork (leaf 0x1762d459833) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 46 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x148689288)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1c619c32863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x400708de1b034050060)) (.fork (leaf 0x19a2b44e88d) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x176ee62a2)) (leaf 0x1101bf)) (.fork (leaf 0x1de1fc3782f) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x14622c42883) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x105159) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x15aeae55a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21a424829) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225442815) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3785f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2a453887) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2b5)) (leaf 0x1ce32463887)) (.fork (leaf 0x10c177) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x19222443885) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x2023fc788c1)) (.fork (leaf 0x1de2c45788f) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14785e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xde1a433863) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1e238468851)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2a452825) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x184f022aa)) (leaf 0x1ca32462885)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1422744d88d) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3105209411822042804) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1da2c45688d) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x168eca29a)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f47a87d)) (.fork (leaf 0x1d22e454829) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1021e434859) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xd216428849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e899) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x43)) (.fork (leaf 0x1e22c454831) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x14ce9228a)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd219431845) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a22c44888f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x17def42a6)) (leaf 0x2023045c841)) (.fork (leaf 0xf21d432835) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11a21441805) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x161ebc296)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf61b435863) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22e4548a7) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a232463889)) (.fork (leaf 0xf21dc34859) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226448889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023e478881)) (.fork (leaf 0x1622b454891) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 66 [65, 70, 2] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x148860)) (leaf 0x3703e0600b916c2d054038)) (.fork (leaf 0xce18c23827) (leaf 0x620b414825))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de39c718c7)) (.fork (leaf 0x13a25449885) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa1f43685d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x18bf102ae)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xf21dc2b837) (leaf 0x119802))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1181ef)) (.fork (leaf 0x1ba2844e88d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x18e23c44887) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x16fed829e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22e450899) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f23846c859)) (.fork (leaf 0x1021f43c861) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346284d)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1161f5)) (.fork (leaf 0x1822844c821) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1c237468861)) (.fork (leaf 0x13a24446885) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x7f07e)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 92 [91, 90, 96, 84, 124, 28] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3600680db8022036e09780db9bee036e6f380db9b26036e06d81399b3a04e66c581399b1a04e66be81399ade04e66b381398cda2f8a06dc13101b7003406dc05901b7038406dc11101b704bc06dc13301b737dc06dcd9301b737e406dcde101b704ec06dcdcd01b736cc06dc0db027334ac09ccd3d027304e409ecd4d027b35746b8413b9bce04ee6f2813b9b7604ee61c8dbc8273016409cc0e10273044409cc1330273379c09ccde5027336cc09ccdb50273368409ccda30273366c09ccd890273036c09ccd2b027334f409ccd4d0273357409ccd6d0273359409ccd670273036409cc6ad17c9036e6d180db9b42036e6f380db9bca036e69180db9a4a036e06d81398d5e2f92006c131001b00346f141319baa04c608a8dd6801b0034098c12f02630044098cdd10263374c098cdbb026336f4098c131027335bc09ccd8d027304d409ccdb3026f368409bcc351b4504d66c98d9c826336f4098cdbb02633594098cc331acd00460978011802235d2097c12f026304cc6af412f825e04c60888d4e825f0384097c1311a7d003602c800c81c30164070c12f1a59016602c80e18216346202cc05901c300a4070c12d01c3340c070cd0501c333e4070ccfb01c333ac070ccd701c33344070cc1719a5003600680e1825e038609880e18022038609980e1822203866dc80e19b2603866ce80e19b6e03866d180e19b42038669680e19a7e03866a780e19abe03866ba80e19b1a03866b780e19ae203866b280e19ace03866ae80e19a9a038669e80e19a56038669180e19a4a038607081358d662f92008c011026b04cc6b04011802204d60888d50802304c4008c0111a8104c60978131826e34c2097c12f0263042c68d412f80b204be09a8d0880b300a402cc13119d900a667280298212339a006c00d0053364c6cf400d8052003609b800d80220036099800d82220036085800d826200366c7800d9b2200366bd800d9afa003602c800d9a360036698800d9a8200366a8800d9ac200366b9800d9aea00366b3800d9abe00366a7800d9a7e0036696800d9a320036006812f99da04be681812f99f604be3378be2801b3394006c00d19cd016609a80598262016668380599a12016667d805999da016602c8ce6805304bc014c13300530444014c011005304dc014c10b005304d4014c131005304b4014cd77005335e4014cd6500533584014cd5100533504014cd2f005334c4014cd230053346c014cd0700533424014ccf9005333bc014c0290273334466b4137821604de09c8d1c82173444085c10b1a2504be099812f825e358a099cd550267000c6ab412f822204be0978d5282233514088c1111a8d04be008812f825e350a008c13d002304e4008cd33002334d4008cd2300233474008cd1100230044689412f825e04ce09e8d36825f04cc097c12f1a4104ce09b81338266343a09bc13b026f04dc67b413b827e04ee09d8ce2827f436409fd0d7199d04f6097813d8272347a097c133025f04bc6864133826e04ce0998cf4826f04ec09bc13719c104ee86b813ba1aa333209cc12f027304d4685412f826604be0978cf2826704dc099c13319bd04de86a8137a1a6332a09ac12f026b04c4678412f826604be0978cdc8267434c099d0d1199104c60978131825a336a097d0d1025f433c663412da19e04b68668cc482574244095cbf92119002e0058f568253002c7aa412780163d4a092c00b1ea1048e7a7800b97de3d2a004c009001731a4005412180120486633800a800f0024003cc6500150016002800798ba001a08fc005023f316c003411d800a047662c80068237002408dcc3d0015000e00280039862001a000c001000730b40014119800204666158002822b000408acc29000504460008111984e000a085c0010217308c00141098002042660f8002820f2fec083cbf1181504165fc810597de3022081cbf102072fec603410197de04065fc8c0481ff29c400540fd94da002a07dca6b001503de51e800a81e328e400540e7946e002a072ca350015038e513800a81af002c06bca250011035600580d594460022068c00b01a3288400440bf801602fe50f8008817b002c05eca1b001102e64cb8006816f264c00340b59316001a059c963000d02be4af8006815b253c00340ab928e001a054c007015324fc00240a7800e029e49e8004814b001c052c9390009028e00380a3926e0012050c9150005026e48780028133243400140979216000a049c7d7000502463e98002811f1f44001408d8e2a002a045c71300150226387800a810f1c3400540858e16002a041c70700150206382800a80ff1b7c001407d8daa000a03cc633000d01ce318800680df18bc003406b8c5a001a034c62b000d019e312800680cb187c00140638c32000a030c6170005017e2f9800280bb17b4001405b8b82000a02cc5bb0005015e237800880ab11b4004405388d60022026c4630011011e2308008808b10fc004404388760022020c427001100fe2118008807b002401ec417001500ee004803b8822002a01cc3a1000900de1b9800480670dac002403186d20012016c365000900ae1b08004804f0d640024025800a00961a7800680470014011c34d000d00860f08000803f04e4004401d826e002200cc1050001005e046800480270214002401180be0002006c0450001) (ReplayFast.packedGroup 6 0x4b6014812d99fe04b667d812d825a04c65f38131826204ee5f0813b80a233e2098c01102630384098c09f026304cc098c11102630164098c1390263042c098c029026333fc098ccfb02632f8c098c5dd19f104b6008812d81c204b604f812d826604b6088812d80b204b609c812d821604b6014812d99fe04b667d812d99f204b62f28be280230044096c12f025b364c6cc4011802204b66fa812d82f604b66f9812d82763722014c029025b04b4098c15102633304098ccbf0263054c098ccd102633044669401182620046008816b82ce05ae6d1816b9b4205ae0b582939b760a4e61a8dbc85033a44140c7e71d1d034e14980d397d6034e069828197da0a06791828185023c82149c293054b2ffc152cf23054b221479040d39e46034e0698f2085273c8c149c2931e410a8e7f982a3823a3fd214fc29f05472fd4151cbf7054726ac812429f853e0a8e5f282a3a04a0a8e1e39022853f409414fc9bd20450a6e829829b800e415214cd065053307848314295a0d60a56004906c851f42ac147d0ad051f0a3c148cb4b17d50a3e856828f846642aa146d093051b078c84a428ba1360a2e0e4909c850b3d64142c8a91eb50a0e0b481a084ff2fac13fc69b04ff1fd40fb427b800a040a13bc4ff04ef12e4130426fa17a4302136c4b909fd09ae5fe826b897a13ea134caf504d314ec5c2426784ee2faa132c1091805098e0f08ae084c3072412e419985f2066660a819883c3298c0f0c1e117f9097e085813884bb2eec5ff425b9eb2096e45b8f5a84af3dcc12bcf7504af0b4c12bc2dd180100ce019825684ab2ef45ff4251976e2ffa127c9271419092e3f3824b8fc60aba064c0c3019303240804175951e05d64908adc82d305d40b4c1690209034e14880d390ea2faa067c0cf01a7034c080424982de09260b98c00848f190c123c7f5102d09065f082418b6e090663a85b0847f2b8c11fcc9515b508f61108258847729f40834239924208e64978045863e2fd200ecbe1003b00d400ec1ef003b0074022c045020908de5708237994e2b720dec9af037908d63688be484672d14119c51717fd08c659f823194f22e12117c32117e907260e4822f89822ff2116c257045b1fdc116c22117d508ae27c8bfc845309d45f5422792422fd20cecbff033b0a1c0cec4b9033908964b8822592ce040a111cbe504471b3c111cc770d9903d607a8be484370a1c10dc27d04370a2410dcbff04372fac10dcb431775086617b8bf2842f160415442159542085654c810684272fdc109ca0d0427283c109c9a90427272408142119566084655b8106841f2fdc107ca0d041f32cc50a420d954e083654f810684171e0c43441a183422f9a101c203200908261019006840f080c804420184024182102cbe5040b2674102c68f0d99080e7ff8203823e4002100d05b0403048482e41d38f06074a0f2c1e5203907f60f2901e83f7079481040ad97ca02b636480ad8d9a02b605681fb80ce040a0fcc007085907de4338bea83e319040f8c655020503ee3de80fb8f8e03ee07d81d28347068c5f340d38d22034e0698bea83df0bf45f941ed923a28320f5c69b03d71a7c081402d97fe00b601681eb806215aa0f4c00703d311f421641e79336079e4d3810283cb405c0f2c0052031078e57a8be8835b1e340d641e188a607865348be683b726ac0edca9716f907664e6810281432f9c050c145014305a40a3409197fe02465dd80919772024604880a18142300a0eacbb917fd074e3bd8106822f045c0e9c6f317c907464e18102839f1df40e7c787020d07365fb81cd938607364ce8a1283932c140e4c4c717fd071e53381c7924e2b620e2c735038b1c7c08341c3941e2fda0d5c1ab038706c408241bd97ca06f64d881bd935606f607c81bd80f62fd20dac56d17fd06b63c781ad835a06d608381b5824204120d3c77f034f1c7c3e2419d8ad62ffa0cdc17504b106661808bf2832f432486d400180023f620cac0011fad064e0008fd4832300047e9411982323a320c7c1191d15063608c8e8883170464743418982323a120c3c1191d0500360068e1a81b7036c703418581b638120c1c0db1c0505fe06d8e0082fb036c6ff4131826237820bdc1311bbd05e60988ddc82e304c46ed416d82623762008c0111b9d05ae0088dcc825f04bc6d84167825e36ba070c0e11b0d05960708d84813f027c6b54163813e35a2099c1331ab505860998d58822304446a5415f8222352202cc0591a7504e609c8d2882bb04e4693410b8216345a0abc10b1a2900a60148cea82ab00a4674412d825a33620a9c12d19ad05468668cc282971fc40a5c7f704b1052613e8258828f069c5f341438e92050e3a88106827f2fcc09fc921027f24bc09fcbf5027f0ae417b413d935e2df209acb43170100067e6800180023f3a08cce7f023304647404011825e00466da8011802204d2097c0e1025f04bc09e4011825e00460088d8c81c3027c070c0e11ad904be070812f825e35c204fcd65013f359c04fc09f027f2f9409fc64b17c5027e04f813f97c204fe3278be2827b362409ecd931b350386070813d82663572070c0e1027b04446a640e180b203860708d3c80b304e402cc0591a5504e669181399a4a01de03b81398c222f9203bc077027318345f0400d81b600360068e0881b737ec06dc11b1bf9)) (q (ReplayFast.packedGroup 6 0x61a178cf0b030d05f6784817c85df3c1c0be416d9e0a05b2069cf0302d9027e04f80d285d73bfc069409f813e3c02173cee905e90b9677382f485c73b9417b42e19dc60bda16fcee105f10b6676f82f885ab3b7418842a39db60c4214fc29f062d058e76b8316813f027c0b1429f9db2027e04f8ebc85373b0404fc09f1d450a6604f8ea6823339ec08c42959cfa04620b0ce7902c10a4673b816082bf39d40af428d9ce6057a0aece7102b90a2e737815c82af0a2c0ab41559cd6055a04fc09f02a90a2e736809f813e394a140ce57013f027c71c425f9c7a027e04f8e208413389404fc09f1c1d081e04f8e12830b37c40c241839bde060a0bfc20702fd04ce6f5817e813f027c0994207813e37b20bdcdcb02f5080e6e4817a82f3371c0bc42019b8a05e20b8c20102e104466e08170813f044404f42019b8604460888da481c304446d440db81c2036a0b2c16501b504466ca8111822235fa0fec1111b0500a6014825e832f431c0cb4151997e05420fdccc102a104ae145812b82560a320f2c29503cb0a640f2c20103cb414414d418f831e0b7a0c6c18d05c1062e0c5829e831f063c0fd418d831a07f20c5c18b03c9063e0c79014831b0634809418b831640420c7c18f040d06360c682088317062c101418f9fe20b8a0c6cfef05c9062e7f682a283130bbc16a418785e20b9a0bec2f305d505b618082fe81a70c0c06941639daa0c2a08cc11905b105860c782fa82bf063417e415d83160c620abc1890635055614081559cd2061a099cde902f9027e6df816c80b3016404f41118222058a02cc059026504460aa816080b30164088415582be055669c815582ba055667e815682a305540a8c15119a908ce119829084ef0b2c5f9421384ee2ff20e6c1cd04250d763238be8848f091c5f44217842e2fb209fc927027d001600283a484f309e45f5427384e62faa08ac1150dc90d6e4318bea86b321945f54325864a2fd21abc4f717f90d565da8bfe86a71b3c5f241a5834a2f9a0cfc19f17cd0d464348bea869f28445fb434d94262fda1a5c11b0e310d260018636868f04242e5410d822a0432138c27117d50d160038a3285630ac45f642af855e2fb21a1c4fb17f90d0627f8bfc85530aa45f642ad855a2fb219fc6c917c90cf62db8be081f303e45f2433b8d022f8a19cc81717d10c8e1918bf4866f04741b1432986522fd2193c32717e906de5068bf6805f00bc5f041ad836e06b2044cbeb0113021c044c08910d10cd65fb833597020cd65cb8a16866717745f1433192022fd2197c27d065f0a1c197cbeb065f2d0c5ff432d84fa0cb6143832d97d60cb609a8bfe86572aa4195caab18050c864188be8863f2f5409e431d8fe208b2014c02919fd0a061408e9286370a0474a431985023a5a18bceeb1ddd0c467758ef086173bac77643039e263c5a180cf131e31034e0698f2685ff034c79442a385463fe214fc29f20510bf61408e9885f70a0474d42f99dd63bca17bceeb1de90bd67758ef685e73c4c78d42f19e263c72177cf131e3d0bae0698f2a85cf034c79642e585463fea171c2a31ff90b8614f902a85bf0a7c816429b8536416214cc29920d10a5614a907085b30a0474e42d581a63cba147c28f216100460088e18851b0a3484c428b85164282006c00d1c650b4e3c582d38efe041a13ac0c904e90b4627e8bfc859f1cf4167c723020d0b365fb82cd92f62f8a165c98517c50afe54582bf8fce2b62029cbe300a7323402942b380ee0ace30382b385562f820f8c6c903e31b340f8c0b703e103fe07f8106854b25ac0f340538a56014e292805397fa014e1c58053839e014e5f3805398e2014e27b805389fa014e228805397ee014e5ea805380a60a965bd82a593f60a964f582a5854a2b62029cbfd00a70e2c029c52b00a71494029c4f700a72fdc029cbd500a71144029c4fd00a7073c029cbe700a731c4029c05305672a2c159cae30567098c159c9f3054b0acc152405397fa014e1c580538a56014e292805389ee014e5fb805397aa014e22480538886014e638805380a60afe5f582bf8a0e0afe28682bf97fe0afe08282bf82360afe10a82bf95060afe5c482bf95e22fa2029cbfd00a70e2c029c52b00a71494029c1cf00a72f9c029c7e100a501be034806f80de07da029cbfd00a70e2c029c52b00a71494029c4f700a72fdc029cbd500a71144029c44900a7110c029c4fd00a7073c029c2bf00a72a2c029cad900a727cc029cbf700a72f54029cc7100a72844029cac300a72484029c92f00a72e24029c05317d10b0649082c197ea0b0603a82aa80a72fd4029cc7100a70acc029cbe700a71494029c52d00a714bc029c72500a72bc4029c4b900a72ffc029c1c900a72ee4029c21500a721cc029c11b00a704b4029c2af00a70414029c1d700a7014c19142bf99162f8a159c55905672ffc159c1c905670a245dc42ab92420aae11c82ab85722fd2153c689054f1a3c08142a58fde0a963f482ae852716cc5f041cf97fa073e22784f682d726ac0b5cbc51701054e1828153861a300209dc5f902771f0409dc7bd02771ce40e7403597c200d60178035981e00d209cc1c717e504c65ea8bf6825b1dec3e2410b819a040206dcd931b310036006801181b60046008810b81c2042e04f810b8266042e088810b80b2042e09c810b8216) (ReplayFast.packedGroup 6 0x38dc006ce35001b003409bce1d026f310470f40db86f2036e06d81379b7a04de6dd8137826e059a1e4cfb707930f247dc43f5a0160fd61fa83f797e60fde80683f7853e2fda1fad00b07eb0b2c80643b9a0ea0ee65469072802300440adc3f502b72f840adc3b902b72f9c0adce0d02b7056c70543f59c1a0fd639d8e0a8773382c1dcc72b1c190de65f1837999f60de667c837986f20ee62f28be6801b38bc00641678606059a1b1c36307730ee45f94147834a051e6108146835b06cc0d6c1ad17d50fce629834087e335ec1f8c0b11af90fbe1bf810085873d64161c2c31eb509d613a8bea83f311340fc432385020552017cbe1005f0ae4017422f845e0c8e625832284bb2a8412e43ed9b460fb634d8da087d70d641f5c07906a10e4e1c98bea83bf01ec0ef439383a60d4207dca9301f703ec1c9c72107250fa64e98c0287cf12f412c43e58c0e0f9639987bc8767112c1d943e397ee0f8e1a783e3994a0d32111cbe50447181c111c22307c70cfc1f1c0b707210f865f283e18c0e0f86328833e87bb2b741eecb97069d0f6e15d8344878f0f1c5fb43d99eea0f666278f7287af3d641ebc2c91eb50f565f683d58af60f5614382ac87a709f415643d183920d0a1e7cda3079f1a446d0438981a60e2672c838985460e261c48ec2835b39440d6c1ad1c9d0f3681783cda0620f2e1f083cb87be04021e4cfa3079331547d043c793a60f1e374834e877f02ec1a743bd817603da1ddc1fb077716540a843b99eb20ee64588f5a876f041c1dbc215076f292c57143b59f460ed67d083b5862a0ed61848c008767111408240f781ee09421b8c37117d503de07b81d4876327b412a43af949a0ebe52c81068287387c0a1c1431c390eae10a83ab9612095216bcf7505af0b5c7b943a987420ea606480f8874f07ec1d3c59702a109c60648270874b085457043a393a604521d0c3af07430f0c08043139f460c4e1898fa0873b1a4c1ce439f93622fda0ebc1d7073f01d41cfc73317c10e76067839d8d1601c608f810280db01b4038c07118010e6e5a18b84873340bc1ccc9d52061011e023832683af01dc0ebc1d70f790e5e1978b84872b02ec0ea439394fe0e4e5498106861f3e8c187c30f1f410e4631f83918ca6040a120c59304810e3e5f2838f82060e3e153838f8c7e08d21c6c27d17d50e2e349838b8d16040a1c4c28b1d510e1e095828e847b2fd411ecfb9047b08f41b1cf5906c70aec7ad41b39ca206ce0d98e4e856b2fcc15acf8d056b0ad41b1cf9906c73d641b1cfaf047b3d8c11ec2fb047b3e0411ecfe5047b3e5411ec363047b3eac11ec1e5047b0be411ed047047b3f8c180414b829608f611e8bea83f30adc0fc4383856a0cda0ccc19917e50e065f283818c0e0e06322833e86fb2fdc1bec0bb06990dee728837b85a6393a141cc1305070564141437999f20de60288cfa86ef3a7c1bbc2211d41083683e820d841a41ea0e8ce1f03a305dc70e40bb93920742058c0bb016302c408043658f8a0d9609683648197368c065c0cb1b410b6e7ba82db85b63dca1bac72106eb1ce410a433d8b9a0cf2129c16904a50cf65f0833d85260cf663d833c86e708545714211a0fa0846108907a86e3041c1b8c7f306e31dec1a8436f952e2e221b6c08b0f890dae83e836b955a41ea163c2c703f10da610a8adc86cf085412843658f06041a1afc65902050cce7c283339f020cce1af83339f320cce7ca83339f5e0cce7d5833385f60cce17c83339fca0cce7f1833386c60cce1808333a08e0792175c04f17c1014602882eb86662f8216ac09505ab0274080429f87160a7e4bf8bfc85373d7c7bb41239ebe3df204fc09f02450a661758122840f081c16a41639d7e058a0abc1571d4905560aa8ea4850338ec72a425f9c76396a104ce111c4504ce7088e2880b301640994111822204ca04fc09f04130a7c103c29b040f0a640abc15702ff0a040bfc25f02e308240b8c20702e305fc02cc0e102e100a6014805882cb00a40b240db8052036a181c0290605027e014809e853f00a414f429b80520a6a14cc0290531055e0148156850300a4140425f8052097a104c0290411081e014820682ff00a40bf4171805205c20fec02903f9038601480e0825f2d5c4e040db81b604ba181c0db1b5505960b2830283fb07f46d3405980b2369a181c0591b59038602c80e0851f0a3c85b412ba10204aa0f2c1e520f1063e0c7830285ff0bfc1814363831e40ea1b0c2ff207500067da800085fb3ed417e435f9f660bf218dcf891f390c667c38f9c85ef3e247cf400b80163dba173c2f71edd0626173818885e70b9c17942e585ca0bca18bceb51d9d0a5675a8ed08233399408c42039cca0a52006c00d1c9905ee0068e4a82cf059c0bd412f825e080a0fec1fd1b2d016602c8d96862342ec860415199a20542185ccd302a107ee66881fa831b334c0fd418b831a062a181c18d20790c060c690368317062c81c405980b2360206dc05901b507f602c81fc851f42a4147412ba11204aa0f2d04b03c9063e7f4818e85ff3f9c0c740019f96000217ecfc9000106567e3819485f73f140ca41939f86064a17ccfc1032506467de819080173d2400542f79e8e002a094cf4502510bd67a18128824f3cfc09341259e760492091cf3702450626788818885e73c3c0c441879e1a))) (q (q (ReplayFast.packedGroup 6 0x116e12d8f6a88b311047f1445788823f9222ac0db1c55114e842836a87e7013c0d14017892e005e24c801784a6005e0b48017802e04020acc14502b3056408243d987e60b420cccda30333032c1ec40e58fce039607282be806f00dc0cc445192f611464c08451839e2fca1dfcbf7077f2f341df4433881610ce642833884071104101cf8504073e04101cf9b04073ebc101c2fb04070004101c18f0407080c219cfe30867107c219423b950e08ea226c92703850fee5fb83fba07e0fee1cc80878882021a1bbc0db06ef111c1bbc28506ef096c1bbc44106ef38ac1bbce4306ef39741bbc28d06ef3ab41bbcec706ef0b641bbc16506ef08041bbc18306ef389c1bbce3f06ef39641bbc28b06ef3aa41bbcec306ef0a8c1bbc17d06ef049c1bbcf6706ef2fac1bbcefb06ef032c1bbc0d306ef00a41bbc12506ef04441bbcf6306ef08241bbcf8106ef0a041bbcf9506ef05541bbcfb106ef058c1bbc00106ef0a641bbc12306ef3e44043cfad010d030e5f580c3818608a21b1ca8b06c72f541fe41fd98c615c2006c011001b07f4006c00d06c70e3c5f5400d802200360fe800d801a0d8e0d98e668023036c008c01106c738ac1b1c3fb06c7074471a428586ee2fa212dc28504b72fcc12dc36304b7096c5fa41fd9cc207f2224c19f089302841d940db81b6111e6f38447822e3792161c16505870804161c179058736ec161c0cb0051096e12d82c385862f8200dc30b0037006c0c64445a05e11160ec903087b31a7c5f542119cce08460d98e5882573e14095cf9902573e6c095cf8b02570f647bf410b8882042e06b810b81a2042e108810b86f6042e095810b8502042e0aa810b82c6042e14c810b8246042e7cb810b8536042e7d8810b9f5a042e17d810a83db2fdc0f6c97b03d903f607e81068887045c221c2cd03d90b2645882c8810b0234042c0850f89020e3de808381061f02220cfdd088308f47ed443f851210fe19781d4887b0ae41934439889e10e209cc7e70273113c09c443b88e6041221cc92717e510de5f28437821e10de06080f8808f011c02244358fce10d63f182a888673dec219c2f908673e5c7d5443183c210c6596835687a70f4c5f6438997d60e2677c8389871e0e22215cbe5085726b4215442f819210be287822885d701dc175c607005f0bac017442d924206da209cbe70827013c20940fb80ea03ee03d80fb97c203ee03b80fb81f610b61fa842d83a61f02215c60f067d10a65fe8429889e08aa1b5cbff06d70c441b5c36b070d109e4c08bf6809b2fd4026c04d084f015c1174425950e1f12211cbf708472f54211442188422ffa211cbf7084726bc127c24f17ed10861c9842195420982079c07701e5024e0498c0281e726f4079c0f3067d015613c805580aa08a2135c26b0209107e7c6841f87b23e2a20ec233170103960728adc883712fc20dc37f068510665ff84199686106609a84198ef610664f780fe882f266c20bcb41170110565ea81c6880f101c5fb4413889e067a08bc11717c5104648d817a86ab2ffc1aac32b06ab300c1aac9cf06a900460088e4887f7004472340db81b60fea207c9c7081f272c601440d84420ce2205c73717d1045e37f8117822e2fb21d4c3a917c9101e2c0840684f709ec5f641d78fce075a141c28317cd051e0a38be6874f0e9c5f044098442099a085c2f90215101e2bd840797fe101e5ea8407951204d214dcf9105373e4c14dc29b1f1907664e281d8850b0d8c142c28517e910160f184058a5610161198b8488072f94201c6f1067d10064188be285373e2c14dc3d90535064e03b819380f61ef2085cfe3031d0316062810a810f0654043c18f010f3f8c043c2f9010f064c043c3c91f4d02060408087810e1f121ffcbeb07ff2d0c1a840e381e2038e071810687fb26bc5c043f580ee0fd603d83f580ea0fd63de83f58e722f82018c357006300c41a043d783c60f5e575834087732fdc1dcc9af06990c8e069832382da0c8e77d832382c60c8e1c783228307060c1fe42c985922f821c7ce51071f1e14727418f9fca063e0c7838f86020e3a1c8c051033d0d8e1eb836386c62f821c7d04703c90de65ff837996860e521bbce9f06ef3a841bbc37706f31fdc5f540699ca201a672780698f0a01a60e08bea80cf01a4033c06706750cce25e834081ff03dc07fc0ff04a109664188be284170a24105c32f041709f4105c3710417082c5f54017802e0962032c06300cb01943de42b58176095213dc32f055d02c632e80b18cd602c613d80b0840b081415acbe5056b0e4415ac38f056b26a419f423d925e2fda101c3b904070fd4199418b8772062e1fa82b482ff0ee40bfc3f5047905c61fa818a82b70de40adc15b02fd04660ad811986f205c2006c00d023107f6006820280530de4014416586f205920c2c37903f903861bc80e08267056c099405986f2016206dc0db03090c0e1bc830285ff0fd417f420782b6081e1bc8206831f0fd40c7420982b608220f2c3b903c90d861fa836086030fd4180409f86f2027e0ad809e82af0de40abc15b02ad0ff60ad8e1487f7056c70b4011802238c20f6cbf703db26ac0f643a595160e921fcc7e70f890fde5f283f7854e0d4a1f7cbc317fd05ee3c0817b8eea300a0b3cbfd02cf073c0b3c38507dd04de5a48b80801b0044006c17b001b) (ReplayFast.packedGroup 6 0x5fe77d817f97d605fe065817f860605fe100817f830605fe06d817f9c8605fe231817f852205fe22f817f9d9605fe170817f85e205fe17a817f88b605fe713817f9c7e05fe72f817f851a05fe230817f9d8e05fe16c817f85de05fe093817f88ba05fe7c2817f9f3205fe006817f85ca05fe173817f85ee05fe1bb817f82fe111e08e83e99af60fa66be83e9888e0fa632e8102879317e41e4c7810f7d02464e98091939e02466018091811e02421dec5cd077b0d7c19d41859b4206161f684648157364c0c2405b97c2016e5fb805b85fa016e0db805b8386016e4e7805b9806016e2e6805b8676016e02d80ab8cb202ae14980ab815602ea1bac92d09590bf65fb82fd93a60bf637581c282770dd409dcac902771ef409dc601027704ec17ecaab05fb2aa417ecbf705fb0bf41dec6eb18050dc63e2837186ca12d21b6cac906db0db410a42fd97ee0bf656482fd958e0bf655482fd95560bf609d82fd87d2070a03acbe100eb01d4017400185fa0006000837187923eba120cbf70483273c120c917038504be1b8812f87d60ef205ac24117c1025e11e80979702025e12a809791fa025e04b80b5816a04be498812f937e04be0978932896b0b4c13344b3924e12ce52b8ad8896326ac258c92107b912be10a8236895b246c601417f9df605fe006817f802205fe148817f88be05fe765817f85e605fe173817f97d605fe065817f860605fe100817f830605fe06d817f9c4e05fe722817f9cba05fe146817f88c205fe763817f85c605fe178817f85ea05fe22d817f863605fe7dc817f9c7e05fe72c817f851605fe234817f9d8605fe16f817f85de05fe093817f88ba05fe7c2817f9f3205fe17e817f97ea05fe151817f86ee05fe069817f87e205fe092817f861e05fe7d7817e893b249c24e44ab8f8212ae63c87c486bf198c1af44a997da12a65f484a9905a2f8a24ac7c5092b214c19c42798b0209e6248827995160e6a044c3510113022407f41af846606be2928b84818f031c0d7c1af04f1065617d8195832a12561e48faa87f726ac216419987da066216bcef905af115416bce4305af118c16bcbeb05af0e3c16bce5d05af058416bc45f05af3b2c16bc2e105af0bc416bc2f505af116c16bc3cf05af060c16bce2705af38fc16bce5905af057c16bc46105af3b1c16bc2d905af0bbc16bc12705af117416bcf8505af3e6416bc00d05af0b9416bc2e705af0c6c16bcbf705af0e6416bd03f05af0d8416bc12505af119c16bcf8105af11ec16bcf9505af0a6416bcfb105af058c16bc00105af0fec16bc15505af3e4416bc28105af3dec16bc20905af0b5c24ac4950221129e5a18b888927124c5f444a389462fda252c96b06f9128e4bd824e894306e4250c1bf0943095c185449f97ea127e7dc849f876a080a24eca4b15b5126e1008182879f05941e7449588de00a2249cc8517c511ae235820889232f545fb448f88fa123e23b8168891b2f9c246c1a1091b067c246c14f02d104de4cd81368617097c185c28b061711a4185cec306170a8c185c17d06170c8c185c127061511161cf844587421116001837c87c702ec1f1436f93560dba1e6c3cd088b000c22243cf84020f3e0bc83cf9b7a0f3e1e7802888b33eac17cc2f908b1122e0888208818b013c09f40718d3e01c603880c4881310245f5444d97ee11365f0844d83ea11360a6844d85621136017844d822e11365f9844d92f61132244c1f5055d0eae1c28336858b2ffc162c77b058b0eac0e9428588720a12013c341004f009c115421997e608661628219870a0862242c2a50385003e006800f8606003e100800f8306003e06d800f9c86003e231800f8522003e22f800f9d96003e179800f85ce003e7c2800f85ee003e014800f8222003e099800f9c7e003e104800f84be003e145800f88d2003e761800f8546003e069800f824a003e233800f9f02003e101800f9f36003e7d1800f9f42003e23d800f8612003e14c800f801e12160b1848582b60552241cbeb0907120c13a437f897e0dfe1bf822a8907087c080430b88ba0c2e092830b9efe0c2e233830b9f2a0c2e7bd830b9f620c2a01bcbf3006f0dfc01bc03704550de65ff8379978a0de2240c427090325f4115401f84e6007e00f822886173e441fd401588d20056145801582ba0056733801583660a02007cbe1001f0634007c30b001f003c00ac015180111ee091847b9f2e11ee14d84759f6211d200dc01b17c111d60008086833336840ccc46f0333066403844658332040a0c8c19108c911c6093845c88df368c237c0c51b4111b6145846888d700a408844479af6111e3358d7c888312e411543d7824a119a1c9c1991b410e2625c83d6850b078456c425d97fe09761c9825d9612097212dc04f033d042e12d810b850a042a1b0c28507110a6e12d829a8307111c0c1418f8882063a191c2850645062e220818a82ff11040bf415b888e056a08cc4470231016622380588223111c088400b84b6002a17fc44105fd048e12d8122840f0a14103c447040d0c5e2208360813f0a1404fc447013d0b9e12d82e682af111c0abc28502ad05561428154801b003418bc285062d0a561428295801a0a52234c2851d51119e12d8f6288cb11047f040118022398206dc0db1c59118e0088e6288c30a14756445f850a3ac222ec25b1ecd)) (q (ReplayFast.packedGroup 6 0x4360c9810d86720436418810d905a0436114810d86e2043613a810d81160436090810d954204361c2810d870604361d2810d95ba043606c810d81e2043611e810d93f60436158810d9eea04360ff810c860b249c182c4af060b08dc182cad9060b1c7c182c36d0671090e25984ae82ff05a40bfc3e7020904ee15083a881c7078c071c1d101c71154071ced301c712a4071c46501c72ff4071ca8b01c71244071cbf701c70a14071c19701c74294071c57b01c71604071d0b301c7114c071cbff01c72f8c071ce6701c704ec071c0d501c70344071c0bd01c70484071caa101c712bc071c3a501c7038c0bfc3af02ff2b740bfc17502ff2fcc0bfcf8d02ff039c0bfcf7502ff38dc0bfc23d02ff2fd40bfc41b02ff086c0bfce4302ff118c0bfc29102ff117c0bfc29502ff05fc121cbeb04873bec121cbe90487032c121c2e504872bcc121c82d0487202c121ceb90487105c121c7c504870fa4121cf330487064c121cecb04870b9c121c2e104870c64121c2f104870bd4121c45b04873e0c121cf9904870004121c33504870ac4121c1ff04870434121c4270487364c121c2c3048700a4121c1830487389c121ce3f0487397c121c28d04871184121cec704870b64121c30b04870824121c111048736f4121c3e5048703145f0410d9f1a0436769810d9cce04360e8810d88aa043671b810d9c860436231810d8522043622f810d852a043677d810d85ca0436416810d9e660436173810d86320436765810d85c20436178810d85ea043622d810d9f0604367cc810d800204365fb810d882e04361f4810d97d604365fa810d97e60436142810d86920436378810d86c604361f2810d935e04361dc810d888a0436119810d97c204361be810d93aa0436027810d8572043610c810d80060436023810d864e0436064810d8202043613a810d82b20436186810d860a04360d1810d84920436121810c8693032c1a4c303069307441a4c4550693390c1a4cf8d06933b4c1a4cdbd069308041a4c1830693389c1a4ce3f0693397c1a4c28d069311841a4cec706930b641a4c30b069308241a4c1110693364c01443359da60cd6733833583a20cd622a83359c6e0cd6721833588c60cd6148833588be0cd614a83359df60cd6172833585ce0cd618c83359d960cd6170833585e20cd617a833588b60cd67c183359f320cd6000833589520cd65f5833581960cd6232833597fa0cd6545833589220cd65fb8335850a0cd60cb8335a14a0cd62bd83358b020cd6859833588a60cd65ff833585420cd66c9833585860cd6014833583060cd671383359c7e0cd672f8335851a0cd623083359d8e0cd616c833586160cd6104833582220cd66de833586c60cd61f2833581d60cd606f833584660cd65f0833580ea0cd6139833583820a0a0bfcbff02ff2d0c0bfc3b1026904ee0f1813b83a204ee22a813b9da604ee254813b88ca04ee5fe813b97ee04ee2bd813b97fe04ee1cc813b892204ee0cb813ba14a04ee2c0813ba16604ee229813ba07e04ee545813b97c604ee733813b892604ee5f4813b906204ee579813b95e204ee416813b901604ee402813b9c6e04ee75c813b882e04ee3e2813b8f7a04ee1bd813b9e6604ee1b2813b841604ee721813b801a04ee1f4813b85a604ee008813b97d604ee77d813b9cba04ee148813b85ca04ee146813b88be04ee173813b88c204ee765813b9d8e04ee170813b85b204ee178813b85de04ee17a813b824e04ee22d813b88ba04ee7c2813b85ee04ee256813b856204ee0f9813b83fe04ee0bf813b95ba04ee56c813b842a04ee09d8335810a0cd64b5833592f60cd633b833582060cd67c683359b260cd61a483359f320cd61bb83358d7636f20bfcbeb02ff2ffc0bfc41702ff2ff40bfc28502ff065c0bfd0a502ff42cc0bfc45302ff08f40bfc92702ff24840bfcbf302ff2fd40bfc41b02ff05fc19acdbd066b0d8c19ac3e5066b08cc19acbe1066b09cc19ac04f066b0864064417f924e05fe7c6817f97e605fe490817f86f605fe0e8817f9da605fe5ff817f873205fe733817f9b2605fa09dc00d02770b9409dc2e70277399c09dc01102770a4409dc45f02773b2c09dc2e102770bc409dc2f50277116c09dc4550277390c09dce5d02770a3409dc46102773b1c09dc2d902770bbc09dc1270277117409dcf8502770bdc09dc0cb02770c0c09dc07702772fdc09dc399027740fc09dcadd02770cd409dc39f027726ac09dc9af027710dc09dcbf502773ee409dcdbd0277080409dc1830277389c09dce3f0277396409dc28b027711a409dcec302770a8c09dc0d30277049409dc4670277127c09dc109027704ec25acd93001d12b600684ad9df612b617284ad85ce12b600884ad852212b622f84ad9d9612b617084ad85e212b617a84ad88b612b622a84ad9c8612b672e84ad851a12b623084ad9d8e12b616c84ad85de12b609384ad88ba12b67c284ad85ee12b65f584ad819612b66c984ad858612b601484ad830612b671384ad9c7e12b672c84ad851612b623484ad9d8612b615184ad81a612b609284ad88ce12b67c084ad9f3612b623d84ad853212b60b184ad82aa12b614084ad841212b608884ad9b7a12b61b184ad81be12b6119827288d719ac081446597c6119641a8be88647399c191c36106470c8c232c0cb08d5) (q (ReplayFast.packedGroup 6 0x5bc04dc09f01370c4c04dc1470137068404dc15901370ba404dcbe101370e9c04dc1fb0137054404dc3430137085404dc5950137072415a40879cce021e1c780878022021e148808788be021e71b808787d2021e6c98087879e021e0c1808781b6021e72180879cba021e146808788c2021e7668087852a021e17080878312021e17380879f1a021e0e880879c4e021e71f80879cb2021e145808788d2021e764808785b2021e0c3808785ea021e22d80878636021e1cf808797e6021e5fb80878732021e81f80879df2021e1778087824e021e22e80879f0a021e7cc80878002021e75c808785ae021e1b08087870a021e1c18087824a021e04e808788ce021e0c5808797c2021e7c0808788f6021e7d180879f2a021e14c80879f62021e043809b82c6026e7c8809b82aa026e7bd809b8502026e7ba809b8412026e04d80a18222028601480a19b4602866d080a187da028634b80a1854a043202dc0a100b7112402dc3b30505006e5f1801b8952006e232801b97fa006e2c0801b80ea006e6de801b97ee006e493801b9516006e248801b8af6006e5ff801b97d2006e20b801b95e6006e1f4801b800e006e3f0801b9c6e006e3f1801b8fce006e859801ba14a006e0cb801b8622006e147801b8732006e229801ba07e006e00d805b97d6016e77d805b9046016e799805b9cce016e6c9805b82ca016e100805b8306016e06d805b9c86016e231805b8522016e22f805b852a016e065805b8052016e088805b8266016e71f805b9cbe016e146805b88c2016e766805b85e6016e173805b95e2016e842805b9da6016e0e8805b84fa016e170805b8412016e158805b85e2016e12f805b8886016e17a805b8516016e7dc805b88b6016e234805b9d92016e16c805b85de016e093805b88ba016e7c2805b8256016e17b805b8002016e75c805b9d86016e151805b8646016e092805b88ce016e7c0805b88f6016e085805b8532016e1db805b82c6016e06a805b82aa016e1bd828080372f8c00dcbe90037208c00dc4a90037119400dcbfd0037001c00dc7e300373ccc00dce6700371f8400dce3700372f8c00dc581003701d400dcdbd00372fdc00dca8b0037124400dc57b00372ffc00dcbe90037105c00dcaf300370fa400dcd930037059400dc2010037060c00dc0db0037390c00dc46300370a4400dc45f00370e3c00dce5d00370a3400dc46100373b3400dc29500373ae400dcec700370b8c00dc18900370b9c00dcb43003705ac00dcfb900372fd400dc927003725ec00dc2fd00371f9400dc7db00371f9c00dc3990037065c00dd0a5003742cc00dc453003740fc00dc49300373b4c00dc1d100370b6400dce270037061c00dce3f00370bd400dce590037116c00dc28b003711a400dcec300370a8c00dc17d00370c8c00dc1270037049400dc45d0037119c00dcf85003704ac00dcf8100370bdc00dc47b0037080c00dcfa300373e8400dc31300370c5400dc3090037038c00dc2410037070c00dc9c90037061400dc0290037027c00dc1110037082400dc2810037055400dc16300370a6400dcef9003709f400dc2b10037043c00dc1130037092400dc05b0037043400dc01b025f0ecc097c283034904361e4810d877a300a02dc05b17c1038e5ff80e3826a038e5a180e395e2038e57980e3822e038e4f780e38562038e14480e384fa038e20c80e384a2038e54c812e812b2f8404ac60b012b2fdc04ac9ab012b1bc404ac6d3012b0f1c04ac7bf012b06dc04ac34f012b017c04ac975012b273c04ac0bb012b300c04ac073067901d65fb807592f601d6378842280b70f2402d400797c6001e003807590462fa2020c0bb0909001e254800788ca001e5fe80079516001e248800797ee001e14280078af6001e5ff80078b02001e249800781c6001e5f48007970a001e59f8007800e010603a804189ce0106182804197e6010602080958e6602560e2809597c202565508095809e025609f8adc80831194020cbfd0083001c020c07500831344020c0e3008312a4020c58100832fdc020c4910083076c020cbf500832a2c020cb7d00830e7c020c1af008315ec020cbff008309e4020cbeb00830e5c020c49300831034020c7c50083064c020c3710083099c020c19b00830704020c1bb00832a84020c10500832b74020c041012b00fc11c400781c6001e254800788ca001e5fe80078b02001e5fb80078922001e5f4800783b6001e5fa80079516001e5be8007873e001e0d780078af6001e5ff800784f2001e5f58007872e001e2498007800e025639a809589660256212809587ea0256206809597e602561338095809a02560dd817e80eb124403ac46500eb12a403acbfd00eb2a2c03acbf700eb15ec03acbff00eb0a1403ac0e300eb09e403ac58100eb2fac03acbe900eb076c03acbf500eb04f403ac49300eb0c1403acbf300eb106c03ac10d00eb102c03ac72500eb1ccc03ac075012b2f8404acc19012b025409dc09d027704ec209410d88ca04365fe810d89520436545810d892204365fb810d850a0436249810d8af604365ff810d81c604365f4810d8b02043613c810d872e04365f5810d835e04365be810d873e04360ed810d97ea0436182810d97e6043620d810d9d7204364d3810d832e0436852810da1660436229810d97c60436206810d8f8a) (ReplayFast.packedGroup 6 0xa36258816a813b2ffc04ec7f3013b1fd404e428b97ce0a2e0a68412850707a45fa41dd80ee07760ee87bc84f3311413942778a4a1072138cbe904e320b45f1426f89462fca134c1e304d32bac1ab424982562ffa110c40b04431cb40cf4209881a09d2101c22117d508061cf82018a7a2df20fecbc3095d07ee5e1839a83cb2fb40f2c3d503cb0fbc1cb41db97d6076e25e81db897e076e0d58270832f114c0cb41d986d6065a0e3c36b032d070613781978922065a0dfce5d02c106ee71380da833706540cd406b80d60a4a091c123053506e621c8340836b03b40dac341036b071c5f940cd860603360b280cd9b4603366d080cd819a0fc20d7c481067500ce5fe8033897e00ce019822a833708f40db4195853e09da0c9c3cb0327000c0ec418f83c6063e0f0818f965a0d020c5c2ff03c9060e18b81e482c3118c0b0417988c605e206dc0db1c8905fe06d8e42826711547214111822204ca02cc059041104a6094845a82c3058422f41798522117a0afc15f08c105761468460812f05e40c1406380c6025a0a8c44d17d904fe1de8be2806f00dc5fe413d8af60e2209dc41b17f904be1bf8bfc825711045fe412789122fb2092c287087d04860fe81b482172a3413440c7818e2faa077c491035d03b61ec8bfc81d7078c21840e392d6038e4ba810281433e64050c12b1f19027e0ae8468813b02ec1b3409b85f6115a04ac2f508b501367c8847480370eec5f0400797c6001e003801b97ce006e4188be880230c4c10140078952001e232800797fa001e2bd800797fe001e5fb80078b02001e54580078922001e00380118fce00463f0801197d20046008801b970a006e59f801b80360136205804d8e66013639a804d8e3e01365f0804d882601365f9804d924e0eda00dcbe900372f8c00dcd930037208c00dc4a90037119400dcbfd0037001c00dc7e300373ccc00dc57b00372ffc00dc011003709e400dce6700371f8400dce370037160400dca8b0037124400dcbf7003704f400dcdbd00372f8c00dcbe90037105c00dcb7d0037269c00dc3e900372e1400dcb3f00371f9c00dc1970037429400dd0b30037114c00dc49300373b4c00dc1d100370e5c00dc2b10037045c00dc10f0037044c00dc01b009b021c75c401b97ee006e4bd801b924e006e0e1801b972e006e05d801b95c6006e525801b94ae006e083801b8ff20ce2008cbe90023202c008cbe900232f8c008c8230023399c008c4a900231194008cbfd0023001c008c7e1002338dc008cd9300232f8c008c58100232fdc008ca8b00231244008c57b00232ffc008cbe90023105c008caf300230fa4008c01100372fac00dc2c30037060c00dc0db0037390c00dc46300370a4400dc45f00370a5400dcefb0037006c026cbf3009b113c026cf8d009b2bc4026c1e3009b1f8c026cf33009b1f94026c7db009b1f9c026c399009b065c026d0a5009b42cc026c453009b40fc026c493009b3b4c026c1d1009b106c026c27d009b0b94026ce27009b0ac4026c2e7009b38fc026c10f009b044c026ce5f009b0a34026c461009b3b34026c2e1009b0bc4026c2f5009b116c026c31b009b3ae4026cec7009b0b64026c2ef009b049c026c45d009b3e14026cf99009b0004026c087009b36f4026c363009b03ac026c0ed009b037c026c0ef009b08cc026c01f009b09cc026c04d012b183c04ac921012b1efc04ac0950137070404dc283082501365f9804d889e01365fa804d9f720136026809b813602763df809d8c0e0276175809d85062f8204dcbeb01373e3404dcbf301370b4c04dc1b9013706fc04dc1210137095c04dc10501373dfc04dc2b701373e5404dc3ab01373ec404dc1950137120c04dc18f01370c3c22c40879df6021e5f580878586021e0c1808781b6021e721808788c6021e148808788be021e14a808785ca021e17380879f1a021e71380879c7e021e72f8087851a021e23080879d9a021e170808785e2021e17a808788b6021e18d80879d8e021e16c808785de021e093808788ba021e7c280879f32021e00080878196021e014808797e6021e5fb80878732021e81f80878222021e1bb80878412021e72880878942393a008cbe300232fa4008c8230023399c008c38f00230044043c291010f117c043c4a9010f1194043cbfd010f001c043c7e1010f38dc043cbe3010f1604043cbf7010f2a2c043c491010f15ec043cbff010f2fa4043c417010f2bcc043c3e9010f364c043c3cf010f060c043c0db010f390c043ce5d010f0a34043c461010f3b34043c295010f2d0c043c16b010f3ee4043cbf5010f0ff4043cdbd010f04d4043c01b010f2fcc043c44f010f3e34043caf1010f078c043c7e3010f3ccc043c7e5010f1f6c043c7e7010f0e64043c197010f4294043d0b3010f114c043d03f010f124c043ced3010f0744043c0e3010f0b84043ce27010f0624043ce3f010f0b9c043ce59010f0a2c043c469010f3b24043c2d9010f061c043c2f5010f116c043c31b010f021c04dc0cb013709f404dc02901370ac404dc1110137043c04dc1130137082404dc2810137055404dcec501370a8c04dc17d0137049c04dc45d01373e1404dcf990137000404dceb901370c2c04dc32301373dd404dcf7301370b6c04dc12501370b7404dc4670137127c04dcf81013711ec04dc2030137))))) (q (q (q (ReplayFast.packedGroup 6 0x7b402cc92100b30a3402cc29100b3101c02cc27700b32fcc02cc27300b30c3402cc44f00b304ec02cc0d900b3037402cc0c900b32f8402cc33700b322dc02cc7b10661006e138801b97da006e191801b83c6006e5f4801b901e006e5fe801b84fa006e157801b8562006e08b801b97c6006e418801b9046006e545801b8af6006e5ff801b882e006e0a4801b8362006e004801b9e66006e769801b9d72006e578801b835a006e5f3801b83a2006e71b801b8266006e0df801b9d96006e170801b9cba006e065801b8606006e6c9801b87d2006e014801b812e006e713801b9c7e006e72c801b82be006e763801b85b2006e0c3801b812a006e006801b8312006e173801ba07e006e852801ba166006e842801b838e006e405801b88ee006e0ef801b829a006e05a801b82e2006e0ca801b8522006e02c801b874e006e00d8069820e01a61be8069820601a65b280699612094a02cc39900b309c402ccd9300b340fc02cc0cb00b32a2c02ccf3300b30164034c01500d33b0c034c2a300d305f4034c47100d33e14034c2f700d305b4034c06901bf08cc06fcb4301bf36f406fc0df04e505c60f18171864605c60b88342816b113c05ac285016b10e405acbf3016b1ec405ac3b7016b02d40c84171836205c613881719e6605c65f4817195e205c60d68171826605c60df81719d9605c617081719cba05c60658171860605c65f681719b2605c65f18171951605c65ff8171882e05c61f48171805205c604b81719c4e05c671f81719cb205c60af81719d8e05c616c8171830e05c604a8171801a05c60c4817185ce05c681f8171864605c68528171a16605c65fe817184fa05c68428171838e05c60e4817184a605c61198171968605c610e8171878605c2129c02904a72ffc129c3fd04a736f4129c48b04a70054129cec304a70a8c129c17d04a711c4129cf8504a70bdc129c16d04a70e9c129c01b04a7085415a421d97c6087608b821d83c60876191821d97fa0876119821d968608765b2821d84e608760b8821d8946087606c821d87062fca0b6c39902db0ff40b6c16b02db36f4034414997ce052613e814997fa05260b4814982c2052613581498282052610e8149834a052626c814882c32f9c0b0cbe302c306540b0c4ef02c3136c0b0c48d02c3094c0b0c05102c30cec0b0c65d08d5055e5758be88253057c094c38f1cb101a61818069893601a60bf8069805201a608880699c7e01a672f8069891601a612f806982be01a6763806985b201a60ad8069813e01a67618069854601a60be806988e201a60b080699d9601a61708069830e01a604a806980d204a6008812982ae05b2070c4b90639002e006800b85ca002e099800b82f2002e765800b85c2002e178800b8016038618c80e182ca03860708129812e04a671381299c7e04a672f812982ba04a6763812985b204a6177812982520c2e7c1830b9f320c2e000830b86160e1e245838780b20e1e0658dba86ff32145f4437783460dde0a5843286e32fdc1b8cbd507710db606b836d865e2e2207ec7e701fb039407ec0fd15b9080e5f6820383ea0aba06bc2db055903463fb820281332fac04ccbe501332e0404cc353013308cc04cc39d04e5024e04c8092817f02fc068c0d7028502f605e80d181a2050a17acf8105e90dae0fa821686cf2f0c09a4227878a089e1138bf686c31c941b0c73306c32f9c1b0cbe106c3113c0624277892209da1a4c9af16f904360868be2851b2f1414641b58fce06d2048c09117fd06460c88bf6844727b4111429b979a0a6a147cbd5051d0cf64be8450866b0fec5fb405b80b62f9a13dc27104f501c634d807083bb2a340ee429197aa0a420ebc1d717d1007600e81a286670a24199c873055d0ca613e82ae86472f8c191c83517d1096612c8be88627054c193412380d2048e1898122862f2fac18bc1a7062f071418bc40d04cd0c565f48315906a2f8a029c0530a810c260b2830989360c2604b8309861236f2188c03502010c3e5f2830f935e100a0cac19517ed0b465fb82d185a2083a186cbe7061b07d414542d192ea0efa165c0ed05970b44165cbf305970b2c211430982de00a2183cbed060f0a1c15742239392088e4fb822280232fd4008cfb9002105be6d1816f87163682036c16f00db123c036c16900db0114036c32900db0c1c03642ff97d20bfe4168be285f70e6c17dcaf103a501367c1804d9ef601367cc804c85eb3e5c17acf9505eb107c7bd426b97fa09ae1d9826a85d72ff4175c3b305d70ccc08242e9875a150216dc2db17d10b7623c843a85b720b45f142d787820402106c20d070d09b61368bfc82db058c0b6c16d07ad0b4e2148bf28587072c73342b7876e0ade52b8ae2853f2f9414fc0a5053f029c14fc63907ed050e0a1829f83a22f9a13cca9704f3183c3e040a19f0a0282100c1e3040106ae54384b2831702745f5417197d605c625f8171819206aa091cfab02470a04091c2f902470554091c18b0247058c091d04702470a64091c12302e103366c980cd97c6033618180cd819a09e60b282798726111a061cbeb0187087c06141918176064611281c282470644091c1231f4d076e0e481db8fea076e25c837883572fac0d5c4bd0357076c0d5c1ab04f10a6e550849c85270adc0f44291822e0a460ca83fa851f06541fd428d9512) (ReplayFast.packedGroup 6 0x186575806184e201865f680618512018609380619cce01860f980619516018619a806197ea01860eb80618fce01865f18061990a01866c9806197fe0186852806195e601860f180619e6601861fc80618f7a018602e8061811e018641180619d720186769806180fe01866be80618676018603080638106018e1b88063869a018e0e180639b7a018e5bc8063924e018e859806380c60216043819681072fd4041cbe901072f8c041cc8501072ffc041c9c301072eac041c0bb01070244041cadd010708dc041c00301070424041c13f010708f4041cbf301070e84041c1670107054c041c43d17c101fe5ff807f80fe020e0418085939e02164e18085975602161af808595ba02160328c02810701fc041c34d01070954041c1c30107266c041c06501070d7c049408197d202064188be280932fa4024cbe3009320c45f3401197fe00465f4801195e200461308011842a00465f4801197c60046008804990622f9a008cbe900232bac008cbfd002312fc008caf300232ffc008c1c900230754008c0bb0023000c008c08d0023045c008c089002309c4008cbed00230cd4008cbf500230e84008c09700230abc008ca8b0023075c008c26100232aac008c7e700231fe4008c0bf00230354008c9c30023274c008c4bd00232f8c008cc850023044c008c10f00232bc4008c1e3002307d4008c1f30023020c008c08100230214008c42100231c7c008c37b00230d2c008c0cb00230d94008c77d00233bec008c09f00232f84008c18d00230044024c23d00930194024c92700930244024cbf300930424024c16700930ae4189401184e20046799801197fe00464e480119b2600465f4801195e600465f18011938600461f48011861200460dd801197da00460fa80119cce00460bc8011852a004672e801182ba0046766801185e60046173801180520046545801195d600465fe8011827200460f98011866a00467138011a07e00461cc8011a14a00461078011857e00465bc8011935e004685980119b7a00460cb80118916004672080119cb2004623680119d920046171801185e2004604a80118ede004601480118916004671b8011850200460aa80119d8a004616f801185de004623880119f0a004617b8011840e0046069801187ae004624f8011802201260b98049809202be0ac81a2813f04fc04fc60106a9025e5f480978ff2025e06a809784e2025e5f6809795e2082a046cbff011b09c4046cbed011b2fa4046caeb011b2ff4046caf1011b2bcc046c3d3011b0ab4046cbeb011b0a24046c32f011b023404bc261012f076c04bc3ff012f1dec10a408d84e202365f4808d95d60236154808d83c6023654581b480c72fa4031ca8b00c72ffc031c36700c70e7c031cbc300c72d0c031caf100c72bcc031c7bd00c70d94031c6c700c70394031caa100c70ec4031408997ee02265f4808983c602265f18089867a02264188be680bf2ffc02fc21500bd01f65f4807d8ff201f61528be280bf2b8c02fc25500bf07841e840099516002600d800997d6002609b800984e20026191800997fa00265f6800980b200265f4800995e200265a1800986ce0026004805f822e017e4f7805f8562017e0de805f824a017e144805f84fe017e1ff805f83ee017e128805f8112017e081805f80be01f607f807d80fa0236059808d815e0236046809797c6025e33e80978df6025e1a3832a80132a2c004c01b00132fac004cb4300132fa4004c367001304dc004ceb90013203c004c27100130c8c004cbfd00132fb4004c05900132bc4004c1e30013002404bc097013f0a2404fc3ff013f027c05acbe3016b20c405acbe7016b05a405ac2eb016b046c05ac141016b085405ac0ff016b069405ac9ed016b078411f409f97d6027e5a1809f84e2027e5f6809f8512027e0fb809f8646027e5fe809f80b2027e14e809f837a027e12e81ea812f2ff404bcbe9012f0abc04bcbe3012f20c404bc823012f2f9c04bc161012f05a404bc26b012f046c04bc141012f085404bc1a5012f0784034c43915c501665f680598af6016614382ae80132a2c004cbeb00132d0c004c16b00130ff4004cdbd00132fa4004c367001304dc004c1ad001342cc004c27100132fb4004c00900b30a2402cc3ff00b31e6c02cc77b00b30bec02cc0ff00b3085402cc9ed00b3086c02cc0e715c900260048059828601665fa805980f601665f58059968601661cc80599df20166006805984e201661918059a14a0166799805997d201661588059832e016681f805997c601666c98059819a01664188059904601661f48059893601665f380599c6e0166769805983760166713805985ca01660df80599cba016671f805985ce016676580599cb20166094805985c20166763805985e2016616c8059812a0166177805988e201667c2805985ee0166008805987ae01660698059854601667618059813e016614080598916016601480599b4601666d0805987da01660c280598d2e016634e805981b2016605d8059854a016612e805982a201660e18059827e0166440837480372fa400dc80f0037078c00dc27100372fb400dc32300372ff400dca8b003709f400dc2b100370abc00dc117003715ec00dcbe300372ffc00dc8310037208c00dc41700372f9c00dc149003706c400dc01b00b32fd402cc9ab00b3)) (q (ReplayFast.packedGroup 6 0x1604014cbf700532f8c014cb7d00532e14014c3490053105c014c23100530e64014c9a7005326ac014cb43005336f4014c3e9005300a4024c2cd0093249c024c1c300930644024cb97009308dc024c2b700931fe4024c7ad067100a67c6802997e600a65f68029856200a66c9802997d600a60b28029893600a67dc802997ea00a6852802997fa00a68428029855e00a62c08029a16600a60e3802997c600a681f8029892600a608980299e6600a65f480299d7200a60248029906200a619c8029904600a671b802981a200a620480299da600a61148029835200a2024cbe900930124026c73317c10126205804997e601265fe804997d201263928412807709c401dc323007701645fe401b84e2006e191801b97fa006e02c8bfe801309c4004cbed00130014004ca8b00130ac4004c49100130c8c004cbfd0013085c004c32f17090016545800584e200165f6800597d20016575800595e60016578800597fa001600280098922002600380098af600262c0800997fe00265fb8009882e002602e800997ce00260fa800980360026004803b856200ee144803b80c200ee13e803b809200ee010803b97d600ee1ff803b820600ee58481d2801309c4004cbed00132fa4004caeb00132ff4004c005001315ec004cbff00132fdc004ca8b00131604004c01b001305ac004cbf500131244004cb810013001c004c05d00132f9c004c1f500132bc4004caf30013078c004c03b00130654004c2cd001327ec004c9eb00132fcc004c05f0013113c004c07d00130024026c14f052500ee138803b97da00ee08b803b97d200ee575803b97fa00ee002803b8af600ee5ff803b97ee00ee545803b8b0200ee00d803b82d600ee5fa803b800e00ee02e803b97ce00ee0fa803b892200ee20b803b892600ee579803b83c600ee405803b900a00ee004803b80760136225804d829e013623e804d83d20136246804d83f20136163804d80a201365f9804d86760136493804d83220136164806a80372fa400dcbe30037208c00dc27100372fb400dcbe900372bac00dcbfd0037001400dc57b00372ffc00dcb4300372fac00dc5810037124400dc007003708cc00dcbe300372d9400dc05d00372f9c00dc1f500372a2c00dcbf70037105c00dc49300372bcc00dc1e3003709f400dc2b10037045c00dc4a300372fcc00dc44f0037013400dc01b00c709cc031c1b100c70524031c48d00c7053c031c14700c70914031c34300c70a3c031c2ed0505006e138801b97da006e0f1801b97d2006e575801b95e6006e002801b8922006e5fe801b8af6006e5ff801b8b02006e5fb801b80ba006e5a1801b800e006e5f3801b83ea006e5f5801b84fa006e158801b96ca006e5f1801b822e006e251801b97e6006e227801b8276006e06c801b81ba006e064801b8756006e15e801a809b2ff4026cbe7009b113c026c13b009b045c026cbeb009b09f4026c007009b07d4026c493009b08a4026c267009b09d4026c0d9009b0374026c1b1009b0eac026c2bd029100a60bf8029801a00a65f580299df600a60638029819600a60d98029818200a6172802984ae00a6014804d9cba01360df804d85ce013618c804d82220136765804d9c7e0136170804d9cb20136008804d85e20136763804d812a013616c804d9f060136177804d9f320136238804d800201367bf804d9f2a01367d8804d809a018e04d806387ae018e0c1806381a6018e82380638546018e18080639d86018e17c8063802a018e7d580638916018e1da80639c3e018e0c08e1c80c309c4030cbed00c30a24030cbe900c32bac030cbfd00c30014030cbf700c315ec030c49100c32bc4030caf300c309f4030c32f031501765f4805d90622f8a024c27100932fb4024c28900932fa4024caeb00932ff4024c00500932fdc024c00700931604024c49100932a2c024c27d00930cbc024c27f009306f45c0402197fe00865e2839480230574008c21102bd00165f4800595d600165fe800583c60016545800584e200165f68005800a004625c8011827a004602c801181da00463f3801197e6004620a8bf6800b2ffc002cbc3000b2fdc002cbff000b0224002c271000b2fb4002cbe9000b2bac002cbfd000b2bc4002caf3000b078c002ca8b000b0234002c117000b0014008c0ed00230d04008c18f00232fcc008c41500231f9c008c24f0023249c008c2af0023266c008cae300230dcc008c19100232a84008c7f9041500165f4800584e200165f6800597c60016008800584f60016002802183ea00864188be6800b0044002cbff000b0224002c271000b2fb4002c08d000b045c002cb65000b0d34002cb97000b2754002c9cf000b274c002cbe9000b06dc002cb43000b2bac002cbfd000b09ec002c7e7000b0cbc002c233000b12fc002c113000b043c002ca8b000b202c002c3f9000b1ef4002c065000b0174002cbeb000b030c002c7e7000b2fa4002caeb000b2ff4002ca8b000b098c002c237000b05d4002c269000b2fcc002cbf5000b0e14002c3a1000b0404002c0c9000b09cc002c00500430084024c779009309940a9401197d20046575801197fa004625f801183920046138801197da00460468011822600460878011822e00460448011802201261448049855e0126024806183a2018604080619c6e0186405806197d2) (ReplayFast.packedGroup 6 0x6e5f0801b8576006e563801b8e66006e255801b868a006e19c801b81160e9200bc009002f001c00bc0d7002f045c00bcbf7002f2f5400bc7e7002f2fa400bcc85002f001400bca8b002f039400bcadd002f06dc00bc1c3002f2a6400bc9a7002f2e5c00bc1c5002f02ec00bcb85002f0ce400bc003002f1fd400bc0d1002f040400bc42f17d5003e004800f800e003e014800f97ce003e191800f97fa003e06b800f822e003e545800f97ee003e5ea800f8272003e3f3800f97d2003e642800f800a003e202800f801e005e5ff8017802e006e072801b95ba006e54c801b838a006e19c801b81a2006e019801b84ea006e253801b8fea006e4d38040802f2ffc00bca8b002f00a400bcbe7002f0c8c00bcbfd002f2f5400bc139002f002400bc007002f249c00bcbf3002f04bc00bc01b002f120400b401b924e006e5f9801b97fe006e545801b97aa006e202801b8646006e5fe801b97d2006e642801b8012006e002801b8392006e26a801b86c2006e19c801b87f2006e068801b84ea006e253801b934e006a00bc029002f2f9c00bc323002f002400bc007002f2ff400bca8b002f2f5400bc139002f249c00bcbf3002f04bc00bc921002f246c00bc92d002f101400bc201002f035c00bc117002f075c00bc7e7002f2fa400bcc85002f001400bc02d002f2f8400bc733002f12ac00bc339002f034400bc22d002f09d400bc247002f129c00bc775002f211400bc851002f079c00bc9a7002f266c00bc10d002f19ac1d1400f9516003e014800f97ce003e5fb800f97aa003e202800f8402003e004800f800e003e191800f97fa003e06b800f822e003e0eb800f8272003e3f3800f97d2003e642800f800a003e25c800f8256003e240800f8522003e0078017802e00ee493803b97e600ee016803b825e00ee5f0803b8e6600ee01d8208805b249c016cbf3005b08f4016cbe7005b013c016c2b9005b0aac016c377005b011c016c03f02d1005e5fb801797aa005e0048017800e005e545801784e2005e5f6801795ba005e0db80178386005e4d38017975a005e0c9819c801f2fdc007c009001f001c007ca8b001f00a4007cbe7001f09c4007cbed001f0c8c007cbfd001f2f54007c139001f12e4007c481001f04ac007c405001f035c007c117001f1f9c007cbeb001f00ec007cbe1001f0124007cadd001f06dc007c1c3001f269c007cbad001f0484007c199001f0674007c02d001f121c007c00f002f0f7c00b404995160126014804997ce01265fb804997aa0126100804983ae0126191804997fa012609c8049801201260038049847a01264938049806e01265f9804988de012615580498a76003a01dcbf70077002401dc00700772a2c01dc02900772f9c01dc32300772ff401dcbd5007704e401dc4b90077120401dc0d70077045c01dc7e700772fa401dcc850077001401dc73300770f2401dc247007712ac01dc49500770ce401dc7bd00771dd401dcb890077038401dc8450077214401dc6010077269c01dc99b0077079c01dc0b1007704fc01dc40f0077045401dc4110385003e138800f9e66003e77c800f9da6003e75c800f8012003e733800f8052003e71b800f97ce003e0e8800f8266003e5f5800f871e003e72e800f82ba003e763800f85b2003e177800f88e2003e0bc800f9d96003e170800f85e2003e04a800f97da003e5fb800f9516003e191800f97fa003e5ea800f8272003e003800f8256003e148800f9f72003e6c9800f821e003e81f800fa10a003e0ff800f83e6003e3f3800fa14a003e5f4800f990a003e002800fa166003e18f800f970a003e5be800f826e003e0fd800f9b7a003e24a800f934e003e1f4800f8382003e39a800f8e66003e38f800f879a003e007820c805320c45f4401b8fea006e4228378801309c4004cbed0013002400dc1f5003709645f3400997ee00265f4800997c60026418800997d20026138800997da0026004801b97c6006e642801b8052006e08b801b803600ee5e2803b809a00ee5f9803b809200ee144803b80760146191805197fa0146002805195160146186805197c20146028805d84f6017613e805d970a01765c4805d97d601761cf805d934e01764d5805d83ce0176152805d86f2017605d805d97ea0176584805d84a201760e1805d80f6017623f805d9532017611c805d958e0176167805d8576017619c805d868a0272028c27100a32fb4028c32300a32ff4028c02900a30024028c04d00a32fcc028c30d00a32f84028cbe700a3113c028c11700a30124028c00500a32fa4028c05100bb2f9c02ec44f00bb2fa402ecbe300bb321402ec27100bb2fb402ec28900bb001402ec05d00bf102c02fc14700bf09ec02fc27d00bf093402fc06f035d01465f3805180a2017e110805d848e0e32026c049009b09c4026cbed009b00a4026c289009b006c026c005009b2a2c026cbe9009b0aa4026c117009b0b34026cbf7009b2f8c026cc85009b2f14026c241009b09ec026c27d009b2e24026cbeb009b269c026c99b009b249c026c2fd009b0644026c06f009b0fac026c33b009b1784026c5d302f50126014804984e201265f68049853a0022014c03b0053006c014c27100532fb4014c32300532ff4014c00500532a2c014cbe900530ac4014c2af0053045c014c4910053124c014c0ef0053))) (q (q (ReplayFast.packedGroup 6 0xfe35c801280771a240094039800a08d2019c005067d006e4d78012803307d400cc01900372fac00dc01b006709f4019c2db0561006e5f4801b83ea006e08b801b8026006e002801b97ee006e4d7801b97c6006e03a801b9062006e5f9801b8516006e1f08be0803307d400cc01900372ffc00dc57b00370b6c18340198026006600c801b97ee006e5a183628033001400cc01900372f8c00dc2db0037006c019c11700671604019c203006700cc01cc287007309f401ccbff00732fac01cc29f05a100ce0178bf680332fa400cc01300332fdc00cc2db0033006c00cc11700330064019c14d00672f84019c9af00590066493801997e6006621c8019924200665f18019847a006616d80198b02006610180198036006600c8033822e00ce0fa8033800a00ce5fa8033906200ce41a8033833e00ce0d28033882600ce0258033849a00ce5f08033868200ce115803387c200ce24b803385da00ce1cf806c805f26bc009402d800a0f82011c023002500ae002802b83e2004a014c2cb0025009e5978356804b1504012c2e905ad008e5fb8023979a073200dc36b17d9005e0028dba802700145f2400f84fa035a004c195001325ec16940078e3e04b2002cbe3000b0024002c007000b09c4002cbed000b00a4002cbe7000b0c8c002cbfd000b003c002c2af000b0164002c2a9000b0a24002cbff000b045c002cbf7000b2f14002c013000b006c002c33d000b008c002c9a7000b2dac002c005002f008400bc0bb002f072400bc1b903850016138800597da00160048005800e00160078005855e00165f4800584fa00165f580058046001600b8005990a001600280258fea0ce2011c0090047001c011c27100470c8c011cbfd0047003c011cbf700470164011cbff00472f14011c00500472a2c011c27b1711006e138801b8646006e5fe801b801e006e02c801b97fe006e004801b800e006e5fb801b978a006e002801b9516006e00d802384f62e2200dc013003714ec00dcbe900372a2c00dc27100370c8c00dcbfd00372fb400dc00f0037016400dcbff0037002400dc00700370aa400dcbf700372f1400dc2010037045c00dc2af00370a2400dcc850037001400dc9a7003726ac00dcb6b00372fd400dc27d00372fac00dc01700370ce400dc7f500370a9400dc0bb0037070c00dc251003703dc00dc23d0037249c00dcacd00372b1c00dc0fb00370d9400dc04500370f6c5f9401784e2005e5f680178052005e5f380178646005e5fe80178012005e0038017801e005e157801797d2005e13e80178552005e5fb80178026005e5b58017934e005e02c801797fe005e5e28017822e005e14480179516005e20580178e6a005e40180178416005e0fb801787fe005e07b80179542005e3ca801793d6005e05d801784c6005e1c88066802709c4009c32300272ff4009cbed0027003c009c05900272ffc009c0090027001c009cbf700272f14009c2af00270014009ca8b072d003e5f4800f9046003e014800f97ce003e138800f97da003e3f3800f8646003e5fe800f8012003e003800f800a003e545800f97ee003e5ea800f8272003e007801397ea004e1b780139356004e4908013865e004e06b8013822e004e148801387ba0922007ca8b001f00a4007cbe7001f0c8c007cbfd001f2fdc007cbd5001f04e4007ceb9001f1f9c007cbe9001f3214007c009001f001c007c005001f075c007c00f0027008c009c02500270f0c009c027002712e4009cbff0027004c00bc167002f2fcc00bc4b30609004e014801397ce004e191801397fa004e138801397da004e545801397ee004e5ea80138272004e0048013800e004e01380138972004e5ff8013823a004e0e880139da6004e0ff80138fce004e85280139c6e004e5f48013990a004e7338013800a004e7998013880a004e24c80138056004e8598013863e004e1cb801383f6004e20b80138462004e07a8013832e004e6de801387d2004e08780139b26004e04380138966004e49380138536004e18b83b6801f2a2c007c1d7001f09c4007cbed001f2fdc007cbd5001f1f9c007c323001f2ff4007c009001f001c007c005001f2fa4007c00f00270a24009c28700270cbc009c29700270794009c27d00272ffc009cb8900270dbc009c3c500272fac009c9a7002726bc009c0f5002703e4009c013002f09fc00bc071002f079c00bc0bb002f008400bc359002f047c00bc2c5002f072400bc101002f06ac00bc1b5002f00e400bcbf3002f042c117400f9516003e0eb800f8052003e5f3800f84e2003e5f6800f8646003e5fe800f97ee003e5ea800f8272003e0ff800f83e6003e3f3800f97d2003e642800f8012003e003800f81ae003e08b800f821e003e0078017867a005e13680178682005e0188017866a005e5ff80178392005e00b801b847a006e493801b97e6006e00d802d805a00be205802f8e6600be017803397c200ce074803385aa00ce0278033857200ce0d18033864e00ce0b98152805b2f54016c323005b2ff4016cbe9005b3214016c009005b0014016ca8b005b0ce4016c3f9005b0344016c275005b129c016c845005b269c0ed401b924e006e5f9801b97fe006e5ea801b8012006e002801b9516006e5f4801b8466006e5c2801b9712006e113801b8a5a006e4f6801b8582006e11c801b84aa) (ReplayFast.packedGroup 6 0x3657980038176000e5e2800397fa000e0f18003842a000e5458003800600363f0800d97ce0036006801186ae00460758068801b2f14006c04b001b0654006c37d001b011c5f140039516000e10a8003978a000e0f1800384c6000e013800397c6000e023801280030274000c071000303c4000c0ef00030294000c0a70003024c000c3030003023c000c02d00030104000c05f000301cc000c18d000302ac000c0910003036c000c0a900030184000c05d00033ee4000cbf500030204000cefb00032fac000cbe100032bac000cbfd00033ae4000c00d0003078c000cbe3000320c4000cbe7000338dc000c019000338fc000ce670003397c000c01100030854000c17900033b34000cec700030bcc000c2e300030b9c000c2f100030254000c06700032fdc000d03f00032f34000c4a300032fcc000c44f0003013c000c82300033b4c000c0f500030744000c13b00030b64000c01700030bbc000c25f00030054000c47100033b0c000c0a100030a8c000c0010007034c001c3d700070bd4001cfb10007026c001c03300071f9c001ca8b000500ce078803381ca00ce077803397ce00ce00c80339cce00ce84280339c6e00ce02d803381d200ce85980338b02032a001c0ef000703c4001c0e500070104001c0a50007029c001c08100073bec001c09300070c0c001c08f000702ac001c0910007036c001caeb00072ff4001c0190007399c001c179000738fc001ce5f00072fac001c01100073b34001ceb900073b1c001c2e300070bc4001c09500070b64001c2ef000711c4001c0a100072fcc001c04f0007113c001cbcd00070e64001c00d00070bcc001c2e70007019c001c0a9000702d4001c00300672b74019c23d0067364c019c219006701b4019c1010067065c019d0b300670eb4019405395e6014e0818053979a0302019c0ef0067078c019cbfd00671604019c08b00672fd4019cbcd006700cc029c02100a711e4029c47300a700b4029cbe100a7078c029c0ed00a72ff4029c4bd00a70414029c05301bb073c06ecbe701bb20c45f1405398a6014e5f180539062014e5f38053809e014e0b48053828a068a010c0ef0043014c06e400f81de003e0f1800f81da003e0e4800f80be003e5f5800f8076003e07a800f97fe003e545800f95e6003e007802081f3030406b40e581ca429207bcbd5171103d607780f597fa03d62bd80f5897203b2079cbd3019103c617f8f3281df0bfc5f6406f832a01be4fd806f818a01ba074c12303b1039e1128022813b02745f140e597d2039641a8be281c32d0c04640df97d2037e41a8be281070124041c7270f91014602480828053014401440dd8036037605981b681b30a6c06cc23b048502261d6808981120c4206bcc8501af011c04040a38146035e05480d797ee035e02c83e281ab013c5f340d1990a0346023805e819b160406640cf9516033e5e18b88819b1244066c57b019b2a2c066cbf7019b105c5ff40cb85fe032e13e82ae81932bac05740c78b022ff2011c9270045011608b8045808a0aa2061cb6b018700fc1ac40bf97d602fe5a180bf978602fe1ac80bf807e129a05cc0b900bd02f65f680bd83ea0ca2033c2f700cf0c6c033c41f1f0500e60338038815f2fdc057ca8b015d02d61f48be2804f0654013409d808e2fda038c04b17ed01be0168be080db01bc036ce6700db097c036c46d00db3b0c036c2a300db034c036c3d700db3e04036c47b00db0a64036c16300db0554036c28100db01c4036c0bd06f500a62168bf6801f0ccc007c84707f1002e5fb800b97aa002e025800b801e002e5fb800b97c6002e023800b80162fa2007ca8b001f02d41b6400b8016003e5fb800f97aa003e0f1800f96ce003e575800f95e6003e578800f97fa003e2c0800f8052003e007806d81ae01b625c806d97d601b6144806d813a1082005cbe300172fa4005cbf70017011c005c04b001701ec005c2ff00173ccc005c07500173e34005c0c300173b4c005cbd500172a2c005c32d00170234005c233001701b4005d0b3001702fc005caeb00172bcc005caf100173214005cbfd00174294005c05f00170f54005c0b900170ac4005cbff0017065c005c3e9001704d4005cb3f00170304005cbeb00173bec005c1430017040c005c0ad001701cc005ceb9001709cc005c18d0017072c005c2c30017069c005c10700170e94005c0f100170ebc005cf75001738dc005cd930015030e5f180c390462fa2060cbf70183011c060c0a7094902fe3f380bf8fc602fe64a80bf886a02fe24880bf816a02fe15880bf97ee02fe02580bf82ae02fe5fe80bf8b020cb205ac315016b2fdc05acbfd016b16040364005800a0c3a009c37100250266002809881670acc00940b1800a088a057c349002502b61c58012813f001414f409784f2004a049c16f0025005e00b848a8123005c088408f802e126a03ac075002502361b1801281170014215408981e6004a043c005080502161dc8012810700141024081800a0fda03fc005067d01f61f2801280f700141c04071802e056a037c017023101b618f801280d70d740094067854e004a032c0cf0025018e0e6801280c30014056405f800a0d4a02ec60f002501664ce801280a326b4009404d9346004a025c9af002501263038012808f1bc400940458dde004a020c6410025)) (q (ReplayFast.packedGroup 6 0x2fdc002c00500430124010cbe10043011c010c00300432a2c010c07500432f54010cbf300430ae4010c021004b14bc012c025006300c4019c3f9006700a4019c83117cd00c6024803197c200c603b8031881600c6392803181aa00d2011cbf7004700c4011c83100472f9c011ca8b00470184011c41517e5007e255801f8106007e0148be680332fa400cc0130033006400fc023003f00e400fc01f00672a2c3e2401f8082007e015801f8066007e5ff801f97c2007e205801f8e4a007e39a801f8e3e007e3da801f803e00ee0fe8bf28073010401cc0130073006401ccc850073011401cc7c100732dec03f40238092008e39987c68033010400cc02b0033015c00cc01300330064011c1e3004700cc011c05d00472ffc011cb4300470d44011c3590047008c01cc03f00732a2c01cc8030f91008e02080238056008e019802397fe008e5a180ce803f2f9c00fc06104b5006600980198082006602280198056006602b8019990a006600c801f97fe007e5a1801f80ba007e1a8801f8fe6007e011801f8072007e03f801f8f76007e00f80be8073030c01cca8b0f91008e02080238f6e008e3dc80238e6a008e03f8023842a008e5b9802384c6084a00cc0330055004e00980198a6a00663f380198056006602a8019802600660f18019992a006600e8bf680271f84009cbe700270024009c7e700270c54009c041002700ac009c05700270114009c03300272ffc009cb4300270fac009c0590027004c00cc13100332b3400ccbf30033018410940038a6e000e031800397ce000e06f80038a76000e5fb8003867a000e023800380ca000e5ff8003979a000e00c800397ea000e239800388f2000e1bf800385d6000e08d800382d2000e004800397d6000e5a1800397d2000e0018023814a008e05380238076008e3fa802380a2008e01c802386b6008e5f080238f2e008e0a2802381b2008e5f9802380c20fca001c53b0007018c001cbe7000714dc001c0df00072fdc001c33d0007011c001c06500072ffc001cbcd00070064001cbf5000711cc001c47900070dfc001c2eb00072fa4001c00900072fac001cb43000700f4001c11b0007008c001c05900072fcc001c23d00070184001c0ed00070724001c06700070954001c9ed000702c4001c07f00072f84001c0770005019e11e806797e6019e5f3806788fe019e5468067959a019e10a806780fa019e39a806797c2019e0ee8003809e000a032c0df00cb14ec032c53700cb2fdc032ca8d00c9000e15c800280cb04c4032c03300cb019c032c1b50055018e4188be880bb032c077405b85fe02f2005c00b01dd015e14480ee80ab0cbc0774053854203ba021c27d01dd00de14e80ee80670a1c077402b85fe0aba014c1f501dd007e578800080132fdc004c009003f007c014c50700532ffc014c08100532f8c014c04700532f34014c34d00532724014c01900532fd4014c50f0053083c014c50d00530c54014c06300532fa4014c23d00532fcc014c06100530104014c02b005300b4014c07700532f84014c04f00530314014c2b9005300dc014c06d005307bc014c101005300d4014c1590053010c014c0ed0053149c014c5290165002618a800997ee00265f18009808200260048029805200ce5e6803380ce2ffa014c0ef00532fdc014c31500532f8c014c04100530024014c06300532fcc014c06100530cf4014cbe900533214014c04700530204014c0290067078c019c0d100670d3c019c0b70067038c019c07900670ce4019ca8b006709f4019c0670067092c019c73500671c7c019c36917fd007e077801f862a007e020801f80c6007e5f9801f80aa007e076801f80c2007e5f1801f97ee007e023801f8102007e03d801f97c2007e1bf801f8116007e5fa801f8572007e027801f839e007e5ea801f8336007e0f7801f8086007e02f801f810a007e05b801f9516007e018801f80da007e032801f810e007e03b801f84fa007e5f4801f84da007e00f803397fe00ce04f803380a6129a00fcbf5003f2f8400fc273003f007c019c2dd00671504019c325006700cc02bc05702b101565f1805597d20156411805581de01565f18055862a01565f48055990a015602d805580ba01560f1805581020156031805597e60156030805597ee015602380558082015613e8055825e015603d805581160156043805580be0156190805597c201565fa805580ca0156027805585720156037805588e601560448055875a01560198055820201562198055843e015642b805481132fdc044c0b301132f540db406f82d201be0d1806f886601be0ac806f80de052a040c04b17ed018e03a8be280b32fdc02ccbcd00b3011c02cc06300b30b4402cc05901c501c65758be880df12f45fe406d870a2ff2034c0ef00d315ec5fe406789722ff2030c44f17f9017624c8bfc80b7125c5fe4041818e03ba019c3c1011100a6502806e804f03e45fb402380462fda004c97d0011007602580f6803300a45fb401380262fda00bc83117d100565ea80ae8027039c009cbcd014500460708bfe80072f9c001cbe1000711cc001c4790007056400e400181de0006000800395d6000e5fe800395e6000e0018011892200460668011820600465fb8011809600460608be280072fdc001caf300070004001caeb00050036575800d8002) (q (ReplayFast.packedGroup 4 0x1e05c8b80800b0014003cbf7000f000c003cbd3000f01c40574005800a001e0e7800797ce001e4188be8800b0014003cbeb000f2fdc003cbe9000f000c003c0f3000f012c003c00700132f14004c0f517fd001e0018007815e001e5798007804e001e07a8bfe800b2fa4002c835000b3214002c195000b000c002c06d000b2fdc002c047000b012c002c043000b03d4002c02b000b2ffc002cbc5000b02bc002c085000b2bcc002caf1000b2724002c831000b202c002c0d7000b2f9c002c05b000b2a2c002c3f9000b0264002c77f0019000e001800597d60016004800597ce00162008be88007037c001c003000b2f9c00b400386fe000e5fb80038036000e5fb8003808e000e03f800380be000e00280038082000e00480038006001e3ce800790a2001e42c800797d2001e19c80078262001e007826e800b011c002c06b000b00bc002c003000b1e9403f400397d2000e00c80038026000e0018005800a001e0f180078a7a001e19080079516001e5f38007803e001e014800797c2001e04b80078f82001e003801d8f8a00765fa801d80ee007639a801d80ea00765f9801d857200765fb801d8472007600e802197aa03f2002cbe9000b3214002c019000b0104002c013000b008c002cbf7000b011c002c08b000b2fd4002cc85000b) (ReplayFast.packedGroup 3 0xc000c00117cd000e2008be880032a2c000c00500030004001c00317c500065f4800197ee00062488001815e00060648001811a00065f1800180160006025800195e200065798001801200060348001846600060238001990a000603a8001806e0006029800180be0006016800197fe0006003800197e600065f0800180020036060800d809e0036030800d8e3e0036081800d815a003603c800d80e60036139800d802e00363bf800d834200360bb834a800b2f8c002c005001b2fcc03a400980d20042002c003000b0014004c1e3001300545fb4007809a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002000000000000120020000000000000010001000000001190000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000000000120020000000000000010001000000001190000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002000000000000120020000000000000010001000000001190000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 52, 55, 56, 60, 96, 112, 173, 185, 188, 241, 253] 0x2002000000000000120020000000000000010001000000001190000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1b432845) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1161ab) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x11518f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x10d1bf)) (.fork (leaf 0xf21a433829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x11e23445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x103153) (leaf 0x85)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61ec39853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a815) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a899) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c69893)) (.fork (leaf 0x104a07) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a632c61883)) (.fork (leaf 0xd618c2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16228448889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8b1)) (.fork (leaf 0xde1b435863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19626c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5b036)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x132834))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422744a88d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235462895)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc7c881)) (.fork (leaf 0x1822c456831) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea1cc31833) (leaf 0xced96242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b4558a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224447889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc4b837) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x118a2f)) (.fork (leaf 0xf21a432849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x4f01e)) (.fork (leaf 0x1762d4598a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e195) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce19431843) (leaf 0xde19c27847)) (.fork (leaf 0x1101b9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x12622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121892))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629451883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11518d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x114197) (leaf 0x1338b6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc35867) (leaf 0x120810))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19631461883)) (.fork (leaf 0xf61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6b056)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1101a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35462895)) (.fork (leaf 0x19224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47c881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be344678cb)) (.fork (leaf 0xee1cc31853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10f1c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x10d18f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1322240c809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b45588d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1942682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1141bf)) (.fork (leaf 0x1d21a433849) (leaf 0x11a804))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x87)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be3446784f)) (.fork (leaf 0xe618c29833) (leaf 0x123816))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128820))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a625c49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1422741081d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c634c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10f18d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x610a212422843084)) (.fork (leaf 0x10d1b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ce39471863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1da2c45688d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1ac3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec598ab) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x13224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc70881)) (.fork (leaf 0x1622b448831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1151cb)) (.fork (leaf 0x1e61d439853) (leaf 0x122814))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x10d1e3)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1da2b45588d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224446889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba1540e815)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a432849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619431843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b454831) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16a2644a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca31461845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x10e1ed)) (.fork (leaf 0x17e27c4781f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2d452895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c631461883)) (.fork (leaf 0xde1ac3182b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744680d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x73066)) (.fork (leaf 0x1e62dc59893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1131a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5589b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0x19226444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20238460881)) (.fork (leaf 0x1101b1) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x11218f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b4558a5) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1101bf)) (.fork (leaf 0x1d21e434867) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13623445883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xba15426845)) (.fork (leaf 0x1722d44c839) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10e18d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c23827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45288d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc35867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c48821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a228448889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xf61bc3686b) (leaf 0x11b806))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c698c7)) (.fork (leaf 0x1962ac45883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x1e62d459893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744a81d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462855)) (.fork (leaf 0x18628c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc78881)) (.fork (leaf 0x1e22c456891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1121cb)) (.fork (leaf 0x1e61d439863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe21b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14620c11803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635469893)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224446889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5602c)) (.fork (leaf 0x1762d459893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x111195) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35469895)) (.fork (leaf 0x14622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x104151) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13a2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11718d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x102175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639471863)) (.fork (leaf 0x115197) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd219431845) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1da2b44682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3584f) (leaf 0x120890))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x13625449883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac3184b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x72064)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35462855)) (.fork (leaf 0x15226444809) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e460881)) (.fork (leaf 0x10e1b1) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de344678cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1111c5)) (.fork (leaf 0x1da1b435865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x11018f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2c4568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16224447889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc53837) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1161bf)) (.fork (leaf 0x1d21a433829) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x4e01c)) (.fork (leaf 0x16e2d459833) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1942a845)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba35469855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c428831) (leaf 0x121812))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x15629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a626c49883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11218d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2402803004003004)) (.fork (leaf 0x10f1b3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d197) (leaf 0x133836))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f636c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0xf61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee35c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1762dc59893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d1a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x15224444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1181cb)) (.fork (leaf 0x1e61d439833) (leaf 0x122894))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a25449815) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10e1c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x10d1ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e234467891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1111e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1a433863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3585b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21a432829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x5a034)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822c456891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xce595242))) (.fork (.fork (leaf 0x101147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2444788b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x102a03) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a625449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x19631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd219c32863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21a433849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea35462855)) (.fork (leaf 0x1922a444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0x11318f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x10f1ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da394718a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x43c04b80dd199d041e086817d01f2041a0bec097199903e665a8b4f196e03e40468b4681b735d40be8d7501b62d4c37d8d7682fb2d2c6bb817d16bd072e5ac8e73112639d20e4c20516a1071e5a78ac5038b1b1c3b84097998a025c66341c19d823b5476b8ec71d923aec5ea8eb2837f026c051809880fb23a4471807d0ae2026a0dec777169d067e363877682af2d1c1cf8397033e055a0ddca1b183a28720dcc94316ad06de1938321013106d63908b4a81a3034437d8b5283632b645a741af8d02026a0d6c47308fa2daa0c6cb5303be063428b82610459052e0a5820480b301645a641ab817202f404841a987ca0f8c048414182820bda0d3c7310e6e2db20d2caed16ba057c5a841a390321ffa0d0c97f12f2026a018c03116a9067e2dd8b56833b36c46e3419b97e619ea0cccb5f07ad065e4a68b56832b2d7c1eb41938d7a1aca0c8cb5f17c211a2054cfa701523ea20c3cbb9045d05ee5578c1b156903ce1c38bd70705025e04b80f3169105de7758efe814f3d240538f4a82eb3f240ba40ab81563f4a0bac0ab1fa105ce4e78b5882df18042d4416d9ef210dc7bd40ab9f9a02ac7e74169923605a20b5c8011836201a0b4c9190125059e4118b4e80db01b404d416596b22584617895a82c708c45a9414982922d5a0b0c22d16a5025e04b8b510bc62d62046c08d0b862d5a0afcb4d029a125c07d407b92b201ec4af415d96a22bb43ce415b958e2ab20accb61156630c455741578c922d1a0aac96902a905260a4894902ab25b404d41538c9a2d1a0a8c0950409053e1ce8b4682932d5c4a2807f1291051607f814386620cb404840ff85a603fa0a0c317063a026209fcfef1ffd00060008e60827b000472f413b8002397209cc0011cb504de0008e58819f033c6b94135819e35c2099c0cf1add04b60678d6c8257033c6b540e781ce3592092c0e71ac5048e0738d608243039c6af411f81ce3572075c0eb1a8d04760758d44823703ac6a1411581d63502089c0eb1a7d04460058d36821f03a466f410d81d23372085c0e919b504260748cd8820f015c65e40e381c632b2082c0e3195503960728c9e81db039464e40d7991e03b406b8c80820703b463e40ff872e0e1207ec68f0d222db2000ce550002395a07dc1bb169903e665a8cb701ef17045a740f38bc22d62075cd3b014234f2073cd591ab603865a6815116b9037e6a48ba91a95036e6ba8d7701a3061c5a640cf9ace02946b440cb8c2a03445a940c79a4e349467c8ba519f5016e68780f71a21002e0058d211a1e3444061800b01ba03a4690805b199e337c678800b01d2015c690805b1a46341c6848cf919f633b466e80f31999030e6718ba119c9016e6888d0f198a2e4c663400b81f2016c0748ce101ba334c0738cc301c632cc06580c7019e036c06f80c300163ff47fd8c428017002c62840c38186317a06fc0df18d1036e06d8c76819f033c64340c7818e325a065c0e11949016e07480dd00ae038c0728cf519ee338c6728cdf199e33446628cc7197e32b464f80eb01ae032c63f8c8118f631bc02d8c6c81d7323c6448c8b01fa03aa07cc0e901ba015c6858d0d19f233ec0778cf119be3344079ccbd196a2e3c65b40ef99f633e46718b9b19c903b60768c6b013a31b2076c0cb18dd03ae32f8b4881d333540518cd681bb015c0738cc080af03a407580dd01ae032c6488c93191631fc6408c7b18de015c63640eb81ca3282074c0e3195d039e07380e501c2328a073c0e31961039664c80031935038e653809f1951038606380dd1929031e06780c71909033e06d80cf18e9036e06f80db18cd037e06f80e11ff63fe462040e18016313a06fc0c318b9037606380d71905031e06780c718e5033e06d80cf18c9036e06d80dd1ff23fdc61f40dd8016313206dc0c318b5035e06380cb18e1031e06780c718c5033e06780d71fee3fd461e40d78016312a067c0c318b1032e0638c610196033c7f98ff11871033e0058c468197030c62a40c7818e032c7fa8ff31875032e0058c48818f315c061cb4318a5002e59f8c44801300245f7800a815b00245f6800a815700245f5800a815300245f4800a814f00245ee800a800f00245e0800a800b00145be8006814b00145bd8006814700145bc8006800700145bb8006800300045ba8002814300045b98002813f00045b88002813b00045b7800281372d145a08b6881332d0c59f8b6681272d045a28b6481232cfc5a18b62811f2c94005408b9646002a044ca7b0015021645480068107228c003407f9142001a03ec89d000d01ee44d800680f32164001407790ae000a03ac6f3000d01ce378800680e31bb4003406f8dca001a036c5fb000d01ae2fc800680d317d400340678b2a001a032c58f000d018e2c6800680c3161c003405f8b0a001a02ec583000d016e2a1800280af15040014053800e14fc002404f800e14f4002404d800e14dc002404b800e14d4002404787820022022c2c10009010e159800480770a1c000403784fe0002019c0a7000900b604d8004805701fc000402980fa0002013c07b0001009603b8000804700b400040218056000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8cc71841d3837e08c470d41bf836208bc70241b1825608b46f7412b8256074c6ec412b823e06c46e4411f81d604ac6d940eb81b6047c6cf40db8226036c6c540b9830a2d4c0b8818b01d62d2a040c09f0172021c0f0808082fb0c9c47888fb064206fa0b7c91b0b62027c3a985db02dd04fe57d887a827b2c5c43b41318a4204c206bc0d7046d03b606b8d1501da04fc696411381ae044c09e8d16815302a40be417382e605f213acf771f0909ce7ba8f8484e33ddc7c1426f9eea3e0a134cf5b1ed1099e7ad8f6684cb3cc409c42639e263c9212ecf111e49096e7898f2284af3c4479142539dd63c02128ceed1dfd093e7628ed8849b3b1476d4249825a3aba000ce250001091e7138000848737ec70742419bf6384211dcdcf1bc5002e0058dbe8473002c6de42379a2a044a06bc23701ae33aa11bcce71a0102b67eb80ac826b3f5405641259fae3f6a08ecfd51fb502de05b8da681f302dc6d2400b816e002c6d440e381f2363205bc237023a04d409280b701c6355211bc0f91b2108d607c8d8e815b3f6405640ab9f9602aa0becfb902f907667da81d881533e4405441739f1e02a209dcf8b027504e679e813882673cec09940a79e72029c0b98f42814f029c7a641cf9d6a073609b8ea0825b39c409641239cde048a090ce6d0241072e7348114826f001c09b81cd1cce072c73b41cd839e3a1209bc1cd1d25000671b8000821338d408441059c660412086ce2f0205001e1198137000e38b40868e3c800f001c72542339c2e08c6700822f9bd608b66ea81d39b8a06c66d7812b9b36047e06d8d86822734ac07640db827e036c095811f1a9a34a408940db81b635e209fcd13027b339c67e409798f6025a087cc79012d02b609e810f015a3f92087c10f1fd904f609f813d015a3f8a09ec10f1fd502a60548fa503623e6a054c0a91f5d04ee09d8fa303623e6209dc0a91f5904e609c81731e8d04e60538f50826704cc0b98f448267029c7a7412d825a04cc0e58e7e8267073c746412d839a3a6a091c123025a072c73e412d839e3a2a091c1cd1d3104860908123039639ea091c1cf1d1104860e68e96822b045409081cb1cf104860e78e86822b073474a4001800204540868e44822b001c7294109827a04240868e428213001c7284105827604140868e40820b001c72741038272040c0868e3e8207001c72640f981f204cc05b8d51024503e606d8d7c81db03b40968121022a353a076c0db1af5025e084809701f20414076810303a508ae3658b4e807f157401f8b4684530f745ae42279f3a03a47cf42259e6e0e7c79a419393962d62057c09f015e0254040414b95da2d44577814b16b90286050819284472d8456289e71559002624d8009076214242934153968e191c5fb815284432d3c3bc8bf90eed01ee03d8b5882d705ac5a9421f8f462d4210ec7271695086e4018b528433251c5ab40f181e22d1a109c2f516a900be04e802e84230bcc5aa420f884a2d72106c46916bd08261048b508417082c5a84207840e2d42102c2fb16a9080e38e8b4a84031c945a541ff8e3e2d2a0fec95f16b107ee5578b6083f32acc5b041f795562d820fac771169d07ce5588b6083e32ab45b041ef846a2d4a0f6c677169107ae04f85a883cf19ec5a441dd8ce22d220ebc6791691046e3398b488217201c5a940e58cea2d2201fc03f16a902de08d80b71a5e34c46938d25018e042c05b8d2f018e34946938d310d0e2d246888d1519fe039467180cb19c9042e5a381171a1e345467f80e50187338c0628ce4816f075c0858d111a1e030c0858d0f03ba075c05b80e51a02339c084809701f2041407681d3020631e45c18c7a83bb042c68781d7168e33ec67f80b701c9030e67c8cff0186039205bcce3016e33920d0cf1503423c5a064c0cd019202420a3cb4d0302051c07d41d383a63232085c10b1a3105f60be8fc283b305f47e041d78216346a07cc0f91971025e04b8cc883870e745aa415d9bfa1ecc6ff41119e2a25bc78b4005800a0262086ce3b019e38e2083ce0b1c1a37f46ff8df1177e37a207ac79d16a103be1c18b99071903ae40887fe81d312645ae40e796aa0bf45c082f880b301642ba8b4881bf2d7c1ed40dd83862d3206ccb510bbe0572067c0cf01b209c45a640d990722d22067cb5304ca09a45a8883d1691016e2ef867080af0d8c4b78b568017037c0eb80cf01ce038c6ab80eb021a041c005805701ba03a469b8d251a72338c077805b19ca338c6938d25196a32dc06c862b168d016e65e8cd100b633946718d271a4a331466380f50ca22d2202dccdf199a33746798d0700b63472083c10719da04440638d02821b0444063810d1a0e347c0058d3883af036c6c040df9b2a364c0eb8d8301be36120ebc0e31aa6049409a811d81b635fa071c11d03ae042c68f80e3021a34220ebcd35021634646878d111a66349c5d38d248217038c6828d0301de039606b8ce881c7035c0838cee81af042c0eb81d901c603940e980d683b303e465d41d7812e332a0e9c1d3169232242ba8c8a83a7322402c8c8a800f391c0038e48839f3a040028e82839b2d5474782d71d2105ce0b98b491e7e0ee47a041739e7e05cc7a041b196aa06c47c98a691f2906c65a58f9309123e520becfbf03623ef2056cfdf015a3f82087cfe700123fa2086c10719e6)) (q (ReplayFast.packedGroup 6 0x23ec76442ff9c1237440e740739eba3d82001c2450005018e031807304010a7e2418b54829305245ab40038416000a0a4c29f029101265ab8969009102864f480a085fb2d3412f818502bd0bee715824b1c5102de05b8d991b410be628782f7865e0a5a17ac68d0d26026a02fc5df00bd0bce3a68b6107ad0bc63a78b4e847f2d4c060823f030f2d4c0c3816285df1814404429b91262d62121c91d16b10126437804884830f641ed80ca8457090c1208dfd1bfe37d46f48bbf1bcd060e5628a1682732d3c5628068824304e40c14105820a048207cc0f91b7102de05b8dba8307060c115412d83063d92091c123053604b475842ed82463ab2099c1231d55034e79781328197034c06542eb96b22be427d8b5084970bac5a7882904962d1a175cb4b104a2d3a174c0c50c422d2215ac2b516bd036606c8b50829f11dc0a7427f8e9616d40f5421985b209fa022c8f1036e23ec10c404396ba010c022842485cf03dc5a08874839b06fc0e642e59586020a171cac703e50b8657681f285bb0f641ed809085b71d340f842d787b22d720e3cb4f0b7e208c0e342679e5a04ca078c055005d03565a3803501e1032e06a8090818b03140658b46844b089413342d585aa2d640888b56858f3c6c053c2c71e52029a104c20916a101ce039809a85ab3c541b38f168233006c00c8d271a4a049c08c8b4705822d2215dc2bb02750a567638bd51d91045e08b8699168d089e16b8b5483572d1c67d822680df060c14a406d96a2017c037806c831f063c00682d9006a06aa083ce0d020e379c6f841ab812206ac01742d19bfa08746ff42cf9e3e3dfc7968f7102660ac60c18f62853f16ec04d420b888a2d72049c6270c4a024a07bc20b16a9023604680f680070aac0018098828328646058a1e807300e45aa82cb02810a467598ed31d3e08c20b3c167038d079615881e516a102565a98517018202520d7c67f035d09d6534820d05962d52113c0c702260aa4687421182860a5a102cb5504222f341024219814a026a024cb5700920862087c10f1ee609d415d829081c7089c6cc8b4d169636140e880e31b4236d2132c10f053d08d60878290844b089413240a7844a029a0dfc2270469043614d810c82430a6c0904097844e025c0df8e1e82470a6c09142498536092207cc22701f10b2611380e281b7025c11380da816f089c05b4007844e0a6c04b800683a7089c04b81d28363089c04b81b08207025c113829b02063b8a09bc097044e04da134c097044e06fc70c411f844e025c08f40eb844e025c0754113844e025c08940c7844e025c063412b844e025c0958df28477002c11d4173821e05ca054c10f015104ee087813a845708ac13442678456099a099c225026504e61128f3302710b1e1158f56830708ac7ac417f82fe060c04842c5820e37446ed421d8f861efc04d41b59696087460581b482fb3b1c0be8ec8811b02345a742c396c21d6457681f68583349c3438d248187338c67280c30c122d1a15fc51701fd0af613d8239012507be5a9818504be07ba15dcf811eda3dba15ccf7905563dea15bc097044e366408f42b5890205e4159cbe3041903760a680dc855b02ac0ec817505590ac63a38b4e848b111c5ae4239958621ac50b400b844e08e41588d97055e091400542b181f2002a157c1d11b0508ae5af82291ea9089e6a4822b1a95043e1138b5e812f0abc04b803f021d0abe5a58b55021e010404b429b85362d52112c22516a90ab67ee80ac848b038c05b41f5848a067c0fa42ab94c6298404d42a99a4e045c69241e780a227145a441dd83ce2d4202fc1ed00be07720cbc6830d0a2db2024cbf7032d00c60188049005d0a6614c83a916a90a664da8b56812b2d4c11f817902c5020604a808083b72d4c12f829881db36ac0ed8dac81af366408a40c781ae031c076419f847e067c5a742a79d4e3aea152cdab0e5a36b20e8cdab03a236b210fcf611edd03d66e98dda80df087c03780f48547077c0f080908543238c60f88e4853f2d747b6816d04de3dc47bf8290837b13ec5ae40d995da177c06c806f043d067e3638b4a825308fc5a58245033e2d3a093cd271a4a049c094809880e301c40de429d9e1a3c7a14dce630416399214cc18502c10a5e1cc838480c707fc0318200852b3d8c149cf711efd03be1d980ee80af015c04c429182e604ec05581d9023a05d409a428f8d8e080a146c7af01350a2e1c48bcf070907f66ed8df080db2d645a485df03fa01ec03681ec83cf1ebc2eb821e81cb079c5fe80e482af2d2433f85d503d901a60fa80690379053e2408b4b0d8e29a450e40bf829e0e7433f8156817702ec05f8090841721c414d8b56807b2d54240803d042508261048bab04150a2637c86f70125020e50e8083142d0a1e0c2817116962044068810a834706140b88b4b01a2068a142c22907ae0a0e56281f081ef03dc5a3428185a602fc13fc035031200ba0f5c61703d509f617282e7012109ee4f389e9012509e63a28b4e84ef3bcc78542379de63c1a119cecd1dc508c67518eb683973a8c75e410d821a072a117ce031c3108b67018e1e83a704ac6f641cf9bae37b208fc11f1b8d036e06d8da2839b36246d1413781b6367208acd891b39040e00381cf1d9d001e00381cd1d71001e09b8103022a001c7354137826e3a92081c1d30206) (ReplayFast.packedGroup 6 0xb7c0e181d516c23e1c60d8b0f16122c4c24f8b5d1eda2d5417d8b4705be0f6c1ec80c916920b046878cf91b06030c5b0881903ce08a41e28b5501de06fc06d832903262b0c7d8849f16b23c0c48081eb03f62bb456f82eb0132034437c86f7051209d406b409981de06fc05b8de1058a002c1158de905e204240918b511202044416f83db07b203245a483c515863d7411481e710323c9c24f803701320a2c07f8149017e3bbc13a82b9030a3a7c19540d7857a21ac361870b028206b406b815281332d440a683db004a02620a4c2df0516099407f80bf0092052436180630375070e11f81d516c22c4c5ae83db07b202ec0e1828a83ab0f5c5ae41af8b7e0712077c0c7018a343c0778cf8835b2d1c40c81ae80130b7c004415b96c21d34589815a8357145c106411b83ae301408d419d90320bba0cbcaed034a09ac5a8415196c21d6417040d794ba065a04cc31b012201540af400980120cd45b08b59120208a415b8b4e80df075404c400980120cd45b08c1b168e071a01cc26b02a100de067825f0671002619d8b5d00122d54167839d1d3e05347b6833516c22d6448081111e063ec407b849f045200dc1e283db1eba024405d8ac302822d3c408874d056e0704363823f16263e1c57681bd03060bec79381ab04da0a2c12882751b06343c77780270056061416480c70412072470980b701ae09640d9800b1bc20b141108dab1b3208ac1248217022a00e40ce8f7900dd00e62218447048a06b401c42e396c21d34171426d868a0a5a004c4f904da002219dcb59066a2d845a88aed0eb22d3c0e0822886732064302816a866b0f5c5ae432f84d6057a18dc18906350cae709806e8653035c1578324863f3e1c09d40ef85be03ba17dc17105f5035e0e680d70435016e419805a863b062404840c98766032218dc18101210b3e02a828084ab24045ac423f8a322d7a116c04d0d8a040a074c0e916bd03ae5a38cfb01d5085676a825282c33c240b041e9873a08ca056c14304a902ae05580ac82f309bc77b82351e1e0b3a04bc22d042a025a09acb5302f208fa057c1e9015d00f65aa82d30079040e39f81030ef5047608e813482c33c7c78d826702c10c060638114851b3b5411342379e0608da134c32f04ab0e5c119418f86220c8c180823105a20102069c0d302410586053807280073de40018f7a801f0044007818e8247058409140018002048a124c161049104960008248815702ac092411d81560472129c31b04a5089e18d8efa81f303e418f40b7816e0c7a084ce230211086e6db831c83cf0ba412a4193851a2d1a079c2271161008e10d8b52804300840c9802303ce03ca086c269021901be6f482c505e2388470e810900dd0bd617a82f0820b3c0c7844097812e041210ccf1f043109a66e8826881c7038c18e43239da60c8a10dc6051066086a17ac2151c0d049e6938d2505ea049a10ac15d1bd107666fe8dff042a076214ac12d1ee105d67638ec9060205d2148c323052a0a42193ce210211086e39f881304350c966da831c86233b4419142f5814a0bd2037c133020a01ba10cc26704310c3e0ce8ddc861b06740e742db9da20c8c77b42939c3a041210cc26f05620a4c11a40b180a202c410c427f8bb609fa15bcb61158e0b6a0e2cb4f15ae071214ccdfd061e37fa146c55b0d02054a0d7c1af02a5099614c89ab070909563028613051907ae2d985db03d5076618780988147028c04d417591e2026a087c25502c5041e0ec817480df041c188806e80e70c44096810f04ca01ca061c30d01860ada11ac3110469025e061830d012d094e083825282ef041c0bb40db8186036a0e9c0c3061a074a0d8c0c3061a06c209bc0c3026d09a6061830d04d1047e061830d023d031e06180c6833b0c340ce412b861a030c095423b861a08ea005c30d0016373c6f240ab862202aa0bac31102e90c8e0838ee6863f0c346e6431d861a372a18dc1071dd107b65a48833035e066e0cd81ec863318140d7864e851b2d241d9838284670e145cf838c82071eb414640c981920e0a01ecb55073a00f2003c30d020e030c00382330626040a156c31101520ab2155c24501460aaa18bc245041d08b61168104862b2d8456282da86270a54759431196ba3f141758fc6820f3b740838edd16b2241476f410796ae0ccc76f40759bee041a038c07500e10c3e3d9821716a10c366e081e51b850b165a88de91bea0b12117c0c1073a0e12109c2b11ee100fe01f8212808308bc086403f807e01045a5430b9bfa08546ff42ff96a6145c0f741ab876602d41c340eb81862d2468882a901d5044e14f820c818b030c08981aa8187338c67280c3018a2d22178cddd1be20bfa0f2c1e505e22d4a183c1331d7d044e08980c70582344217dc481041909461d68395070d06de76381b71d91091e0828e071c39011676380451d91041617d8104821b0bec086410985f604220b0c2fb048d000617d8000800f0bec003410385f6040a066cb5304be0582017c0cd00a200ba014c08300ea026a012c025005207220e0cb61158e24040fd406f9d4e3b040e0824d1dd2094477d82571e1a089478f826f04ce01bc11a415b96c224240ad40f59c16041c0ae80f4848b082c1228098845308a45af421d843a2d3a182c29f08ee06ea0f7cb5303de2e5c0ed43039b561cd46d643019d8e))) (q (q (ReplayFast.packedGroup 6 0x2d720a9cb61158a08a40d28153020205645ab8243072e08cc5a4883316a2057c5ae4147839608c205ecd110cda343a04bc147012d00667788ea71d76073405e826900320a9408641cd835e07320a9cb61034a07020a3c005048d02f67788152808b3a7c5aa8d111692360c5a58311017a3b1c764804503a60c84478806e81f72d7c1eb4025969a2d440a380fb004a0c72069cb591e0604447848f1f1e36034a10dcdf102b9028e786825b1e3e089413380a2807300e45a8404180820014086405f9066017a10ac28316c1062e0c58b4c83d30b4c0f441b7836e2d52104c215041206fa0e6c28d039a08261898eba827b0b9c09e8a76818b031410d8d99022905766e88b4f048e06b40ae8de9061907fe5a48d0f058204da0f1c325055e031a061c30d055e030a01dc03b169507560d482c4839f047c27a8100818f031c10d8d990601021e11d8086800306740d4822b058a000206dc24501b5073676b8226837f3b5c12941bb85da09320d7c2ed1d8104ce099824c8213382408441ad9c120a4a07cc0f91bc1002e07c800a816f02dc6ef41a9816e37820cec0b70015030e06181ce8337030c6ee40c5818a0732077c0c5037d031e06381cc812f03bc04b4167835e2d3a0a5c1ad16c104ae1048b5e80230b340084101833a2d82071c19b1691027e02681fe802f3a7c00b40878456021a000c3270001021e0dd8000802f021c12480171b0a0b2405b8dd11bbe038c07a4087802e361416480b701c609aa00bc0171b3203e200bc00b1ba2377c11581250492385470980f5010e384c70a8017169d021e0a5808716c209b4095809f1b32059c5af86f916c21d646d682a506061c1c08083c516b9059e1928da10592360c08b8b5c82573444063812a82972d446f48df51c162d3c00283251b3236841648d83022e2d72080cb4f02ce02bc2d88258810f06545ae401784da005c5a6812b018e343c043812b018e343c0f182611a2208fc3f980c116262d7c117820d0162090c0808b59038e07540e38b57028a08a40a5819c810f2d843f9881901822d7c16980b116b206bc5ab82f9010e06a20f1c23f0fe603040f181df16c22c4c5af80b1028a071c5ab426d99f603140954245818e06fa00bcb511bce057412240058532005c181800484d7002c6f0822a80330c44118817d00320432106c39d05a60e1a0f5cb5f092e07aa105cb6112022bb40bd40d181a208320e8cf791ef62984105806f169607445a6426985220c42132c8130b7e0c62118c31106460c4c118425981361b1c562827b010509465b0891b02a1046608e851b0155045e5af82d304a101166938d250232045c022421d853e12045a58823051d07fe029821c807f2d2c0ff814101ee00fa127cb6112020b8a051c2b1014506ee07a8326805300a40dd41138452047c25d817a814b044c5af4057814a015a0a4c1491e290936126824f06263afa08ac0c50229080640985bf15ae080212ac39d013109465af8517056909166fa8e0a80df0c0c037423796be127c16581ea835306a40c7cb611626244c0c740979ba2025a103cb5f04822d72072c0e5169105260a48f16800b0c2c00282d0817f061405f8b52831f0a145ae40ed9d7602f6188818f1d91028e7b8827101d901465a6818900a207e202dcb491392016a01ec90116b100ce0a080f70079004605e8035002100b60168033040d01be15280a300dd08d65b0827b158a079a117c2d3045d07560ea8b56845b1fe43f681e682a73bdc7878263044a09bc0a98234831f0c440c788f11d8d088605382371e3907be5a982a303dd085e5af83da84130b4c0f540dd969a125c06e411f85d62d7201fcb55059600fa07cc0f91b5602dc1648d851b062edc6d640f196ae2d64482833e812f025c5a740ef823e03ba008c01101e1065e0cb8b4c8403014c11641b195da06c20fcc32f169903260648b5e80b7016c5a441eb85f62d7a074c0e914e9079e5b081f9185e07c20bdc17b16c1021e19b80868237046c5a441d7920609fa02bc0571e29075628782d304d1005e00b801300dd006600e801900dd070e0678833039106f65a982a303b506860f88228814b02940d041b196a206f45ae814d004904d65a985170269015e78b82d500ad06b63a68ac503f105460a88b6083571b1c562808283472d84589891302a3054461a82c281232d7c06f83d9012106763a68183958a07ea017c0df005d02be5a7874d169e1b1c4088138810f021c057417f8d8e2b1450e41539efe3dc41588267020a3c820a4c97512fa2db20a0c6c7030501a60348071013503c60bf80f0825706fc5a68d991b420ca207acddb058a37dc07a40ef818a06fc6d083251bba04ac17a8b4e81770f6c1ec80ba81db3dfc073c13b01cd03665a8883301b1025e0d88096805f024413e802e81cf02a41568107047e0472037cdab1b5a2d34076806e81af0794066827916a1032e5a980cb05460332064c185035502fe30981a2801303245a780bf0012095415b822881930f5c5ae40bf96c22d741eb409f90661d640ce409981760e1201dc8110d8e0802004c1d516c2002460d8b47038e2d82004cb5d03aa2d8404c822918360f14561803b07b602ec58982df047e002424f8b55007a0e7416783870122027c5a788110d8e1dc42de80bf08aa0c2407340bf84ea0b9411c81bb00c70a240314099847e) (ReplayFast.packedGroup 6 0x2d2c11b8b54800b0f145ae400196b2013c01c8b4900be2d841148ad7002e0014302881316ba00cc02c82fd001605ac7098d0f048a082c6cc8da103c6075419380010ae227240ab82b901763db40ad8f271f0e3ec47ae8eb302222d5402e80bd16963c0c77780150099005e030804f00be2d645b0874d16ba02ec1ed83d915ae240408982290416056c7d880391692272475981d70222343c0198b551d3e005c02e8b4b1b062044363805b00c6091406381d504aa3c0c5ae814d092e37a47938f87053e029406480d103120c6c7098211004e00ac1938eef039204cc0bb81b3006e095c6cc8dab06020064753808b1d760112031c23905ca018c0bf406185a62d5202fc3d716b9013e5ab8b5916ba0f5c1ed80bb05e6063c02782df04220b3c5aa404f96ba013c02e8b54809f2d2c5ab8b5d07ae2d843638b59007208a41798ac503ce2c24587818f01760f141ed83d90066053424b839916aa0b4c0a28255013a062401a828100620ccc0528059039e05ec50b817f03562b7c07b8205009e1b1c40888fb00d1013e027807905ce03cc09f88b2809f2d244e4804f05420a6c4ab8089041e046c07e82aa80b72d242de85d50ef601ac08d404f9392239a01cc05b15ae00cc5ac8b550162017c5b0890116ba0534027822905ba044c105802b0071013e5ac8b610e9a013a02fcb5d0329016e02d8b5c80bb0b4c0f5405b96ae016c1988b550162024202dc2f307ae2d645aa804f83d2063a019cb5916a200cc027850f16c22bb40a58228809f00cc5a88b59009e016c1eb8b5c80b72d84576824e809f00cc5a88b59009e2d2402d8b5d07ad016e05f85730c36016a027cb57073200cc5a88b59016a013c02e82d316a9017611982f706660542027cb5116ba2d640d183d680672d7428c8b5100ba013c02e8b5d00662d52027cb57009e2d645a481d715ae186c0ca80e116c1013e5ab8ad7169220cc5ac85df1392016c02f80e3000a18cc31b8639040209940aa804e80672d445a4883316b2177c24b80330a321cfc169806705d2185c30d80ff05ee0182033c28700b60f1400280fb16c2014c06c8229014a2d2c0d581ec80c30ccc5b08aed04f6040202ecb5516ba00cc28c8b510e7e2d640f4819516c22bb4562824303f608a2019cb5116b2068c5ae83d68037019c10140159eba09140d482c5064e366474f8307026605dc12b822504de039c7bf8f710562099c78f8f0d051a005400d812700de00cc00c4053847e04aa027c86f037101360dd802502ee028a022ccfb168e01341888045021901367548ebb04d1012e098812e808b005400d8126803b37fc04f8dfc8037007400d81b6807f012c0268174802b013c02981748027004c00a81b6800b01ec5af805d16c200145a3803d16ae00fc1cc818104862d54169809916ba0f6201fcb6112262d62002c229010601745ac8b5d039e04045b0807b16be00145a3807f029a3db479381811f0e3ec467d8b5505a601cc1e28f5d1d3e2bb40c48181158a1d340a18b571dde044416e81711b062d2c0048d99022a3acc06281851c2603bc00081d5064e04cc6f480451a1e062c408803f0d8e009c01581c9038606cc14387711b56194c2de80191a4e0ae4030407384aa0f62030cea703a603b403040458cda1984143400584522d1c02e807b00fe2d2405a808316c22d7c5ac8f031e4e05c40c28e13031206047c38fb102022bb4002814301fe2d52002ccfb01de360c06281a91a222d1c5a482a9033601d4193819d0456048c0758b4b1bd237c400281bb16ae3bbc004811102ee3acc12b80251e1a3c7c133812100e6029c78d8f091dee37a467d8e9f1d4e3aec6cc8044810701745ac8b6116a22bb4080822880ff2d7c5b08ac50e9a2c4c05c81f1044627a4049407b80f601745ae807f010a2d242b88b5516961b1c4088b5f16ba125c5b08ac50e9a08a416983c5056602940a7808300d102165af805903f101fe5af8b5d092e04ac5aa40259d3e009203dcb51014220cc02e8b61158a1d342b8857317e6034c5ac80d915da177c0ee809b110a01ec0b28a9d02d201fc04286bf16ba025c50c40e184f6082a069c0a10ae62d4402e80bf16b102865a38b4900ba2d645ae8b51034602d40508b5f00b202f45aa40bf96c21d341288234817b0a0406f814481432d845628b57041608a204bcb5f0789022e78181cd1dee3c34069816080c305dc012825b044a05e202fc05f169101765ae80fa807f018402e81b48077069c01d40199bd20062019c3011b0a0c0409b8d8319f21c44019400b80161d345af8b5d16c20f5a002c247000a0572012cea70399002e5ac80cf00b22d7c005823f04522f9c22f814b034a2d8200cc30f0435002e5af815302e22d2c0c28e131026062c0c48181176a3e1c5aa8b59017a36641228da103c6033c02c815f16c23ec40e580bf1e4e0514169839705d202b405c8b4901162c2441782c1106615cc0b7827b036205a401e80a101c211545ae8e9f1b32002c07c822b024a09140ea832702663bc40bb8de916a22d2c3638d8316aa3c0c5ac83c507b202ec7ae802519f2103c0cd8f6d1ef237c404b8ea7003207347598f0d007e098c5328225029106c65b08b5f16b22d7408081b105b9072e5a5881302ce2d5a0a4c149043102fe58980be82bf2d745af83d682a72d7c5aa8b59019e0164169815301f6)) (q (ReplayFast.packedGroup 6 0xbfc0f0827d16aa08a406b800316ae2b1c09a8b4b007a07ec08f825f02c607d4046824b033e04e40e38129073a00244ca899f16ba008c24b814d004a0034052800f00620354182802900b200b400d801111cd004e117820d16ba008c24b814d004a0f6405280b1006203540788029169200b4349804700960d02005c03d034100265af8517000e2d44000805516b9001e02e8b610e8a000c5ab822900ca2d62001cb5f030a01745b080011c2a0024687824516ba3db424b80171e4e0e6428b80c101ae2b140018b5f00260b4c5aa400396a237a40a6813505fe061c02f8b4b1b0607846e8824b033e07d4063827d016e021c09c80f503fa0a5c1088191014a0c9c1998f0316b200c47ae8229028207ec0bf80f71282047c0388ef102ea2d5474f80350016006409982051d66007c021822503b2091c153800705b600bc0018f0904ce0b5400a4013802e03045af851700ba0a5c199801316b1005e0048b4916be061402e8b610002145c06080d7002e04d404a8b51019e2d6448989c115da177c00e89a100d9005e02e8b61000203045af81850a2e035c5ae849700122d245a58b5505a60f1406f8229014a0f640bf81410356005c56286c702b200845af8517030a01745b082290002030406b8ac502b22bb45ac402196a2061c065824b03ea003c005807100d2250402c80210072006c047808911ce03a403b813c804b2d7c1ec81ee80472d745af83c4803b2d84489804e802f26644cf8214802708a4009400996be007428b80010166005c0c6800904fa08440588b54802f2d4400b8b54803b2d645af818500ba2d8448980b3003a145c02e8b61158a000406b81a0803b2d7c00e8b5d00a20004059851b037a0b5a00ec05d16a22d64011401796be2d6402e8b6115da02cc03f82290105004e5b08aed0105001e5af8307004a0a9c00f801d044a004c01f8007002d008e5b08aed122608a4041401d8046089416d8075002f084c01b8027002e018a00cc32700390056163829504e6006408e8015004e00ac033821e803b0094022801c805f0a740198111005d00e609c8069003601f2002c00516be2d741eb402f9de20b6a011cf03004500ae7c0831e802f3dfc00b40279efe0c7a00ccf870031008e0df802a803f05dc015400780ae099a002cb4f16c2001411f80790e9a2d6456281e7045100165b080790e9a2d1c0028b5716ba2d545af82d3169a07ac0e38b4a800b2d54003800500f22d645ae8b5f05a60e5c1198331065a2d841218b4d0636085c01180ad0452007c0cb8100804700bc5af400796be01e45b0874d16b2063a002cb4700f2204c5b0874d16ba2d545a6800516ae16fc0358b4b038900165ae8b5f078a2d545a48b4d00f63c9c67c8b470582343c00280ef004607546f48dd11bb637c40268109000e2d345ae8b5f092e008c5a88b4700f22d243028b610e9a2d645aa820704be0bf40c2807f00b208a406f80dd02022b140248215028a2b9c56f822d16121f9c16c805301ca02945a586850075001e70981ad16c22d7403c806b1b0636645a88b4b00823aa40d781a9004e048c0dd82091f0e204c3a68f6d1eba02bc0b38ef1039a01bc74f81471dee00cc02d803903a2000c0398299000d01ee5af807916c21d345ac818e80d72d7c24b812a80932d6403c8b6112262c4c18a822880472d1c5ac8b4900f22d7c4198b6115da05bc30288130e9a2d745aa8ac500f6008c5ac807916c22b145a48aed168e204c5ae8b55022e01245af8b61040e01fc0bd822880932d2c5ab86c7120216fc03580488047008c0858289169a2d2c24b805280930124081407b96c224644f3817a80f301e45a58b5516a6045c5ae4079969a02145b08081047e2d745a78b5516a601ec56286c716be061424b822904be2d1c41182d3019201e4052814f03ca06ac034855b043a1cd406e408596c22d1c5a88b4f0e8a071c5ab8b5916a22d3c5aa8b5316ba2d7c1148b6115da020c120807e80ab2d4c5af8217169a0bf40c2805507b2032a041cb610e8a060a027cb6115da1d140274081969e2d745ac8081169901fe121807e81032d7c5a9851716c208a456281e703ca1d1403c8b5080ff244c15f4005800a2d3203dcb5f0789011618582468073099c090803900ce0112026cd99169a2d1c5a482c10099013e5b0804f03ed015e02b829c809f30d40f9404584ce048414a804f047e011203ccb530482076a03ac03304cd019e0338f5c80e709dc1104033820a00ca037cf030055013667c8d0f009a030a035cb470c0a20640c9400799f22d1c5a48d0f000d013667c81ff168d00767598327060e00941468247003a05f201ccf61007201ac00c811d05760052003c2c1000d0116022804c80d709cc7b6406782da2d7202dcf0300563c24019805a80cb2d8457681c080c7005408c4061847a043a02fcb5303be0332008c29b002101760cc8b5c8037019400d404d80320132002c0c7055e0012027c273009d01360558f7f0099016e112826704de084c027c0191efe0474026c13b002901160968270807304b47b94037856209c2019cf0f1e4100ae786825c804f067411540199f6205ca00bcfb1015100567d881068023047c18b400d85662d7a005c00d002100261988080800300045af400581b60c92000cb59000214642878b610e9a2b140f382288003013c00280010012) (q (ReplayFast.packedGroup 2 0xc5a980011699000e5a6800100ba2d845af818500062d5c56385170182035c0058b5f0a2e001c5a88001030a030402f82ff03c209f412f8163049604d45a5805d16c2035c030800316ae2b1c5aa839d045200f40cf81f50252071c0fd8139011a047c009805d16c22d7c28b800716a200040c280c100be) (ReplayFast.packedGroup 0 0xb4f000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x46000009000000040000000000000000008084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x46000009000000040000000000000000008084000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x46000009000000040000000000000000008084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 99, 174, 204, 207, 229, 230, 234] 0x46000009000000040000000000000000008084000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6a054)) (.fork (leaf 0x19626c45883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x113e2043e)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021c43786d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd5da4246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4c897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12b826)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb6565234)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121e3c272)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21bc3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xce595242)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15222414809)) (.fork (leaf 0x1a224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xe7dc838e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c728e3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1e61ec39863) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10e615266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x2023fc60881)) (.fork (leaf 0x20220438841) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12964b276)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3ac5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xca58d240)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2444788b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1005f93f0)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba354668c5)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1368bc)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1722dc1c837)) (.fork (leaf 0x110197) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1338b6)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12c8a8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xba56d236)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x125643484)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c336)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a626c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148860))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12a824)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb255d2b8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11de34270)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4781f) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110e1a432)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc357f23c)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12d653278)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc8589310)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f725e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac568ab)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e22442)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x1021c436851) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10a60d418)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d86d) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf15db256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8569236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13a844)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x122894)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1341680d)) (.fork (leaf 0x13625449883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1318b2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe9dcc252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758e3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11be3026e)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdd5b3364)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d88f) (leaf 0x2b5))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10fe18268)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13c8c8)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x121812)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x14620c11803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1025fd260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac668cb)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x117e2826c)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14167b284))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x110a1f)) (.fork (leaf 0x2022043f841) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf55e3258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xbd5732e4)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b846)) (leaf 0x1ee3bc738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca15424845) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x132834)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb4561234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11fe38270)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x144858))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3345688d)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c436)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5b036)) (.fork (leaf 0x1922a444809) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x12f65727a)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239464869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc758730c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x73066)) (.fork (leaf 0x19a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf37c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x114621440)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021c437831) (leaf 0x141852))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd65a5348)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x104a07) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf05d9256)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11b806)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x122e3e272)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1bc35867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x103e00260)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e43b869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1298a2)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac738e3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e)) (leaf 0x10f1e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1131ef)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdcdb2362)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c2c857)) (.fork (leaf 0x10f19b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023c460881)) (.fork (leaf 0x14622c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf85e925a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12a64d276)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac718ab)) (.fork (leaf 0xda1942682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x11620c05803)) (.fork (leaf 0x15e27c4888f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1308b0)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3946a8c5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762726c)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x142854))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda19426845)) (.fork (leaf 0x1b22644b889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbc5712e0)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126645274)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd2d9e33a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2644a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x107607262)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xecdd2254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb355f2bc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11ee36270)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11161b434)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5702e)) (.fork (leaf 0x15226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf025c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc3d802fe)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13d84a)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2402803004003004)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xffdf825e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39857) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c1380)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac578ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x115623444)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1021f43a86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf25dd256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb956b236)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x124e42274)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd159b244)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde13c1780f)) (.fork (leaf 0x13625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021e434859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xeadce252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb155b2b4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x138840)) (leaf 0x1ea39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145683286))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdedb624c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc33863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619430)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c651278)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcd593242)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12222408809)) (.fork (leaf 0x11018f) (leaf 0x150870))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe75c738c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdbdb035e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10de14266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2022043c871) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12d82a)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11d80a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x128649276)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2644b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x108e0a264)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee5d53a8)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb5563234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1398c2)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b897)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11361f26a)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6604c)) (.fork (leaf 0x13623445883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13065927a)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc758723e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x72064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3945a8a5)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x11462126a)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c437869) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x109e0c264)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10317b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb6d66234)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12263d272)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21bc2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xced96242)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19222424809)) (.fork (leaf 0x16224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1035ff3fc)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3545a875)) (.fork (leaf 0x106a0b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x129822)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e)) (leaf 0x3c43c8730e41c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdcdb224a)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23542c855)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2023f460881)) (.fork (leaf 0x12622c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf7de825a)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbfd782ee)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x129e4c276)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2444788b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x130830)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe5dc4250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da394668c5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x116e2626c)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc738af)) (.fork (leaf 0xf61d439833) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1722644b889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10c611266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf3de0258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xbbd702de)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x125e44274)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd259d338)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12a8a4)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb2d5e2ba)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11e635270)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d81f) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b268)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5602c)) (.fork (leaf 0x19224444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfb5ef3dc)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc357f2fc)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12de54278)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63b4758e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x120810)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xff5f73ec)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x1458da))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c124e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x17e2ec578ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11562326a)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3945686d)) (.fork (leaf 0x1021c434851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ae0e264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d85d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf1ddc256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8d6a236)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13a8c4)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x105603262)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021e43a859) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xea5cd252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11c63126e)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12689c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110619268)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12be50278)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac658ab)) (.fork (leaf 0xe21bc35867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x121892)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18620c21803)) (.fork (leaf 0x10d18f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xee1cc31833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x105147) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22e44c889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613424)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043e841) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf5de4258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbdd742e6)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13b8c6)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd45a1246)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1328b4)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee5d5254)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb4d62234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x139842)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3545a895)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13583a)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5d03a)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf225c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f80e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12fe5827a)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239454869)) (.fork (leaf 0xe21b43582d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc7d8830e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x79072)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc024e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x114e2226a)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394668ad)) (.fork (leaf 0x1021c436869) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce12423843) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e27c4b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1021f43d875) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf0dda256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb7d68236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12363f272)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x122814)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xba1340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x151872))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b839) (leaf 0x14785e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738e3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11b62f26e)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x114a27)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdd5b324a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x11419b) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x20238460881)) (.fork (leaf 0x18622c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13c848)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1da1b43284d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcbd9031e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x101dfc260)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe65c5388)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11762744c)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac738af)) (.fork (leaf 0xf61dc39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12589a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1942a845)) (.fork (leaf 0x1722644a889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ce12422)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xbcd722e2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x126e46274)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x123816)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10760740c)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xed5d3254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11a804)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11f637270)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc32855) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc4087f)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c268)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x19226444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfbdf03de)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13d8ca)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x10e18d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xffdf83ee)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x128820)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63ac5d8ab)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xee1cc1b833)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133836)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12c828)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb9d6c236)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x125643274)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1540e815)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x105e04406)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1388c0)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a268)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc2d7e23c)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12ce52278)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xe21bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcdd94242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1322240c809)) (.fork (leaf 0x16224447889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe7dc8250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61cc31833) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdc5b124a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x17627c4d893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14426)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d8aa)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11d88a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128e4a276)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10616f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd55a3246)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda19416825)) (.fork (leaf 0x16e2644b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10960b264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb5d64234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12163b272)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2026a)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x6704e)) (.fork (leaf 0x13623c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f82e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc658523e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x130e5a27a)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbac4ab82ec87c323d421783bc87bf34cc23f8d3487bb1d6448943db9a860a2c6a243d991720f5e2d28646879f1c3c1e743d591a61e4441843d38386097a1e8c5c110650f3e386825e834f069c47a43cd96ca07f45b343cb91f623442e48674876f0edc48042b9857223fa1e4c28b09610f1e235890684f309e4139825c80eb01d429d8900878b09a42c28580878723d42d085f6878309a42c285c50b010efe184830504c10ef60d088f487771e643cd825e876b1d241da43b986860cb21dbc24d0e5a0ed63a68262876716843cd8580876303e407d8260875f23e424a808703d90eb6381870704bd09364808729049a1cb21d5c07101910afe15f82c504c10ea66b28d74864f0c9c5e343a7864e2f121c7c32717850e361938bc087130c9c5df40df81be2b6a1c3c0df15b10e1606f8ad68707037c56a437f81be2b4a147c28f15990df61478aca86f70a3c5644379851e2b1a1bbc28f15890a461488aae86eb0a44556437385222aaa1b8c29115510dbe1488aa686d30be4528436785f2293a1b0c2f914990d7e17c8a4a86bb0b6451742e185c2287a1adc2e114390b961728a10863f0b9450742bd94020c7c15e89f286b30c7c4f7435791de14621aac8eb0a1909664768258847f08fc35e890286a7022407643518b3617f21a6cbd917b6095e12b88fe864f2eec0008bbc86472ac42c88ab285e7194c32a86570cb2098c37c86fd12250b7e1a4833085b7067447a402381da008c07942c990ae23d402788fe854b01c403642998f3a1e7c12f4291954609a4552428f95822b0c0a4c1490b5224120a4c8f5029223e42d5890482df2ac44a08ab281bf2b3c1368ad081ab035453d400b80162a2c53d816f00160bdc17c8a8b01be29045288a6300162a345358a7482df295449d8a5681bf29ec51b89331471002e19180df05f2294c17b8a4505e628d41708a2502de0a4414c82a505920a3c0058d731ae226d2005c00b13850a3e14789d085930b6c4ed42a5859227a214cc2a513f10a461488a0882df0b7c50b40df85f20bdc16c82e105ca299c5348a5514ae29445208a43146e28c450f8a1101be0af414c89f113e627b44f0816f13bd037e50080df13f50c8e5358a78863f0c7c4ee826513bd0c7e14c89e085f3291c1358a4885ef0b641798a3285b30bdc17c82d9057a0a645018a0513fa27c44f989ed13c205b44ef42f985ca284a17bc2e114410bce17982e505be2852179c2e114450b96505800314190b8650c826714350b7e14882d9140d0a46152829113ed0a9616482a513cd0b2616d82c913b10b6e16d82df1ae235bc4d942df8016270216dc28f139d0b6614882bd13e90a46152829113c90a9616482a513ad0b2616482d91ade35b44d842d9801626fa164c28f13990af6148829913c50a46152829113a90a9615282bd1ada35ac4d742bd801626f2152c28f13950a6614889d305320a946b48d6713550a9600589b885330a3c4e3429185220a646b58d6913590a6600589ba85232724147c8ed1389002e47489b6801300244bb800a851b00244ba800a851700244b9800a84e300244b8800a84df00244b3800a800f00244a9800a800b0014491800684db0014490800684d7001448f80068007001448e80068003000448d800284d3000448c800284cf000448b800284cb000448a800284c723bc475890e84c323b4474890c84bf23ac477890a84bb23a4476890884ab237400542538da2001a128c6cf000d0936365800684971b2400342478d8e001a11bc6a5000508b6351800284531a8400142278d3e000a112c5bb000d088e2db8006843f16d4003421d8b66001a10bc5b1000d07a62d7800683bf16b400341d98ab2001a0e9c557000d07462aa8006839b154c00341c38a62000a0dfc52f000506ee2968002833714ac00141978a52000a0c5c525000d061e2918006830b147c00341738a02000a0b8c4ff000505be27e800282db13ec0014161800e13e4002415f800e13dc002415d800e13d4002415b800e13cc0024159800e13c40024157800e13bc0024155800613b40004153800613ac0004151800613a4000414f8006139c000414d80061394000414b8006138c00041478012138400541458012137c005414380121374005413f8012136c005413d80121364005413989aa0022094c4d10011049e2578008824b12b4004412389520022090c4a50011047e2248008823b111c004411b888a002208cc4430011045e220800882230d4c004410f84de0012086c26d0009042e1358004821309a4002410784ce0012082c265000903ae130800481cf097c00240e584ba0012071c22900010386113800081730874004409f82c2001204ec15d0009026e0ad800481330564002409782ae001204ac1530009024e094800081230494000408f82460002046c121000101ae08f800080d30474000406782360002031c1190001018608b800080bf0274002405d8136001202dc0970009016604a800480af024c002405581220012029c08f000901060468004807f01ac000402d80c60012014c0610009009e02f8004804b0164002402380aa0012010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x4341d0455d8a7209ac32f87690ab911ae2358906884b109407a44078f36101a2dec67711f5119e233890688df11bc48345bb8c9a23e22dcc64911f116de31b88f68b6b18d447b45b38c7623da2d8c64b11f116be2fe88f485cf0b9c48045ad80021a9a2d5c7e5120916a63f389048b4f0a2c4644587800a1b522c2c7e31209133e3f58904851b0a3426740cd819a23c22bfc67311f515f633888fa8af709ac2ae45678e5e24022adc72b120108ae000822a8a9f022c477854e8ab31cb4480455784de1de22aac6f111f9154e37788fc873b0e74481412b84d204aa174c2e912010bae175890085df0bbc48042ed85da240229dc26700d9031e06388f081a3034447840c9819223c2065c0cb11e1033e06788f0852b0a5447e402b84ca00aa0d1c1a311e90a4e14988fc874b0e94481439b8736240a299c3a112050e7e1cf890287470e8c481416384da058a226c2710899067e0cf88f482ff05fc479417982f223ca032c00300c905d60ba88f282f705ec479417d82fa23ca298c2690b0107c60f888f883e707cc47c41ef83de23e2110c007044107d60fa88f8856b0ad447f429d853a23f214dc29b11f90a5e14b88fc8a5f1edc481452d8f72240a295c5eb11e514a637388fc8a4f179447945258f76240a291c6e911f9148614688da8a3f1bb447e42bb857623fa159c2b311fd147644289068a33222448340098012237a287c881120d143633a88fa8a1718cc47b45098f62240a281c887120d135e441890688d311a4483437384ce14ca1b0c67711f50b9633788fa807b002426b403b807a00ec47e850b11e5029e1b980a715322a44547810111e1029e1b088f114d629bc1728a55014e295a280c8fb0ce2262c339417782ee23ca27fc9071172124227ec0b1015e097227dc349065d13e647a813b0356069a27bc8d5065513d6109804901d913ce589860716290ade47f82b3056e0924014826089e3215c277c82f1332209a264c4c913fd0f7e1ef8d3889db0f7c69b436186c22a12258c4b1145506760ce8a3a89d723e4044821303d913a648086b70ee61ca2273c6eb11f9139647b86570c6d1386270890489c724041a1834911fa1adc39844e19a26216468a44df985e0b1c61844dd84d614e43b6855c89b72d9432d8b6689b331e43a78c7a89ab23f414a8105052d134e30a81c504c613460028260899b2e8410d8b9e89972dcc5ba8b6516ce2d644a88b50880b1d8c48943678c8e23e21aec32b12720cd2031c6930cdd0186031806105b506960d288f4860f223c446891286070cc44af832a85f31d2c3a3891285ef10bc0b4840485b31b6428386e885ab235c287421b91f6086c34b88f4852323d42d2844e851f176c2ee825e82df099428140e38bae173c12f40938126038c12e40df91f2167432a864881ab0c1c181891081a730bc16a8c30801705bc26580df051e0b8455f829106ce0d7400582d905ee0be454f8a8f1542295453580d314aa2a3c51380b311e1034e5178a4301aa295454780d3146d03565288a3f149e299453a80d5150d0d761ae8a5f14d629ca1b3ca6b06ce29d4544800b1541132e2578ae882df2bf457d84cb15d605bc57644cb85c22aec1be838706eb12bc57342e186ea132c1b08a8905c20d9c53b44cb953a0d845418a7b15362a4449e8a8e86c30b845358a7285cb0af452d42e1857a0d7453042bd86c2132c26682e105ca132415e44cd896228b2265c19d147913264fd805113f9131e5d68007175d13165f3800517d1130e47f8bf505122fda23cc4c308f2240c68588491a11130e47e84c308f2240c684884b1a15130e4798d090832342a23ccd09082e342a1efc3df1a6a121c69943df92060f7c69a84791a650f7e1ef8906898335541468d5686d335740048d5e86cf0d745328369033a0bdc520435d86ce1304258835c8983067451f44b1944e23dc514807511e112be56e88fb0bbe2b7a0f6c1ed11f1068647c85a50d1a19320ceca37011628e204ac8f5033a02540d044ad84d60982255c24f050608aa254c7710ede244a253c47910da11ba252c63911ed127e67683e719dd127641c882c87870f0c12f449b8e4e24020efc8f5089e077c2fc449991f207d40f6808104c207fc0fd8910892f0204130449398f231ec185876b120112464838881133a22220fbc1f711f111e623c8487120511b62368906891f241c45b8791110103ae17a80eb05f5122e3c3878904bd121e45088f689031bdc380826288fb0afc14b44718e522402232c7b31205117e67687f519dd115e3b3876d04c5114e41c86d71051105e20b884111f9113e2fb88f480a3014447f420596ca08145b3440f91ea23fc207842f07c20acc0ce80e7012a0982225cd3b094234f21efcd331a6a0f7c44b89008893169448244478dae1e7441444459286068a221c3cf110111063ca879304bd10de15b88fe886b2c64596443391f616fc33b44318e622402216c3ed122110ae68e82711a3d0c2e63c830b18f510a66768cef0ffa1ffc131442784c61ac43984425926203c2210c5c11059107e6288c64883b32c41378cb2881734fc205441b8c9e23e2207c8ff085e0ada1edc3db1a91102e1ed8d4687c70f8c48044078b7a16841e244019162229448943f78fd22412120c24107ed0fe632a864e87ef1aec48143d987b223e21fac47708d50f5e46183d687c7) (ReplayFast.packedGroup 6 0x6dc226475d84be160c29847578cb2244a29dcc71190501be037853a8a4f2f2411e8bca809b01343644119823224420c3c527030e14aa3a7c16304c11d2642b82908e83197c662873b19a61cf66728cf48e7717dc2f983db0bf20dd420583868e6b195c1314731907e170442b882a8e5f2d0c5ac451f89ce264428f43738a6e0dca396c6570a8a16c210fc465043e1492282c50502dd085e11282170b751cae47e8839084f1adc0c5c523031615521dbc901076e0ed429c84268e530ed413186b10acd1c9e48188390ef61c6217bc40905ed1c9648086b7113e11c2391c90104c60ed429c8566894b23e42d2854d11860d9a23fc8a308fe24020e9c50b03a6129238cc9030da21b9a36ac6d511f11c5e480889f09d11c5633e8432815702a4055825c847b08fc11e89008e1b23f42068039052907c60f8894303e51bf62ce85ba8df320dc41846f791e605e449f817e8de3240411c830505dd135647984d50d3a05e2377c5d10b9a097a2e3c0a5066d170e2e385c304bd1bb63cb89048dd7059409546e9852e255414d43f991f216741fc46e79206149429686b30b1a098a36ec58d0b691b6e33e85c90cf11b562a086570da7106c4c385b08a1f1254250850e8da31fc43f982628d9f086c2bf41f791f207d449a81f6888b23d422283bc8d9b083410a89108d97240435c869d00e60f8a118c23104551b2601780ab02ce00aa034c13302f9019e034806708cd1b1e483849508ce1b160e581c904b91af610d82e48d771a2c33d857e8d7306ac0d783be8d4f05ac17246a5841615fa351c25d025e0db40e486a1828204aa34fc175129205da34ec1ab035e0982243c8fd0476105414a447f890e11fc48146978abe0dca1a7c34f0ee62402341c78d0f1e097a11fc23f0d7223f233bcc83190a0c2c6368c5518b919d647d85bf0cfa1432163c6f7058e23f2068c8f101a224bc065467380e60332337cccd19bd0e366608c9f0719187e63e8c8c87130e2463745f198b231ba2f7cc5918d517b661a8c48869b0d3460f45eb9812307a261cc0918490d6e1ad84c2898f131c26145e996d62dfa2f3cb6b1709134e2698b548bcb2cfc5aa45df967e2d6a257c4af16590dbe1b78b0a8b432bc458544cd86de2c12262caf116090e261c485f118b50e261bc85ef18950de61bc84cd186d0de61a684c518410d361a6835b06f20e245e8434d869a302a1adc5a106b617b45cb45a18b0217ac5c045818aa217a45b6455189a6179c5ab44d389a617945a044d3895e177c59744af86fe12bc58d437f86de0dfc58342a584ce0a921b7c37706de2bca260c60d037a134a251c8fb0ba21a4c2b0866e88f317343c082690b4216242c0442b91b2154218fc8d70c3d096e251825a857b0af453f831f09822a5a1bbc2bd06ee11e454043df88560f7a2fdc42b0bf517de2fb85fa8ce333ac67d466999d233ea332cceb19f1197e6748cf88c9f331c66c464d998e335a325cc97074d192663b8c888c8f31d4644464598ee321a321cc75190d19066288c668c7f30ac620463b985a310231ccc2d188518de1c28c14864f2e2c1934635971a0c9a319cb6316ed18865b08b768c2f2d8c5bc4611966a2d2a303cb371699002e0058b268bff002c59242bd8bfe0af452e45ff94b229c21b4cd4d06d10e1e6a5836886fb35346a843759a963542053c0a7161d0d660538b0c8017029c0058b1085c30d6457a40a78bfe0dd41c3837d014e0b8455e45ff86b22be22fec35915ed0da66a7836887b735041ed43df9a620f7a2fdcd2f07bd13b669684ec8bf334ac276442b9a0e10aa2fbcd050855132668184c88be7340426444b199fe12c21d3cca5074d0e3e651838e883b328420e8ca71955107620e8cb68be3311c2f7cc33099b3074262c34d180d0e165eb838487072f541c1437b97a60dea261cbcf06f10d361c484c3098a2f341a68bdc898b13145f544c389862fe2193cb9d064d0dc65cd837086bf2e641af44c7972a0d6a1c4c5ed0712131c5c984cd1745131e2638bb08bdb2df42f5cb690bd32d4c2f3cb3d0bcb2cac2efcb17095f2c0c1bfc36f15dd0dde54a831e86df1304257837f06ee2ad4549836e895f12bc57044c194fa11e652c8a6c833b27b40ce43a993d606721b4c3a906d213046ad436986d2358a1d4c3a908f213046ac447986d23582215c42b1a3611e4688442b88563492264c4c91a3211e468744c98856348a258c4b11a2e11e468644b1885634821d3c3a7194e32ba1d3c41d19750e3e1c78ca719590e3e20e8cb8871b0e346538ca8871b107465a4385870a0e341a68be4871b13145f94385898630021c1c383070a0d345f14385898a2fc21c1c4c317fd0dee1bd8383069a2f821c1c4c517dd0dee2618bfc86f30de41bd834d17bd0dee2628bec86f3130c5fd4327864e0de42668baa86f3131c5dc4371874e0dc42668ba886e3131c5db435f871e0d7c2668ba686bf131c5da435b871a0d6c2668ba486b7131c5d9435986b20e140538ab906f50d662578ae4863f0c7c1c1837906e22ada18fc4af15c506761af819d09620d6c18f83590991164e2c988f68baf32741a28c9a8bab1b6c195440598f231ec249840489c70d0427144ab800212aa036c2670142020c03643f587ea241a2e5c267010e01b22e2c26700e201b21d9c26907650e8647b863b12f618e2086c903020a))) (q (ReplayFast.packedGroup 6 0x31fc459c825191e1072302c2a1185d07c60f888f88c071814301461f8d1e19e2169cc2f05a630c2167cc31185e0b3c47f42d385a623fa1c6c61f071922a6346850c914f244421181b10779228e2ed8795104d22862d889850b7111fe23f88f6819b0334478489b90ae038c4134373875a0dca144c28911fd226608582608b2323e45a784db079b2d645b7437791e229ac1bb4205840a0f3448843d787ae23e2265cb7509962d3c5ac442d99da33bc24f842c819f2d940678b66826b04d42c888f2912f0284051825c90c70fbc48282610ffa218a444cc83110f33d46498ce5071e22161208cd29107022417d4881920208e417440ef81da24dc077423f9176222a11ec23d047e23f2174c90105de24bc174487b820a0b3413048778d1e0d9a207c08905f50f8647a840f11fe23d4023842f086e00b41f04875808a109203ac07511e1219e479840d10cd21c644a888a90d722e4445486980060c541304867807205da23ec8fd04ee11f2432c04501e904c6098812f11e623dc33e88950a15218e001826290bb1b0c2d6485b91ea068c49581a4881f013c20746e790721b9a3eac111023e2442341c90304be1a0c3ea485190a223ea425c77d10952166280857f0436069a428c68d0ce92136479813502f51a0633e868102f1164e078805301d904d609a85931205008e064802301d609821e9c173045a0f4a425c8b7079e222a0e2c3410661062e2aa818b0389094647e86b71072155439581c584a2098a064c0f900fe03ca02cc0c900b2032a0decb13162a06f40e282609093022417a409982ee02640bc47bb81fa03fc48847b5821e0982394c0870b890dde3ed837689c309b413144cd897a1432257c80512c22052191c4e10f6906761918aff11e2067453584cd11ea10d43f284ae869f13841a78729187e313c61c87ba85c30c8c58088f511e62bb40d982e116122c723a0c4e1069e1ca43a0473b89c21cea325c34f0c950e36394834f071912c627084b0883b0d3c20e45fd864617f2263c527098d0dee293837a8707149c1c146378a4e18da1acc32306b1175e19182e086df175c191836e814f0c8c053435b8bae149c191835a869b175c19185270699134e19185d709a5154619185d70aa10de62eb83230a4e0de462448458bae0c8c26645818bae0c8c2c08b7e90830c8c2eb84ae86ff0c8c2eb837e86ef0c8c2eb8376857b0c8c2eb82bc8c23002c30846078016181a1c4c3230a4e175c1c445f789c217da1efc4e107bd17ee27085fa8993138426445f389c217ca327c7290c9d1936394864c871f0d3c1c743a7869e32641d348258e52330a120c729198908fe11f82411201197647d84a30d26174c12f855f05c9018e03188fa8ab7132c59c8b42819f198432e8262819b033c49280cc8ab3156c4c8855890471c24385825e90430294079481f902e041e08382609033207c411857c902f0c3c18b891080eb01d447b481586820cc2409c8f9117216942dd43e392020d041f148119202315c18587b0901f1df4368852c901b175c191837f086a12bc2798b0085830b0416189109013306c47f8c3d187e201e26f8c2318063032402c3410665200e394834f1996306c47f8c0f184630fc6278c6118e2320c649838f198a334c3f58ccf198610746478c7f18da31746268801987230ec26f8c030bd51fae2708ce70f6619c42fd85f30fd30f6c2fc840b0a0d1f9e25e82e487531a3c1d44787866a0cc414080aa8bff12f448388d111f5139e41c883080170c8c2ff878715fe1e0c273800a8f0f0d64005478383662baa394ccbd0dda32fa191cab10e522ac45598783064623da3c1c13511e51ca648185931565175e0ce88f08a4f1e0c48085270f0e23f21a7c8f10bae0d3c47e45079aa60da2273c2e1014d0b663948900849723f428382d90496139a3f2c4f315d91f8e43f88790b091f8648085390eda126a3efcc1b184501a60d580688de31e9c37882608d7f22e43c8888a8d531aa435f85ac8fb72a440808a8e848f091c26747d58d5a11923a4c74911e90f0612f84410b460f02396c72d11f11f46017802a8dcf240c47e82630dce1acc12985548ef3241c45d87788dbb23dc32a86dc87a320fc1e8475d9092105c481459584be038c2ca875c843b142c10e85b68f9b01ec0374247848e16123e4c5790aee244a3e1c28506b91eee626874198c631c43a047658eca15523dcc54d0ca11ede165826080f301e403746038c06098a3dacce70ce21cec3d9ccf719b633820dccb1303722c5223dc4f3160213121e4c47b07911ec662e8c6d18fd1ebe47b85b5130216da1d4c54706cd0af653582bc833b0ea401d819c8f5b30e43d4cc0d18451866589861916291e9e480807306120f8a0d9cb1303662c523d2cc79063631ea3d1c8f304c21a7401986f68ebb0a643ae47a1999e33823b4c76911e91e7e1ba8386830b23d414885a503091e76589861516291e6e59d8b428b3323d447c85990b76088c2d747998f3a1e3a22bcc7908ae31ea0f4c5b103d20d9a3cbc83f10511e3e35585ac8f1b0a1c140825c8f172c4c3068b148f0f2f241208bca869f326c1a78c9c8f072f2411f8bca8ef3140c4d4851c8ed3169442b8291030b06142d747418c9219dc3258c930c9a0e3c3a047578ca61d5a3b2c9790aa51d862c687f30a111bf647c86550df9113629b825e836f) (q (ReplayFast.packedGroup 6 0x112c283404988960122422cb2912c62302193cc4508960c9a191c44b06451fae22587ea869f3114225834e9007112c6228802833b258c594819c901b2ca44b1880c8e83112c3a0473b88961cea2f6cc450bd919066228640883f311420f436f92c60dba1adcb2912c60d6a1a6c96316520d32269c9631652134a2a8c96316521542308c963108916064b18b290b010dfe4b1837e857b258c15e4435965210d2293cb290c21002e594800b166a2d321c4cc451652258c293838887b7112c1ed440b8896102a4e4cc451899271e5948b32938b2ca459849c3988a313a2c2c4410b461612472c1ad04411cd64838473090611ba299c90708de253c234412b91ea1a4c28b88ec8247195439a4031825e04aa015c0310055040e107810311c904662998119073a048c29949c191fa0d0c38649bf9206241c239846f02420e921bccb29188a258c60d83788fd3112c2fd87e8937b2dc459d85e4937720ec2e48828937309140bc49b7848a05da420cb2912c6211421a8783108114462888504936b179c1af49b191e600e44d844ff8f2213fa4d9c9071126135a4d8c8f3025e10540bb41f790721e14414409b813607da04fc10f013e098236dc68f0db526be47e84150525112e22589051a76231469e444b889623e2303cb291666181a265cb5f099526b648388d10f2214624d5c65b040623e24d4c289015a0caa4d0c4bd0af917662ec816b11e9265e09786a08ab723e45a88b5d0ab511b6483849508cd0b1e61782c71861119e483846d08cd009e0138260932b31fc2724993868625b223ec03708f926464428ce487eb241c24a83f4884320fc210498b8ba613c24c4c9030fe214924c2c5e9098d2606481823b08ee0e924bcc097013e07da49ac2fd126a0bfa178c3bf05e125de5b2820116cd25d61ae88f092e7080c59c8b6716860f324b8c33312c20cc24b6c0a5066525a64b18a7b0fb60dfa4b3c49509d525961bb896394aa02b452b495f968a2d64497495b8d0a309a4acc34112af029419849558dae1b6412f495384ba254604382f4929b240c41c852488db25ac236494790ae1dec41649458bb614c21fbc3f7132e133a252c8f90d36129220cc3150ece10624a0c03b0072154a068c8f101f6034249ec35f16de2e0a272c8b3199d0876272821c921704bc1ce437185ce016c177435f8a4e0d7a193c5270c2e2d7c1938b730c6e2e1c31f8371083e1a143218c270c9630f432f8c4f12161cea263c527098d24ee29383708c6b149c31a475d8a4e0c9a1a6c52706990de6293837889c3240444a84708833138413042458eba106447e40b1848a08aa024ccdb120a107467283230ce2333c39d8ccb08be33d2015c0b1009200aa068c8f10066034249cc2ff00ae0bd228ec907112a1c1428e4937985220223c4c78911b5141e62e8c730c92192c32f85f707b6141c20585f90be633d4672888511be24ce64186770f371364634472196e6132c26d879a8e3f12f4468846e83b3013c078418b83b21c8438f818a8f57105c3d586ed0739186e589861b162924be5b88b390bc924ae6788cf308be332c33747b799da33bc3ff84aa85b330bc61880d30f6d04d609a88f682b7056c0af82d8813b02741d2450b8416142a473c51711cd01f603e80f28d1319ec344850c924f30bc2408c309247013c15949218b4614c21f9c43b07e620ba48fc47f08ee146220cc4170832240c41d88f2923b022417a45279722082c5c740a78a4e029c48d8b08814f029c590491b96262c54580894d15fd12ae67684ab19dd10ee21d88fe8a13240c2c786b70a122684232445191fe092417f810b05710eae23f84510a310cde19b834706762442176c8f104ba02ac1d540c780e6031c02e82ec912f225c15247438116095c3a182f49233157c2b0825e922f23fc02782b2922b06c40d68910921f1e14445490d90622624413490b98c233d4484cc7119ca320c46f888491df2bb42d088f3163a2c7c0d98aff09890d161a288fc91d309d4474421d843a098a476c8f501c6113a3a8c8b30c0731fc64084d918d217ba1eec75107b9180642b86030b821802475c2c905b523a619e833491cf23d434d829090c733c426446338d1e0b9230bc6330c2e2d945b38b5d16a225445a7464f849e0bd2326c0ad0af90e9e6178c3109be1bfc47e4241874e09021bdc3a70c990d7e1af837a86b30d645904527814e2c8a120c2410c9d10761208cd4870b107463e8c9087070e0c2938385182d20961c18c128d0b0e0c608441d883a20921c7cc95071d183e185890108ae184c30784048877241442b843b11e9082e342820b11e11a16479868511ed0dce0a8837287a3215c3c883d0901f203c481406980d223ca3ccc27506651c5636b87988d771c5447d46978d7623ea2acc5370d2d0f060aa83c08147012405144ab87e2218a1b2c365046a12aa29ec55912010ea61d488f88a3f147c47e45358a7a14d434b46e98dd223f22d0c5fd0b4119ce33988f091cb01f407948e39122241a470c6b7113e1cca46fcc93071d1de64838705112a1de246ec705120d236e2c48530913b1e444834521913a148246cc6c10ed2098a46bc3c104bd23561b5836d04b90f060a8814d078102b605688f091a703cc49580f48c97192c32640a38146059c3e848c988be2412463c2cf05a62442460c37f108210d40d98afe916b) (ReplayFast.packedGroup 6 0x1c9a548c21b11d91e3e2ed828f12aa1e3a547c57f131e0d82546c44109dd2a2e48388d113d12a2644a8a8791a221aa476c25f02e223b2542c6d50dfa098a541c895120d2a0646288b908cd29d613682d886b720244e18c1b11fe332c4818c6911f22d3c26d834d06b6200451f89c918aa318c19b830b18e219144598c8314e929f626d8b5094db29b426344ad99da33bc21483f107de12b24a3c839128d139637b817f113e240a0bfc6f702fe04d4232429b95da175c0538607138e2d1c30b875d057a23bc4e28b4309962e1c49d8383104a306c61386391012270c32088ff15fe23d4665890319b6241463488f314d606742f285e9098e200451f89c918aa318c50a830b18e233b467786430cee0fbc3fe864b11be1834442834d09c90a4e48288f3052623e453e879111f6234428788f1053623fa4eec8d513fd0a6e47e834304ea0a6c153891c84032d945b3820113b929fe0b289fe94fb23f4478834311e6241c14988f9092a23fc13a829b054e247253cc21301d9024e483846d0d8e072c0494a778112084c07747b1809227243d888b294d32d445b7892f14d2033a101cb6516ce033c101820109a1282e67287eb0ce2333c665845f14150a4e48288f711f60a4c46886be85270a4c47f4a75999e192c3d6c8df110a1faa272c7eb066e1392149c8fd11e20d0c48388f30072241421d82750526091420a89030ef629d46028aed0bae029c30389c716722d1c30b837711de27145a184cb0c6a18dc5bd8b8712761a1447e84df0c7623cc47883431836309c61e89c30c8223ec01c8293082a23dc26d898f0ba629942ef8b6f17060d7c3d689c9191627f253ac82f097a0d72502c1ad140929ce20e8ce494e304bc12e4a6f898e1834536ca310bd126562258c5d0cee33b46778c6d11be0fc43ff888510d226543f54a698f3a10d252bccdb120a285446f8ced19de01241f887ff14ad299e099811894cb2bb447988f5160206cc5264a6385120d72530c0ad05c9122e245882c94bf31e463d831986220c644884a5d81aa0bfa52dcb0103322bfa52cc26d04c127ae27e832a88332e1c49d431b8636106244cc8fd007227aa016c939005a226214acb1d13890a4e1498294934720ac4d1882694af21a445a4a5589822c52529cc3913912946109835285270a8c1494a4f8f460ec45004a4d898a10d2525c28906b929260dd8366948f098424b881700ba08341104a4580aa017c17d4a078d3a281c48a4a43830605e2520cc5d18d928fe6658809138631846348c710c92192c66d89051002200c4e48c7918f61e9450a876d0f6d28f604282f4905b20b44c78830947720e43bd829d131e20b251cc26712a928de0a084ea8b8f171c6774a3391be31fc51949cb91be272a51ac4351689096607582f504ae0962514c4ef0f571eac41549fd920a33f44818a2913fa34a2519c8b3009110f609c843c946310d42f24a2f877e125a1d3cc2f18620e9c37d8912945b09144154a2b98f231ec3d284189453336c48289031992117c50a44ff89fe241a513c4ed081528966078c2288331db420c43c391ea038c1e14a238bca2612510cc3913923172165cc2f059630c250fc80113912876200888a94371adc4a6460d96262c540de826b0c1928666348b5d0e422e1c49d868516b22dbc31d8c27170630f41af89c3181a1904611834e942f021c12e49bd968a2d3c2c88b59137928566348c631419125e17f82fb0492125a509cb8306bd284621a8b4516b1283e12782f4941b31c432486770c96237c32f888519ca282e67a85f30fd10a6e14d88fc92530974273c24f045501ee40b807b05f90a763bd84e685370a74494829a941309144184a07890624e2057c0af010a03b24e5c65f110a1cf639e873a8b8f0fbc1f88260866f317c6368603139631fa051c9030b8e0d1c19d80a511e6028c4df8337122a1eec108820702fa234c06480690f4604bc04280b104b9281610381789407168c46d4a0180fe234a4fec77b11a227f22dbc5b70b6a082c4e6458d8d6e20e42c64597842203c22c1c5830b2e25124ffc1c9132d1afe44a86be93fb224443549fb811203ba234c47f08d127e633e88f689c723c41fd87c311fd062e1a18839113e1c5c271853712aa062a4fbc91900c515262a4855893eb1adc41c889f08c90d361a683790bda27ce26f8c02894b129448249f18f22234445b88708e4f1c9c481458d8b1a1ef24f7c5eb0bd927b6355885c866f26fc19b49eb91fa0d0c14a46b58d6a1ef24f4c907112a135a4d5c3b108491a565b289ab16cd002634a800893cf23ec46885c90af9279635b849a915722ac48949e38f7603c24eacaff13aa23d24f0c8450bca17a23d6cc1b11fe23f460284df0f591e262e7859f0f111c9e395872693ab18444ea48638cbe221443149df8c96197a4eec9ab04c1276e47d88d100c527663d2826113af31e418a8c7a93ab10d43f288449003306c47f8c0f184620023bbc7770011218e6728ccf19ea338443187e890d331e463d87a510d2115a407c90302b205742c6880e8c2b240c35a89888c1b183430a826293a72d945b749d184d6098a4e7c89511ed1fee38486be8d871c1436187148ff31fe43fd89128b0b24142c2825e939b04d40be49cb86163152495c90519b6338449549638bf2102a460c47308ea2442283c9ad12090dde4b183768897)))) (q (q (ReplayFast.packedGroup 6 0x1a44788a6311f620b412284ef11e6176448288f70d7e34a426d8a3b1996240c6348cfd0872108c49680a3014a25ac0cc8267010a1e3c4698257147a120c14687ba8147028c13a82a3180630bc60d8c0d0c7624dc61189c3187219044e48c6318e2192433b837b16f617a426385eb0bda317c6368c8b14ad0a361a38209051906661b68198807f23e448288f700d223c4531843b11f6228c3478a93007e1e4c48c828f05c900fe47b88f911f61a3c4828a930d7e34a457685d7014e181c4e38b39168e185c5a78b5d09b62dcc31a843b052601a44788a631476332c4818cfd09de262c416828f0f1e0b8441e88370d56095c4e288ff18362d0c2c88b8912760e0c14d8195120a0a4c47d88f711f22a4c21d84ef11fe24b43c782570d7e01a44788a631476240c479836d007e23c447d88f711f22a4c21d829309de0a3c000890500d2298c51d890306da02ac57685d7014e181c4e38b39168e185c5a78b5d09b62dcc31a898b05c227145a18591171224ec1c188ff18361a3c36a86bf1a52332c66d8cfd118a116c37e8b7b19160cac18182a30f1a300c61787cd0956286201fc46705ea00fc0cc429b853623144568987117e129c23782f505fe11dc045841b0ca61d5c254876308610a6e5a78b5d11f2136c5b98591171224ec5bd8b8306be209461382570d1e241436a8cdb18d21bf4645835d04ea0a8c6018c2f1432303431f8c3d19de12ac61189c30f9e1e9461c864106ce2724321808b18c6192c17e8c710612320c62a8a4114ad066646a878d0d91065647c890511ee1afc149806911e2298c21d88fb14762ce447a898b032a29ec15e88ef138a2d0c2c887db11f234a426d8b4f19fa2dec5c1835f19160a6a0cac79311ea1694549812b088101a647d88f1120a23cc094850f0dda1e443bd87930f2a241c48184b3032a12544ee8069014a022410988d305f603ac01180fd01fe1a8c0998198817305944cb4069920a143c3c9879511f623cc47b829311e21e4448386ed0ef606544ee84950172240c2ff843b11fe24b44f0882b048a23cc47f818f0bfe24b44f08919096604a431989a10d7a082c034418f892a0aac143828112a2254c0b286cc80d323fc4968423092a23cc27384510d9201a40c789fc80d323cc03487a3002a29145238311092d27f60b2825d03960eba4f0c5d9051e27fc133878d09ce1b2412e49dd896617fc09488f50ba627dc1ad88fe8d47240c07e80ff14ce0ec21adc49512060294044891d110603ac158842501fa03fc1d881330232066608b87bb118204941cf419591e610ec47b8b39052623c447d85ff0a1e24143c889070d4606cc57685d7014e181c4e38b470c2e2dec3ae8b4f16ba23e426d8b73170e24ec1c1877b120634a43ca879319fa23fc60d89dd13c220ac122863314f61f6c15e88ef138a2d0c2c88b8306be209461386391012270c3208a6b03122c04645835a831302944968199015e23cc3468199032a062426681d90d02082c05f817d12da04bc3c64633923218ca4f0c8f303662bb42eb80a70c0e271c5a3861716f61d745a78b5d11f2136c5b98b8712760e0c2ff8cfd0ba60a3c58082e115260ddc4e28a7b14ca1f6c2f289bd0bd22e0c263835f181e209449b8c29138618e43208c8b14d60d6a4eecc1b15da175c0538607138e2d1c30b8b7b0eba2d3c5ae88f909b62dcc5c3893b070624143c8877b120634a43ca88f319fa0a244aa8c8b014a2a4c1bb8333100a29ec477834318aa1f6c4e28c0316861a142c88c27170618e41af841f147e131c53589e08d4723e426d8b4f16f624143c88d290f2a1e4c3bd88f319fa23d432e8a7b14d60ddc3ed8c8b13aa23bc4e289bd17060d7c14d450f91ee23ec48285ff0526262c47a88f111e61a8c4ee85ff0a1e2a2c4c588f5087613bc2ed80b91476240c2ac88fe93bb084c4fd892d11fd1a8e57685d7014e181c4e38b39168e185c47b88fb15162dec3ae89050bfe0a4c4c582e1138a2d0c2658b8712760e0c47a843b09de176c47985d9096604a44788cdb19fa23e45a7859109b62a245c18d2906be20944fe8a3b105a240c6658245152a29ec05282bd14ca17942f484c7181e24dc61489c30c7219045278c8b142a20044e445598bb22a2c49689dd04ce1564366808b0d92193c35149dd8bb20a3c3c7800104ae254436686c90d451b3614389dd0f190c460d68816817312cc094828912aa23fc133853715261564211892d01161b2417d864f04ba07240a081f103da02e409386cd01aa0c4429e847f113e2254235836d1205293e47b88f319da33bc24f87ff07da0fbc1f887bb149e234c105892500fe12ac34e8657109a0e8254bc0fb035e019254ac293087623ec47b8b3911e217fc482898b151613bc2ed8b7b11f22d3c5448d2905c227145a1859117060d7c4fe8a3b15da175c05389c7168e132c5c3893b104a136c30386170eba0e0c67e868f0daa306c61386391012270c3208c8b152a131c2f485e506ee299254ac8091386332c4818cdb120a20044e48a3f142a31546768cef08520d0423b83f107de000c178807304c127f657685d7014e271c5a382e1138a2d0c2658b871276209426d86070c2e1d741c18cfd051225546458c1b0a6e0ddc6138a650c7220242f289c30bd219042638801139227f4052896d100a1c5c62a8a3e9527151c2ac4727913e) (q (ReplayFast.packedGroup 6 0x23c401088f308760024220895504ca14144158245000a04ac479802111f623c44d188ff044a1bb4482877b0f22241c47a85d30f2a00244aa84410a0a10ec4158245000a09943c98129096627dc23488f5120e1f9c10d88ff13ee029404484a512a203cc09c806c825722b4095846d014a241c0e581c9129e1e3412e846f09f608ac23f83b70562090c13689aa825723d42e986930255144e052843b068211dc4b68a2905022544097808304b911a605281cb03921e3412e822b0562090c0b7c6a3084904e605e8332800b23d42e98903120a10ec47c816f0a1e230c3468291014a022c2a285990fce0144131828d01da03d400281390d45002647d88f50ba624141128791120e1dec37688ff134623c401088f30876099c0a5853706e61524045854b11f21294525882b107a20dc00481c90a25002605289ff08d214f439b85010012272a289c78d06b912960528907120604a425987e7043603bc4a880f300960ac407e80ff045609740e4812f0232045c3dd88c1090a0f1a112c22511ed077e2d1887682df129447a412b8a2223d40ef812b0a2e25ec2cd816f076a1b943718566844b23ec1128a410bfe295c46888ff11e223ec4d1843b0042241450a8513039607243c6835c8a27241423686c08a0b144c2824a7d85460d723a2c92d033229fc3c6835c83bf23d428b851102de077c37283b68d83240c51d889f12aa1624232422594ae23ec5208c8b11a234a44d185ff119e263c4668aed0bae029c30389c708760084482837711de27145a4861714d6306c47f88f109b223cc67e88f9169e136c5ae8b730c6a299c6658b39168616445c4893b070629f448288f9118615343478877044a16c42d18955127e20b42888837150a0ed43ab86c10e8929f653d87db014a1dd442289ff1806179462a86850bce309c1af86391012107c4e18c610c8a192c53784c716f617a2537cc8b183623fc40085eb139231746398c8311be01244598c7f0be217b41ae82a3185d299e51d8a0312a9295e47b814b04ce23ec52088d1134617fc21d8021120a285447f88f10a6e0dcc2a588f9014a27fc523890308da0724218425980720d0c12c4a4f920a240c5258a3a948f28ec38b8289065d290621d8021120a23ec4d184ef0bba27f44c588f511fe24b447880a511ee28661b985490116152c53c88f8942b241c468848e81270a0404949ff86820cc24fec5db0bba24fa3fcc7f919dd21de47c854d10ed1ee646185a30f712786121822a93bb0ec4078427f841615f2015c27f005513d627a86c4939719ec17c49b582ce059412e45818b02131a4d1c8fd11e223fc3bac275132500ae0b3802a8e8b1dd43a245c78b8e33b24cccb7b14251e7e3cf8d530bfe0da2287c8f911861a342874009917a00223a0c8f511f2230c34685a50e820d9a4cbc68d05c9167604580ee8aa72dbc4da435b86b6257a294c9c90895119648188390d6e11921fbc553133214a2112c90511f2230c2ce83f7044a16e24c3c5a3127d25ce64189ca92a30abc076473d8cbe1cf249fc95513da097a456c90708ee14ca069c5ed185e30c4069870109591f3e21a85de8f632ce42c047418a9623b2366c885199e33946708cf519e2063e2f9818e8d93091420a83f30d371dec481455991f2230c2a6869b0a1f16941b344ed88b6268a0bdc17d124a05ea170c2e11389129e47789c4891713344bf89a088eb30ec4e4445b9072176c2ee8955091510fe13a835c887b086c28643a58762234a0fec1fd12210d6e53e8b6e869f0d0c14f429391ea2c040d98378805b00b417f425b867a0cca12cc2bf053d065621a800512e606f2051c809138623fc63480a3069e272416382cb14de20020c7c3df09620f6c276837d08160da2051cc69142a12f43a0406992060e9449f839e807f17b4301402191ee241447d819500d223ec4788293120a10ec5318a3b120600fc24a80a3014a022448e818f11a211b419581c903961e3407082590126096c27a8021087e10f4077418f807e028c47888f300d210ec482829311f6298c51d8903051a23fc24a891d0112029415880ef14a204e447a818f06b5065648387911515063e376898a814700fc47880690876241414988fb14c628ec48180a311a211b40e481cb086223fa051c03f120a0a4c47d806911e223dc47988ff14c610ec45180a311ea125451d8903125a063c364845b0dda1e440ca445b887615642774451928a04d40ba44318f1a0d72188ca93051e18ca0cac4e70d8d028e2e9898b0f2627da01fc8f711f62ce414988f100d200fc64588d106ba029440a830318aa300c47f8aed0bae029c30389c7168e185c5a78b5d11f2136c5b986350c6e2414694843b14c628ec67e82a3185e306c5bd80a3138a0ddc47740a38c7e107c5a78b5d11f2136c5b98ccb1206336c4828c69168616445c4893b0d0a309c61e89c318c231c4324864b14322e0c6768cef06be1ffc1f88c0d10d2308c6418c3911be1ec201fc8f711f223ec47988f100d210ec482829314c628ec481828d0d7e065401f80a30dda1cd447f829b814a10e4211892d0f7603c4108891106760cc2146c41308ea0a32051caed0bae029c30389c716722d1c30b8b4f16ba23dc47c84db16e618d401f8a7b057a23bc4e28b430b222e2449d8383032a241414988fb131629942f285e706be209447f843b0526) (ReplayFast.packedGroup 6 0x1dd460185d7014e181c4e38b490c2e1f6c53d8845168a132c31a8637037627c46948c1b1916136409484b316f62e1c49d8685184e18e40818b4506b62ce42ef410397060d7c40489c30c820c7c5a8811912da1dcc1a0833b02062c4c58a878b023607040ad891105621832081c8ff01e61f6c53d8cfd06820cec62a8c610c8a192c0818c7318ba272459c85811001040e64188df110a339433885f707b61e7c20585f90be6040c67a43e993fe315418f8b5112be2e2449d8685184e18e45bd841f17060d7c40489c318c219143258a6f098e1ec43c5879d076a14f423f8532855f0fa41f583b08233240c21d8289055e1e344158425025e091407e80ff0231040e21681030b8d0c7e47a890511e6230c34685a50a1a0a440c286510b5e19ec02883570cae195409184250a36236407c831f0b5613043fb861c876f240c2e985d911ea084c211892d08721d1427c80f1033212cc1db44a591fe02b43bd898b11ea084c496835284a70d0438b418b831623da121c44113fa13ba0c5cb4f15da175c053860711f2136c31089c70042241447d89a3000a090c53d82bd11de27145a48b5d16e618d447887db13e234a4461843b191602b426c88ff18361dd460186370316263c2ff866d13fe2dec39686fd18aa2e1c493893b0c7e1a1420f8c27187a270c630864504a61dec523853714cd094e665864b04a602b44ff8c55057a23bc4e288f909b62d3c4828aed11e610ec67e815102a604ac3a08a6b160229940d984d3137a179c2f4835f098e29ba129c44108e605542d189210b0a0d9c2dd862b0e7218a429e418b8876008448288fb1346001447888ff048627c405688f3031627fc12984a511e610ec010890511f6268c0028a15031623c405688ff048627fc129890313e2174c2ed88f508e624b421c842304ce066409044a589de1bb43ca87930e8224b421c84230241094e3bd8a4709de14dc4fe418b8876008448288fb1346001450a88f111fe23e4121877518062d3c57685d7014e181c26d8621138e29ec15e88ef138a2d245ae8b730c6a18dc60d87db13e234a464580ad19b613644798cfd025212cc5bd84a504a628ec3bd828909de27f42ed866b03760fe40c54253970e332c49d8685184e18e427d8b4f15da175c053860711f2136c31089c714f60af447789c516922d745b986350c6e2e1c49d86851836309c31c8ccb11fe1f6c64580ad11e610ec67e82890dae25b41a0833b18aa107c12984ef0f2a11043a0812b14d606cc4968423160229942698311137a179c2f4814506be131c21688091002270c4e48c61089513ee451847302a604ac3a08a6b160229940d984d3137a179c2f4835f098e202440089c31392190463186450c962ce41bc8c5f18e6320c46f88850fd6333c4598c7f0be20e2462a8c2f05462012252c9030d6e28ec3bd889f129a0a2427787f30bb6062a239c441127d094e5a78aed0bae029c30388f909b618844e38a7b057a23bc4e28b4916ba2dcc31a8637170e24ec3428c1b184e18e420f88ff0fb6230c05688f319fa174c33588f51602299439686fd036624b421189bd14d6249c1888b8309a630f40a2835f0bd2270c21684c718c22004294424391f2230c2af88770882261a0c5c96d0682062a112c68d0e91002662e8c73190617c4519400591ee23ec4d18905044a1e443bd88f1048617fc40e88cf131e233447f8005125a1bb401082530882099400488f3084610e449686ed024223e446185110a9a1a3c43b83f90b622a143e087d3076a0a6a1dbc0fd01fe1eec15883b0824302944838903051a0cc419d831108e601a4090846e86231eec2cb891085371ac42c386f50de61d5a121c8f70536090c48282250f221bb447d8005004223c447f892d04a611041328008853710ec47d89a3120a08943ca8793004223c447f8005125a094c23682450486108c21c8791120e1dec48186ed11e612cc1db8905044a1e44483800511e623ec4d188f104861bb43bd843b0f2a1e4c01088ff125a094c236828f106e20f42208265120629fc3f3869705361a6417c890712061bb447f84a503960c42252c6ed0f1a139c12e43b7814a0dcc2124311920e12541fa846b08fe14f403a85cb0f1a24a214dc32909ce02aa129c0a504a5090e47b88f911fe00144968905044a1e44483877b12061e4c3ca86ed11f6268c478802111e610ec188828d076e02941218253051e20ac122829a88db0a3c4aa882a853726fc14d43b791f2230c3c987950a921534347828f088225542d88a610cf21ddc41585110ca6196409186250c4e27fc41b84a904990c4647d88ff000a108c21c892d120a08943c889070ef6240c3c987950dda268c478802111e610ec2598311014a090c129828f0fce20ac10d824501e20dce07e80ff0f761a8c158c8c107d201a2129c14b1431090e36c8a1912a908ae2e98996800b001447b41398f762082095c8f90a961a341eb400591f623d42e98905044a1e4437688ff134623c4010843b000a17fc405881d025624141128791120e1dec48188f1000a17fc47f802104ce052c1b9854b11f211b40e48430825711041328505001223d42e9890511f2143c461868d0b4a0a442a2859902da1dd446c82630a3e094c2d540f381f621d2004c35d05021b1a002c8fb11ea174c48282250f22241c3bd89030f261e5437688ff1346))) (q (q (ReplayFast.packedGroup 6 0x174c3a483d9120e028c25e84bb0fce070c0b888f10882262c413816f05122262051c6e51996240c30988fb07fa23d448288f90d1a169414881bf06ce1b8448288f911ea174c4308cfd0d1a0f644838d2915fe028c47f42918dc223d4309890511f223ec34683d70ba621843728ccb12060ff467e83d9120e34a457f88ff0e2a08dc22082910e221c4c21588f90d1a24142d288f7014606841b386570a9d1c5647a85d3120a23e44308cfd0d1a0f64694890715fe085c051c8f9120a2dec4618c0319162bb42eb8b09169e029c00588f311ee2ce426d8965168e18842628b5d07b60d7c3908b43083216443428a13181a24dc614863907d2028a372c8fb07fa23d448288610dca23fc21f88f08dcb23f451d8a6311e10f66482879107b1085e47a88f9120a16940c28367042e16ea1ebc73f07ad034e14084e68147300c6068c6911f223dc26d8b3911fa336c4828b4f1836308c0518ced19de1ffc3fe83f107de21a43068643086a192c2cb85eb0c160edc638867711be012445980d302310f6647c8905117223d42d283d91026061410bc1cd042d0d3e13a803914fa0d3a371c77511e11b8618180a511e11b7e3c689ea87fb0ff44ba46c786760cc2360c2d904d6249a357c3430f311a8e5a185908cdb02bc12e461389c6001224ec95509390be61da861305f1133e0528970842f133c123821704c5165e5a7859711f100fe2f5803e8cab06742f2437d919619fc286436986fa0da207ac07f01e9190632f8c5d0e7631cc44446378a6e1c9231ac8430fda14922e8c825184d145e53a892680db072c03643858bde0e12148c8f50d1a174428b82908c6725f420d4007800e244a30ec8f50b4a06142d785e704c5182e60d88ff181e131c6118c0309be294a207c495081d182647c8495039228da1adc5df06b514ce0508532870f1abc42e427d91fa09f44e0437586ea0e1a303c08705f517e647d868d06c106560ca89d28bd3164450945e78c12182c48945b7857a13122cecc3d0711165e47b8b3909b6288a2c3c3fb0009161660184c68b0717c43a8456781aa0bea299c08501e90dce1b989028a530edc506451398e6320a282c03300c913ee3ef8a5283832c4c0e08b14898f130c23a8c1b0bd5129623f84770a7906565a888f914d2065449744a194aa2c4a063c8f1018e2402007c00f0022225a234c7950b050e0e31a838288171d741c143f38c6a18da1edc75d0c6d0df61ed837c86eb0f6c1ba43e9938619021dbc9c318c50e264e18c6086b30d644e340a7814e271a1bbcb8912750d7e58f89c486af241446284a111f10cde468890e863f18cc47d42b18c6623ea157c9f711f50aa63d785b6854b259c47c428d86da29fa121c4b30519062e3c08a0283132a3c47d416f848a0fca0adc7090e290486028835682330cdc408409f80be027a002c00511fd040e01980fb035e010c032400591ee2bb42eb80a70c0e271c00288fb02060ddc47789c51692185c2b08a7b11e629ac47887db108a2d1426586350876008448289a3142a1dd4601863702421b6451d89030bba09940a7814b029a336c4f88d2901261dd46018b45087628ec6658903015a04a42ff84b316f611b42778b87048a1bb449d84690d0a2ce42ef835b17060d7c60689371852270c31c864102b610ec27786ed12060d04289896d12620a9408c415b98aa056c60d8c610eea300c60680f3191610ec6118c39139205bc496821313f505be67e844b19de171c3e08a910191056e61782cb055205ba090c8ff11ee23c421d8021120a23ec4d18005015a285426c810302b627fc62a88f30db228ec57685d7014e271c1bb88ef138a2d242b08a7b14d61f6c4228b45099626f45c4893b0eea300c34286070c2e18d41c188f911862d3c66585dd029e05346458cfd13e21d0426d8d29036624b4090866d16f61cb437e8b83124e0d7c60681890c7624dc269841f138617a463084c70c8a192c5374121887224b4211843b09de1bb409041899602296c2ce850e82b72bb42eb80a7138e0ddc47789c51692158453d88f314d61f6c4228b45099626f45c4893b0eea300c34286070c2e18d41c18b4f11f210ec36c8a3b1996240c2ee814f0296053464580ad19fa04a42ff84b316f611b42778b83048a1bb43c8835f1a52303447b8b39126e30a43a084db0bca270c31c892d0bd2190426388011392318c322864b02b623e44618c2f18620b1c16582a30e021b8436f86a3066603d41a0808b01be1c8a0adcc1b11f2136c5bd8a7b15da23cc3ed8845169e17942f484c70bd606cc2f68c5f18e6320c46f88850fd6333c4598c7f07120624580411b8f62131a081c18b087623ec4d188f1020623442ff88ff149e024e1ae82870125040e21d8021120a23ec4d1824311ee23fc0c5843b0042241447d89a3000a02b450a88f111e6099c2af84a512060edc27786ed0206108c49684390e8a109425980fd01fe1eec46082af00d1040e21d89a311e623ec4788021120a285400280ad031623fc133855f15da065c535837711de271425283b709de1bb466587751806175c0538607138e2d2430b87db14f621145a284cb0c6a18dc0dd89f11a52306c64584d919fa23d457f83e915fe23d421d89a311e623ec4788021120a285400280ad031623fc133855f15da336c0cb8a6b06ee23bc4e284a5076e13bc3768ccb1206) (ReplayFast.packedGroup 6 0x11b6142835c879b1b5c48c438f891a24421b9c48d00790d6e33e857c85e32d0c1e68a128553168414a847b06bd0a6e1dd885c820b02544ee407d81f201f2072c0e5020a0ad211bc81f092d08b663481190cee22cc1c786cc843b013c24a8a510112193c27e41d98cfa04a20dfcb3916860d6c47b419b897a234448341938a06269c26b41298afa25fc2864005800a23da092ca6512bd028e5b78376805f1b640ef4005805e049400288fb11e6028c0d98b4f11f22bb42eb80a70016136c3108193097a12ec5bd8965191633f42d0829516922d745b98419070604a447e8c050d0a23fc26f890519b618ec0cd85d30bb617745328823075a257c6948c691426303449b83e9037e23f41448415113223c20dfc9031992117c2948a530b2e130a0cdc8f3000a064c25e812911fa241401782890d9222644784129814600140c984bd09760494017843b11f60a2411686e50db234a448281df02a21c1c0df819b038604a44788b7b11f2136c5a78aed0bae029c47981b3097a25942d0829516922d745b98419097608ac532895f1426209400586210706306c613863910120fa4580890519fa322c0ec8b7b11f2136c5a78aed0bae029c47981b312ca168414a8b4916ba2dcc20c822b14ca257c5098825001618841c18c1b184e18e440483e9101231a466d8905183623fc64588f90b2e182c1db8c710c9219dc46f82410536117c44f86dd0a52197c66485f7082a0da460189630bd617cc67a8ce5083a22cc08c85ed185e30c416389270e02087432b82368537322c4818a3f18aa029440241d989de0c7c052877b14d629ec40289030fb631542698985147d04a64788125087623ec017822d000a064c25e84bb0db2028c47f890503be070c0a88423096623e409488f303b223cc051816b032600145bd81b315da23e425e89650b420a545a7843b11f612ec092802f045a1b6447f890503be070c1158a6512be284c09482890966264c6018c0d09b6175c0538b4916ba2dcc20c8825001618841c18c1b184e18e440483e90e0e31a40cd815119b61b946948cfd19160a6c2cb845f113e1b7426385eb076e31c4324867711be090432f85f706d2258c2f98cf519ca107445981190bda30bc16782cb124e0a9c503850a83b313bc3f3831f014a1bb43bd821b06e6076211bc6630da5077e1478a8c832723ec47c8125120e267438a8904805f00bc47b418384921e8a017c43b11f6028c47f842f120a23cc01788fd030623cc01788ff11fa09d444c88f08307091420a869b105900be21d88fb014623fc482842f1476332c48188f909b62d3c57685d7014e2ce45a38b5d16e6077c0028b7b083223cc0d984bd12ca168414a8b430b22284c412800b0c420e0c25988a3024a1c446948cdb19fa108c094802f125a10bc21d819302ce05ac0b288270dda08dc069831f0cd900be0178245082a20b44158c03046e174c2ee8c0d08da29941d689371852322c0df859718d218e426383e90a5233b467783ed0ffe1efc3e083a906ce16e410d8657095623c403f8138805f23c447f843b11f6028c482842f1476240c47c800503be12f44b28b7b0966228c09287111a5233f4211892d025223cc14d8827014a1bb411b80d3063e0dcc29981d90436060c2868681041600bc538817c853723e426d8b4f15da175c0538b39168e2d745b9841911e606cc2d08295168616445098825001618841c18c1b184e18e440483e91996240c66d89050ba6177453283ad0b2e31a4645860b0a5228fc6768cef18aa0fbc1f887fd0ffe1c6c38e834108ee0a6c15481af05e21a7214dc47719da33bc1f88657024612ac00182f083bf049447d88f9120e267438a8904824b161c002c00505120d74478411791f2230c0ef400591e223cc092843b0e46091447d882d014623fc482877b1206105447e8505000a1c1c3c9828f105623344678795075a104c4cd8791087224b408b86ed11ee1b7c47c88c30d1e153436a891910ee144436986fd04c61f043e9829a8dbf0294363873506211416282828906ba23c2282c0a311fe241438b8723004204941228117087623ec4798711105a1dec48184130dda24143bd89030e6a10e449688f311ee23c447c8957014a1eec19d83110e6e244448a868f011603a410382210cb61b4a092c12511e10d3e10d868f015e1b7a092c723087623ec479812511fe24141a788fd149628ea092c12511fa02941814125920a1c5c1fe80a50d8e1c8c48188f3048610ec47d86e511f2028c47b832b0e721a3c47f892d084610e453e828705561cb44b588d5010a1cdc2418301062e0c4c092869d073604cc13083b10a091cb647c89bf06e6244448a82070422088439680f68e731c5c1fe8957014a0cac363890311e6090c21d88fb0e461b9405188ff125a108c21c828706221cd446a8533015e030405f819314851cde3dd8911042203da396c65b0e4b022c369c6d311f11c463858709051e1c42372c70b0e120a3c3724723814610bc47f4717920e23ec47c88f7112a241438ac907117226b2389c8f114d625a2388c87f10fa209a372c87f10fa13ba370c017002a00643d14613987a0fa2285c6570551138e4c284db11ed0ff6271800487b323dc26983d885e301cc17843d989b626121ebc6f7109a142a148c7ab104d05be47388f4814723d448288610c2623e447988fb0d1a)) (q (ReplayFast.packedGroup 6 0x1acc4a64231849e08c24bac357092a14624a8c13b03560692296c7c70a5905e601b81af02f122f6468890683d323e4347854d03d11dde144827512a114be21c803c8a4b14944c1852e83eb176c0c541ed83da07d402a869c83df23d40d281ef0d391a6645e869910aa1dda3c2c785120d23ae21d88ea8ea71d4c63d49738216200240ec8ff04ea20721d5c357075513464bb84d1019d25ae2e98857104d135e23f847709ad026e09d809a92d3336c3d7448791fa0d2c01c848685d723d40d782ea92cf23a447e495f846a034a117c22f13c102c611780b092a328ec47e44c1962a2c4c5b28b670d2a1984260445d947a117400746e78dce240a236c4bb08da23c2184c90100e60c22152c8f902820a924a7c08105f5252e59c85df127f2594532492f8d2a24ba37dc6fb11f51ce667286650e7124ee1df83008467235412e823309cd24de34682e4839b16ec0e683669263241c3be89b2925f136c06788f9000625dc130492d8e0a071448043e18a7215ea173c3e111fd02d63c98888816702d405982e6834b23d40d2892d034d24ae47d85c90d1e142a491c8fb13f204a230cc61913a206d204bc097033d243e2e0879110ae20ba351c8f716721a8a485c8f90b3e1a3409186328f0b1e14485444991f20d5c2248366847f0f3c11f490b9126135a03bc34100ed23be02180f091cf0a141954181835604cc0c048d98e520972298c531078a2732465c47f08aa1462462c5d90876263434d48c1861631fa456c21b05c910ce34684328533234414c879680ef23c41d8807704c10e3e241838e9143125424b489991e604cc0d5817a908b241c41189e88eb725943ad480d901a211447948978f8623fa1acc3591626029c2eb8aed15d6252c58a4563815a158a1aac8f100760d52083c10711e11a1e34388f483731a3c0dc43bb829a0eea295c52b11e50a6e0a9829a8b1b227c2c64711916e1c4234dc69b11e9178614285e083b3076447d46358c6a240a3b0c76112050df61be88fa845708ac47d48898e0627b243bc70513e1135e4838519133e135a2e6c8a111f102862e683b280df0284037463391f218cc2dd4575843615d2026c287009921d60cd864c825304a447d45498e0e15223cec79d0551110e0a78155120e22dc2214861803200540da485d91ea0ab415582490d3a068a19bc79112060a7444887450f8a0cda37cc84f0df1212644988f690870efc49a482b860e2872344c68911f520864c5890485770aec01282b28d3f1a7c479435b86b623ea3adc9d50eb5207615f880090270294478480191fe0ae449682ba8327064c48347fd850a1f2a17bc36305ed1fe667e88ff050a1c1448087cb11e107be02f805703dd1fde25c83348fd3224c28c42eb808e0ef2083c901068201c43ef80cd05d60174083467381f219ca3efc901068201c41734687888a0694023868685e70bcc41547d38a52147e4a4819e82db05b428f430986120baa3e5c34112d90aa615484a68f7f01c403647b1833623ea3abc8f90eae1b4a3cbc5c90f2d1ebe63986490c96197c2fb836912c617cc67a8ce5110a237c3d5c30b19051e7e24a82f48f3b0a5427984a68eb72bfc47a88f315d613cc52647538ea61d6c489422d8cbe08b223ec8fd081a005400b847c8f1723c40d5869d076201de03980cc80832404184804105d501be03b806e8eff242c48140f581f203d2007c085001d1dce16c81fb118d1dae49188fe8443081c11047658346052422288f90d1e0d9a3aec8f502d210bc34d402391f2022410984eb0045063e66d8cd119c224ac67b818e8b17125442442f3934a20a202dc58b0de60bca020c05b00820bea029c05d00a60bea154c5fd11ea2c0458482a88ea32d0c2ad8b5f0e41105e056832a868b1dcc1a2404b84ba13f4025859282fb105c41f817c8e8b286c48145e1851209d40fb88fc82ef04d4105803b0bc205da3a0ca0511e51cee052834312e11ce667a83498be60d22396c07500e214f2391ca2b12e50c6647981af006605fa003c76306321dac003444d8b121132092c12506ed1c6e07c8a008b032d442c047178ff233b2041c08314f105ee0bd88f28db708e434e46a794f61f6c30843498bf61fa44b1819b06e906f61a488f083731b6c35388f2836b2c4c58a81bd11e613cc47a81b9036915d6045857501d913ae47c813b09d51c4645c835711f21bd604480ea804f1bdc04c80268d3706bc02384448b8702b42de4353850a0d4a284c5091205162e3ab86f505e50d4e34d890711ee19f42c589050c761c2438585c30afa1a6c48388f70b16241431d870b0e12170c44a867d015a0764286821b009e0d4c38a88f88df7170c0ec447b8df611ea37fc4bb08d911ce1d68472813b02741ce43bb8776248234dc69b11e110f6027843d01e11b7e21b80e7056514a610d85288cf31a3c33c46dd8efa2412366c34301561e62364c41f0c851a6e25d835c8d0f04ec130466d842a0dca1c3c77f070d109e21388fc8b17066c3e188f08a13227c284452b91ee162c29582230741142648188470a11198e0278089042613f407b463b920e22540c9460b8f961ef20dac1b504c117d642a84a88b0f02ac1994191887a03b20c6c8f9039606340c883ae8a671d9447e4529829217d416d450b8cfa1332154c2a90a0b1e0c14a4503809e084c4fd44ab8d0e143223dc6ff1225) (ReplayFast.packedGroup 6 0x21ac23f845d139e0c1222ec90308ba21c447b445d91e6240422e8341130e1b2c35046a982b6240423b83050d511cb648087cb13fe1f7c230877f0f191b0e05682570492056c47886a9920223cc0e2834108c61b2c00789870d430594097817a8d0723f447f877511e113ae47f830101c223c2273c15302aa23fc273895511fa1dd447844e782a60c044688791104e2434416866711e609142ec85b311fa116c1ebc90311a21e4400383d70e1221c447b43d791e222644798791008a02b44808477060a139c354886f068213ac37886cb00ea00cc1eb44e791e2240423b8305113223cc056834109d61bc4365807511ee000c019884d09cd0c1618289008b6723fc4688791008a02b413a825b12021c244e7886a89eb06f419844eb91e623c444c83b106820332274c8990761139e09185b2886304dc1304305860a22021cfc21104322632181c34512ae23c2180c4bb015a239c47f42a58be2180a022c04511fd077e1a08956808b23e40448495015a0e7c2b0855f11e21bfc3ba80e111fa084c027804501ee03e40ef88f90f7e27fc4c384630549077e48081df08c6072439641df809e234447c808909d6098407582490d860c040ef810b06050e7e47c80ad004623c437f80e0860710ec15a4299803e24ea070c79111ea23444c5877511f9001e00388f08047013c5284007800e12ec3e188fe800f22dc45c88f9000e21cc4d38357015a008c2318089023a0cac48e88f501c213d2011c007116e21cc4d388b906ae02b408e802311e904764c5896b11fa0a241a18332800f23fc45b855f0ac222e447c886d06ae02b400389c9060612ec230811d0ba6172447a88f30bb202e435788fc823b22e447c89c910e6269c4e088fd0dae262c22984ef053223d448187d711e60a340ad87291201001e05689c111fa02b445c88f9116e246413489cb08c61ca448088730abe12ec1478129096612dc22a846112fe158443c886d134e22c41ab81df13161f6442788f5128a04d42188289066606f44e684710a7a13a411e84e7073a0e7c08e88f706fa1bec00388f305f6013450b4431815a22e447c891904d2272c23187290abe15842188873134e12ec0ef828f0fb223dc094862d128910c6480891904d2157c2b0887910e621b44d380ad0a7a10c445b897f0abe22e447c887910e6269c4588357010e072c17d88f706061d8c25d86f9051e20ac094443188621e3425d84610666226c14c81bd11ea23cc238804d047a24a205cc04d02aa274405c86a1120604d434149d180021ca44a9890104ae056a341c8390d05273631688f68e532014394878c939722e447c83030e5b072c218430392fe157c2b088b710f221cc43689a711620d5c056881506560c0c480828911fa23fc4738139050e0a0414c83370df223d4479828d0f1a254c04385cb04ae0bec47b872d0f1e1d8c286882b86fa19ec41549c988c607240e5843111fd266e47c8089042613ac02a83b1133609824e3c4bb033618ea0ecc5c911a207624e2cb0106b2002c1708b490c2e25945328b45099610641c1863f07d230f46138825037e284a1e7c89f13c90a6e0aa83cf0535230662b89010be223022bdc5390cae1d342bd46d591f21a3c36a49c3836623d2012c0250052109223ac475183617aa190c46305120d74478431d86420c7448a45cf8b9e276a4e0c799068623c24dfc0ad05c920ce4278837106526ce052871a877f0efc13085ab05fd26ae1448332901331e43b18c7a8a3f306c40442db8a3e0b6a4d1cc1b11fe15c431f89f30d092026412880892770064124893a9013309c40441c7838e205a39cc8850e71266e02180f6808b03ec02280f681cf245c0738436850723fc1278282932f0bf417f808b06ae0d9a141c2830565262647a8aff09e6268a4b3c751083115e62bc857a8ff706f41984591842616423adc75b0bc91d4e4a887528137026c47c4753892a28ba1b9c43906e5015647c808100aa07ca3a4c95111e905e60bc88f28d6722443fd46a38ba6215c4194615920618544c489010d66259a262c4c50d8918e63a98c788ae318e460d8c26886b1f9c1ae419d96721d42006c00d14f60af4253843511e229ec4cb87db033910d60068a7b057a129c4cb8aed11e606cc389843485e302944cc41e183ba0784076400d920a23cc4788965094e265c47d800d14ca23dc59c8b43133623fc3ba80a511fa0bc402689990d4612f425d800113161e5432e42f192ca129c00688f111fe23dc59c8b431336265c53288fb0d26241457f82f1086212f42e9822b0ae21d224d2c55f08811e7e507825c898b0224127879e85e323dc57688f3094e131417884c1086924464b284c4802712cc25b8910801b003400986a293331e341954391809e03ba1c5c38b072205ea3f8c0f900fe03da292c9030d661fc429242f196a22ce45bd82f0832b065450946a393321b1435149a396120a524cfcb7b0831149629289029337072c2c8c5911331265e0df8b7b1425263648080d505d10b7e0cd82de930f1e343e543c5878a23da336c01d003e20722d5c24911fd083e25b866c82730a1413a88fd019723443c8898a80b3083c09c40278196016401345a9920a16a44d285aa930723ec347818880bf2d745b9405580aa017c17d4777850a1dda4bec28f12aa07da30cc61b0c3125ee09b81a6929b240c3bd86d104c6))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc382899d037e0a3c134806f092a09a447f8281050e09244a9406f84fe23fc00d8495000e01bc140828712a623d415582ad0d7a1a74113427f851e23fc144800704fe09a4142806f0f1a20a447a8245023e0cc423187e70f9a086c347869d04c20ebc019814908a106fe47f806f01c21b9447f86af11ea013414781bf048610ec003827f08d209a421a835d0666201410d868f08c6118422c84b7037a0cec47c803b12a616ac4cd431d902623f447886af11fd089e09d819e817323e4347861f0b4602e41dd411f8f1a0a04026849512a61b142e5807905420ab405e80c3044d00ee47f805511f2093c06980b1126a200415d823d0fc20984240813b0266035c24c803b023e1a7a0aac55102a90c0647982e991f6241400388f70cfa279a073c9010d3a08e4073831d064a0bba15bc2c9087623d40cf894911d508a647a821b02921f4a0dfc90311b6162444988390a59062e146878c82e709d412d415b8f2e23f20aac4e30b01020e0278082823b215402d40d985121f2a06bc3f711f9025e06c80d7012e0ec2070c4bb0f8501fe3e387bc80df04e427b835d066612ec1a18045931623f2003c8f102aa315448088ff0602038402787db14d601fc468879119fa011400380ad19161dd408e88fd1806056c0378045060201fc47888ff01c20554480815b1996240c53589650bfa029c00580ad0f22234408e82a91692185c58087751806322c62a804f0fb633f40038269123229ec011871b10822d3c4de8b4509960fcc1bb89a3083e05cc47f826911e21dd447e890111a21e5c1e9887111ed05ce4798aed036605cc0b28243036623fc0118b4f14f60db460d8463096e2dec01883d91426052409b8a1f0bd6147c66d82d918ba0e242f68c730be2192464286030c96237c4598885199e339467086710f6617cc1ef8369144e12c46788ced19de127c3db83ed045207320b9c6c716f60f645098a1f0a3e31741c48c730c92192c0b98219091a14ba0b9c90311e604bc0b2824303662bb40118b4f14f6332c58088d119fa0ba40a2842d11ee2ce426d887706f208b466d406f82e6099c042828f11ee13bc43b8855109e31a40c5846308b201bc07581b519b606fc4b285fd014e002c1548b490c2e2ce43a883f316f610644d1841f168623dc26d8ccb1602306c47f821b0426164428584cd06fa2d3c28f8aed14ca19ec1c48597080a31c450f85eb0c8a320c62e864b11be31b44428c7f19ca22cc3388338837f03bc4bf856f1232122c2d189450c4619420c5c8ff0eea23f4133828f09de10ec01e8c0312ca17f4053800b015a04741548b490c2e2ce43a883f3109e215447b84db010a004466589031602322c02787db183633f44d4834f06621b1c3cb8829068e23cc5768a65107a06cc0df8b7b0a1a0ddc509867b1346147c202841f07121914638864b1906237c442818b042608445a78597085a287c2f5866518ba31b463f88b3199e339c19c418b815a03bc07b856f123202f42d1806d06cd05ce022830111e223fc070815512021e44468877511fa013c003818b0b921e5c0b985a30789059e47f82b3056e093c04a816704b90ce60c7838d0bde17b41bc8c2f18620b1c53d8701150900f610c848d096e00f2174c8f3122a0c4414dc41102f508a610d89e282e705cc48088d1104621c447b418b91fe1e3446888f3009a097412782b308761b9443888f682b723fc3ba88fd11a21e444488a870e160a3c4be818b11ed055647f830101c201fc4688791008a001c05682290f9627fc47e828908c6118422a8797001e261c134891900461c6c0aa897d1092070c543415591e6059448180310292044412288290cd62924147411191e6240c09781650efe1b6c0bd40b98c4616ea03fc8d1008a02b40ad86b312020cfc0aa85c911e613ac03f81b1073d01fe468804502b61acc48081550b9223cc2ec84eb09ce206c3358857087623fc027814f02a61e4400380ad11e20ce4174823d01ca0a6c08885ad10de0714114807f08c6118422c834111fa15bc05c878b088e0d9a19fc4b3067e0cc21cfc0ad09d623fc00381550cd6011402784e710ae172447985d90876111442d814906ce0734468815b0d66240440d856f029e054c114856311fa1594356842b0536153a19cc8d1008a056c3598901015a115440a422984ea096a0adc1550b9223cc2ec84eb09ce215c21d88ff009e0114003890304520f5c209841106720e7c48181550b9223cc1eb841511fa1044209800709d6139c40d866b0f2202b40ad888902210e7e47882e992020ba41cf86b9077911760a480308673053c27584e702aa206c11e829b087623fc02780e51206172447983d7082a23f420884130bb219ac42b8007015a04440ad890100fe15bc47883410d961d9203fc04f00460ce4045807f06ce1a74223c14910b50ce607682110432159c22c838f06720cc2088c43b11fe013c12b87dd056a162c4cb83670222022c2b7874301da08441c743d7888e13ac27381550b9223cc2ec881b0cce0f5a223c5b311f908a6468879108fe247c54387091201089e34e806504c1055647f815302aa0c044688791008a02b43418955088e114c3cb824511e608a411e82270d5621ac23f872d11e108a647f84eb06021e4434188d102a605544aa8797088e091422989030d86053c14d8045000e02b447886a90452) (q (ReplayFast.packedGroup 6 0x12b439140258b2600921c4c59d100e0e22205c40b122515465ac833a8a9f192c46f87388933046424c452f99960a942f888b3190a333c3d6452d89b231a4636452b96f623d447981b305c228d44a5833a8a53001c0c941c791e6102444c41c196262c540e081c7036911262ed882880cb06bc023806486b3017c59d875085cf23fc14282e683d730341ac41e580a21122076c1e503d603b2293c25f051e248228fcc0f09850a9615288c08a330d4c02688f28a1716c42e682290b71141e5bd841889ef249c47e84df11fd0b6616c88fe87d70fac1d7445588aa0d72275c2bd13122bb201ac34300690f3e57f83ce89130e241f5cc1b184507fe06a848903fd0f2606a893483ff07fc1f583c889cf28d43f282c089c716c429485b889a303ec477415b851209d40ad435f91a213fa15ec2bd052a0d7c48d8910897f23ec2e98062894f10ec22242db85b623d2234c27511fd0cee59c88f7127a0cec26d8b511461101e480823b08ee1f7a0e9c52b03a60f4613186d10d6900d601a86e886b70d6c47d85c912c20f44480846911ed0f461ad88fb11fe1e4425d84bf06a623d41e886d911ee101c422435b86b6172447d449991661202246c2950f060ad2240c41d1415006600c82491085100613a825a860f0c1c200851888db28c43c182e886b70d6c2ff883f0f2220a4144846d014a23c2236c901100a23c2234c67d10ea2014478435b8bfe20fc48788f511fe23ec47b867d03b20d6c44a8875000e1c5401188f888a3084c04480a501ed113e21d842f105d0c4e0d781ab145d0c3634e830d06262452224c04f089d0be63a585e705f1074629c81d106060aa2223c419134510d615a87e5052910ae18e855a8817169c3ac875504c50d9e47c868d06cd0fde47d800705c90fa64c0809d0f690f9e5ac80a287af174c17242b5856a0a541af891b0b6d0f3e08a8b0906be262457685b687970b0451a8aed09e6270c57541278a4e049a0b3c301063a185c02f8166878b0c0418e86170ab6059a1dec75311e90eee37388fc86df04541b74389987e0e221dbcc3f076d0ebe61f83e8873f20942b84387904a30a21bbc6850ae10d663428c28869f2dc41bb433b96e2284a19cc359168d0c961ac8b4880170d6400540a7814e2d1a18ec0a716910c06053800a85ff20342ef42e9901a1792160c80d16890af64b285a0856f25942fe42b5857a16820f9c84703e50ace49a899684f324dc47d423384f208ca025c49500950ab642b82b685530f3c480420f8872083a13fc85711d5089e3f4890683fb19cc47841fb892a11220ecc1d911f506062a2857a8227233c34c40b58dae02d204dc703070d01d65bd89650bfa029c53d806f0fb61e7404d8181081610640898075101a214457641f38b1e1b4435b889f0f7906fe2e4883f05e5060604d818080eb2c0447a8a7b0fb62102035cb7b16020d6447c8b4f00d6259420582a900e902e647d81bf01722c041ac81f30552026c5a48b7b0816106459c875083e70af40ec8a7a837f02e408f41b785c22c041ac811312ca2992092cb0106b20b845a4809b169e017c4b281250705047e580835905c2026c5bd840b083224fc08940b991f62dec0db867d12ca17f405381d907961a3405c840b0832047c3ce8a6b00dd06de57685d7014e2dec4b284a701362d24205841916721d42093c617024d0606205811f0831059e20c840a824f259c205407580ea106208fcb490ab5045615e85fc82272d245a284ca80bf23e45a784db00bd043634a88610c36134205cc00b0c2e2ce45a3409b80162d2430b408f882a060203acb4916ba1c82037ca7b0fb60dba035cb4f11f2002c310861709b62cec5a3406192ea1b72025c3570a0d004e009846d11fd004e47f88fb002623f43ba88f0802723fc0378013060221fc43e870b0e120a3c372843b120a0b2427882b711ea012c134806b011e018409b895512fa0bac414824500ea09844d988f080eb23fc124810d0569012e47a80af11fe1e343b5824f009613f40b380f080df21f43858709043623ec14782e5000e2412012c02504c100ee10581288027241447d830110fa1c14384800700de208c2ee88f711fe02e408f846308c2116422a84b70966122c3f384a3056223c4105821b11ea23e400983290076006400f8226807702a438288ff00aa23e447a882304ca0c0443e870b0e121a740df813b12a2026c4bc816302ca07fc0fd80ab049e200417f87d505820e8c4be88fc80271164231870511fe015447c87091046177447884b3096e118413282e9060221e443f887d133a1c2c35788fd12aa25f43728829120610ec122828d0e5200ec47c828d00aa0a043c68953010e0ebc12b82a1055a092417d81f3029204ec2d4869d04c2049c01980650226045400983e7036d00ee19981bd067600ec19d805511f2172c04383af00ea030c05e82fb03e603ac09d869f024e1a741308135008e019416881fd0b6900ee12e824f007602c415d8a58823f1774003811e844f09244b98496837f23d4180869d11fe098402381bf049e089c12e41bf903a0acc0df88fc844f05940a081a6837f10ec372411f84ca128c15882e511e223d447c821b06ba125414085e10d8a240c146878d0f0e254c05583af049204ec08f40b981c223c2037c8f7063a23c4409870b10fa21e447d80070e120a3c05c82e90602) (ReplayFast.packedGroup 6 0x1c12185a70d4a1e8c099889902fa104404a828900a5025647c88d1120a004c48088f30f22262c0b588f111fe20c421d804f014a205401e809508b203a42f842039a4e089c66588850fd6333c45988110b0a261459c8a3080630b941fb858b044e306c66585d10c962ce45368802801f23e44688905002624041858c6918ae2bb42eb8a6b057a0c7402f84db169e23cc0d9879111e223fc243898b1602244451a8b5901460c04310838316f617a41cf841f0c86013c05280d903a620541c3800f02d600c2082c1050346086c0a4857f0c4e16ea0bfc9b902fd035633d84aa816f19cc4f740af8b92234433e864d06ba1abc1ad88fc803f24041a088f30f4e007c105803b0bb602ec0fb813b0356080c1e68858803f24041a087a711e61b840fb801f113213e405784110826083410a80d5100a02dc1f140bb924a082410389010d3610e421180d507c624d405d82a700c908d648088f30f22234411a828912020d0447987a7040600640fb87a30d36081c104843908460aac1e442359206224c03087770626129a101c8f3027606ac44c8667034507de00c826080a7292c4aa832108c20ea422e8586805b23fc01688f311a21e444c5801311f222544ba84ef0876111436f869d00a611420d6c8f9010229143cf81cb03e100b6479804d11a2004c47c8791112a25d42b2898b19fa31a41448c8b02f213bc2f082f308761f144818ccb048a111434d8cdb19de226418989d918aa107c321864b0cbe03bc693834919ea339444288df190631c42ce8c2f054200b2077c1ad0362090c077417985020a24468801311f21e4444a89750bb617744118845066e0a343c6895304ce095c3c740f184ea24041a188f3082a1e9c44c823b04b1023e576891111e606cc4788a31130a2a5c101402791e223cc01c808f0f46009c127893881df083c4508817061902be47986cb0ded025e67e8d270692322c443402791e623c41a18039082a26c40558026804323cc0d7869b02f20084122823d09c900c64688a7711f2004c480830b18d202941a089ab1836315c47f838918e2320c3c8882708760bcc122896b160222e45a787db11e606cc5768a7b19fa247c182848703ee332c1bd8031115a2dec645858b07b2200a018c0a501ea1a7405780ef01e204141d88097136a04cc11a839a805723444788a7711f2004c480830b18d2315c53d811515da0ad418e88f303661c4c51a84cb09b62d3c5ac80a30602185c1c187db14d61e440528341135625ac58084d30aa60e7c20f864319fa05ac1988c8b001e240c664845f0c962dec0e983d90d0a12244088c7111661eac66788df110a19946738cf50be60f7c1b48a27096233c46708cda801f23444788a7711f222e43c888cb00262404052880519160c2c6348c5714f6045457682b5063a23cc0d98713146a132c26d8b4f16b2028c180861707061f6c535896b1602134c2a9839f083e190c07a8cfd060a1a740158c03181a11a46388c8311be090466d827b12021f6c47981b315da31a410d8b7b07b2161440888b30902349c2c5846108c61a9400787a311fe00c43c6427b81e213a4082402b920223cc20a802b047609ec0bd87df14e113a6274843b048a0f52342c8ff0eea1612341c01f003a0b62339c15702b213da0b0c15f02c213da335c015002e0b62333c43b141114fe384870b10460a3c46d433d8a7e241a113c9071172089a0e9c33d181d061e479858f113e061c0e945058a0a0af2261cc030b0a130c1db46418aa215d406f463d8da2163230dc8f918620e9c02d861a833b0c740ce899e8c3f107c23486450c96190230dc8af0a15186651a82c10c222bb44288b008c0702ac46c45ab815601e2243c8fd00720d2c11d848712ba26ba018c1370061138e47c85450cae138a165c8d103ea16aa163ca5308ea0b1c165861907b10b3e2348c711906237c24088851166339463f867118da0d2462e8cf514a60b3c216451d920e22dc28e411d905a04742aa45fd8bb621122bdcc5d0af507360e682628be308442b3433b8f9e0cea159c249056517b623a8c5c8bd71efc4c3455191f2230c37e453f91a21e1227ec16b05c905760ac815d0e310dc65a88550858b0b043c18a34806b23f413a82c500690d3e2ed84cc867b164c4c242f78cae14fc3694255946a0d3a119c28509760bda0f6c2551155069e0548232821f23e412e89b5028207b40d3409d89fa020c12e40379206240423b841504760cf4177837104ea027415f83e9006e0a7a034c10f00d1179652983b68bbf145c4f745cd815627fa0c5c083031516e6056857c804b10ec15686df086e04ec012434f96a22d642c9834e8b6b05041564371847611dc1b845b38ba20e22086c93d021a0cea234cc0d09110ee623483b88aa328d42a845ad82d604a22d5c893109511ce2a484728b53167424485d1181a30640b98c028a9f306c6078a1f07d6308c1db8c710c9224cc2a744ff800e2682009c01309fd105e20b857c8b4f0dac4af435f86be241a009c8d100261afa1e8c89f0ef6163c41d863d0cae0f42244c3870911168e48388230c7516860d5897a8b2f1c2c31d4593967228c2113c9070efa089a177c901047611dc17745918f02236a2c5cd29000e349a2c0c64518ba192c2bdcc730a5d15c6349867515da0af2273caff11ea0f3c30884e68acb1244009888a8ac7))) (q (ReplayFast.packedGroup 6 0x23e447981b3000634a467e8c6911e229ac38987db146a17a42e889050056240c664877b08be0154478877511fd015647e898b16020f64645854f19b500ae4828c1b15da175c53d82b5063a017c5bd841911e606cc3898a350bd2174453588f102ce268c47f804f11f2136c5a780031a5233f401588fd014a03d464580550ba6262c346877b0a1a332c1058cdb00ca261459c8a3080cb300c60683eb18d2287c261854f003e03442e3405591e62bb42eb8a7b056a059c18e805f0832268c60d85d1180630341f587db11f2136c5a781b31a5231a458083d919b6287c2618c710c8e19dc46f8241090222cc08c8b39069900ae478877511fd00a648c898280471fac25e83228043336c6348c5d0cee31b446f888500921cf44598ced19de31fc3ff83f110d1007e6348c710c8e192c62a89951201003e2f3860e800f209c3c9831e8007000c47988d111fe003c33e89050f22056c00389010b922344015400791a21e442e4867d082e13fc43a89e90b2e008c38486fa8007001c47f800f11a223c42818003007624143c8804d003e240c243802d09de10ec02a816504260084014813b0559008647883410066008414082ec80ab121c277843b131600b4281803b0d3600a40d5874902661af40be813700830a241794029868228bc0fb835709221e9a010c8f1068200cc15d824f05d9007e478800711fe000c46885e10f95000e15b830111e2001c0d988ff001e23442ed85c90ba617740b58aed05c22c04488831d146a185c265802111fa300c1f98341120a000c2d1801f0426003a00fc7490032336c01485dd11a2176c2d18c570b92174c0b58c8b0f220b8447f800f0a06001c18581b3183631a4449845f00c2089c51782550cd6011c4d1895b0c26167411a864318e2007c6418cc913be025a014c9030f4e1e8c05d81f6800723c42ed85c90ba617740b58905000e0d0447f800f092a083c1898003104600a4109800e805306941de81490282011c34d88c50fc61e1c11a842304ae12cc17a82b914ba075c01482208007003c47f800711e200b42e9802111fa24143c8890310721494449880f02d6140c0018213001d000e1de8003118a098c29a845a805b01342d3828d0d8a180a010c2b70ba61724170831d03662c045768911146a132c0b588f1000e0c2c60d88ff001e234463484df017218fc0108c57083e190c48280f11206332422f802d044e0954645864b0a5617441c48c711906237c4428665012e336a016c8d102d6172407889031126018413a8137120a1e440b180390696174c474879908aa1184231804104621b340a086eb034a04b410d8a2f057e1a94032817f047a02ca010c03902d617742e985c90bb6001c47f800f11a22254411804b120a1e442d18529062609d4474846108c608c436681410dd60694096821b145e1a94010400791a2241448088ff001e068c44a87910aca22944588013009631540d98c1b19fa31a4478804d056e001c0b585ad0cf619f433f8b7b15da0af418e855b078a10644d1841f005a23fc4788275132500b647e8c03131613bc1d3895b1602213c645859d1222101466d8c7106e2190c6418c0d11be308c1208a5318ba31b463f88b30902349c05284c50e22266a003c8f111a2241448088ff0f2206cc003802d11fe23c413a8992805b23f4601802d02b602ba016c8d1056e0c043c8898b16022c2414a831d0c2e004c2ad83f309de23c460d8aed122209544d1895b059200b2003c2b711fe23c402688d1120a240400781a3112a1e442b288a51162004c5a8804b18aa06cc60d8c690bb617242e985dd15da0b8458085a31046244418e855b000e09545bd8697023e268c1b8841f0ba20e24638864719160154109800e80ab1d2408788fd180605e4606835d18461184259846300aa0b645298c5d0cee31b446f8241039e1d2416c88f116f6083c5808aed122201340d98cfd18d20a3405887a304c21a7410389250006011c34d8b3908460ff45188cdb14be0e2c63f8ced1166197c20e8ce5031e0e342f789ef011e26141668204816309240588952821f013435781ad0152015440e8249049e0984023810e839f240c19b84650e8a1adc36b844d0fda12a427040ef835603ba0d6c6c50392093c0d6881c804f009c124866c8347140c478416386820c4c0d781ab07560c240fb4137815a201204ac0a50665014e05283a48063073c0b1400f91f223fc007890511a2004c48087910b9219f40ad802b882e0d6c43a840111f9003e482800f0f2223e447f88d1002622e44808903044e001c01888390a4a00ac3478a85000623cc47886a5037208ac4788341009a013c05287cb102a07f43bb845908c610ec1df81ab0eca068c04581370b8a1e7a015c8f111a2013c3e5802b0bc100c6478877511f9003e57685d7057a0c7402f88f909b62d3c180862111e606cc46889050f2223c4009890111fe121c4c58b01122228d45ac80a307060c2c62b8cfd18d22dec2f4839f083e190c645800f0d1e00c448288f9191623440098901061631a462b8aed0bae0af418e805f09b62d3c47981b30f2223c447f848713162c044888a3516b2028c180862107062dec2f4839f083e190c67e816b01e2300c2348c0d18e2320c46f8241040623e4468890500262404479879111e223fc243816b0bb622e41a087a7001e1a3c48f83050d96) (q (ReplayFast.packedGroup 6 0x78c0ee864f0f3e0bd405585cb10ba030c199407b91e61d240c18048807f06bc01f4077809a254a038c495049202c41b5895280ab23cc37080ef0ded012649a82f51272079c18681a4807f0c3424b403d800223fc28188f080030004482402b98d2191c3218c7106163154234401d86fe11b2003c77b0ce618f427b4005829a053c2ee82b0800300ac47886d511fe000c48380011206001425e877512b20d7405282df11fa24041448726800b0004481845f199223fc5bd8aed0bae00ac15e831d00be10640b388f10daa23cc0d980031a5233f4645877511fa300c057837718362c044ad8911146a17a460683eb000a0004481802b11f223c447f80030eea23f460d8c0316f623cc0d98aed057a02bc5808911146a17a42eb8167063a017c20c837712b6322c22f8cc909b62d3c6948cfd18d2336c2a78985167228c2002c90118ae0054234800518ba25a2002c51709f5000647f8b7b15da175c01588f9057a0c7402f841902ce23c426d8b4f11e606cc0018d29120e33f46348c8b0eea300c1bb800715da175c5bd802b11f20af40b3831d00be106447888ff0006241c3ba8c0306ee23f464586d509b62d3c47981b31a5231a4002816b000212f44ac8a4b18aa107c59c8b430bd23034234838718e200744c28a31122200fc580401d98d2191c47e8cfd0b0a317433b8c6d11be090402488b318fe1e9428b801c800323cc002816b005623e447888ff0006241c3ba8c0311fa090c0528c8b009e2dec57685d7057a0c7402f84190daa1a3c26d8b4f036633f463485ad037202bc06a867f0abe15842b5856f0ae62c0422086d307f224442778c1b0cb2188c27b843b109e21544ad89c50952149c59c852b007a1d5c202805b0002114c5188c0d04de190c2ab89b5199626143b180850c96130c2c289ef05f6336c638822d0906127c39b40079202315c185895901b2107c32184bd000e2ce45808b43122217a45188c0d08d2261463885851906204446f88b30482120466d400595da175c5bd802b11f20af40b3831d00be106447888ff0006241c3ba8c0306ee23f44798243014a322c36a84db169e06cc6948c69000a086410880e900aa12f44c7832b12b2292c62a841f00e22ce45a185e9181a11a41c38c71007e2c044888a31130a007461782d300ee145a038c907014a1b1c4798243009e0664046405580562bb42eb8b7b11f20af40b3831d00be106447888ff00061dd4601837711fa23cc64584db169e06cc6948cfd18d202bc5808911146a17a4606838707d601543d2864319b6005462a846918e2320c46f8241090222cc63f8c6d18ba16144c28b391461015657685d716f600ac47c82bd02ce0c7402f841911e223fc001877518060ddc47981b311fa02bc5808911146a17a4606838707d6001407480dd19161b5426d8b4f1a52145c0388c69180631542348c710c8e303447981b319fa2ce466d8a31130a161433b8c1b11be015203bc2a100f500fe67e89471996306c032401d98d2191c6018cfd0b0a317433b8c6d11be090402488b3183600fa00ac01d0036005447880a500ed02364cc8735025e1cdc48a829a80e323c405287cb0682033403882dd130e0bf412482a110ba040c218400591e600ac47c88f10006241c12180a511fe013c34787f1012e023c25e83310d8e02ec00288f301b603f405f80c10dee06c418680b2800b03dc045808503f606644cc846708de1cd4097808d122a05ec00281a88177241c04b80a5009e1fc4479824311f202ec02788f301b603f405f80c1114e1bdc241830d05f502ee07b808b010a1b4c0cc865b0e6a229c48a8220811f000c48388ff00561b5447c88f10eea23f4052804f0fe2145c57685d716f60af40b3831d00be1064601837711e6090c64584db169e06cc6948cfd18d2023c62a841f015e2c044888cdb146a17a4606846918e2191c60d8c2314a62ce433b8a3111be261402a4005872a0012059c38f05f501561208054815f262c25f84a31349025e25b8372811f23c4052804f0fe223e434788f312b20d0406c84b7000e023c07b80cd010a0b741718987000a168416d82eb04c20524159408f809e036c07e80ff011e229a003c5d310ae228c003408f8286120c2b3402b8006241c01584bd011e24044ac88f0811f23fc371802b131e000c48384bd119a2bb42eb8a7b056a2dec0b3831d00be106447f804f11f223cc0d98c6911fa300c181837711e229ac389895906ba292c4828a3518aa17a420f8c0d08d20e1c638809712b231544828a4b0fb631a432388fd0606300c6458a7b169e23e447981b315da34a467e8c1b00ca332c395894716020f6450f8c5d0cee31b446f8241009222cc08c808f18fd025e481889f0d6e20e43bb872b0ef61d844a6843b0e8a04740e887c50a15023e4f7866b1455003e2498809001d019666d8c69181a0e246118c710c8e192c0108a530cd619cc2b1402b91fe00ac3ba88f080572414001802b12020c2c6348c5718062bb42eb8a7b056a0c7402f8b7b083223cc0d98713146a17a42348c711906306c4ad88fd02ce268c20f864311f2136c5a78d2919fa322c46f8241167228c44c28a1f100620443bd898b1602240447887db14d60c2c62b8a7b11e606cc5768c691672336c1bc8385090101564f7849880572bb42eb8a7b056a2dec0b3831d00be10644d18c1b169e) (ReplayFast.packedGroup 6 0x7c00088f10006241c47f88f90cfa029435788fd0b9220fc00b89010a1231545bd8b0100162d3c26d862118060f6c64582b716120f0467e81b304860a5418e805f08320ddc20f8031119a12f416f8a4b14d6008401487930d56148c08e85e307410086580800b169e23e426d862118060f6c1bb841f036631a43538a350bd211a40158c710c960082018cb7b11f20adc18e805f08320004284867d014a23fc2e480031a52241c67e8c690252143421e8a7b1366086c53580fb01fa1f6c04b8c1b0b8e186466d85e9181a11a40158c230896192c167803114a5007e575801f119a12f416f8a4b14d6141418e805f08320ddc20f803d0d1e00a44c187930d5604742b786d2807b23fc00080a50006241c35788fd0b9220fc00b89010a1231546018c8b19fa29ec3ed82c10bd230341c38c031a52306c032401f9202142462a8b7b00162d3c47c84db0c420f6c67e812914f629ac3ed82b518360b0418e8cdb0bd2132c6068419070e1224611837707d60b1c00f40219806303469480210b0a164c4c240318ce628aa00bc815100a12f40204001802e240400088f311fe000c48388f10a0600c42e9802d120600f4144827511fa251c482403d868204dc19a84bd097d00c648280311206306c22f8cc915da175c18082e1063a185c58088ff16f6000c00b89010616315c47981b31a5233f46348911146a132c20c83831346107c3218c8b0c96336c32f834919ea339444288df190631c42d98b39067500c6478800111fe000c4838017120200b44794017920a23fc00b88fd0eea23c2011c04d051a015200bc017131e000c48384bd16f623fc645800115da175c18088f3036634a467e8c6911e2024c1ae843f1496240c6648c03128e1dec22f889f10721adc58082e1043e185460d831d19b6008c05684f513fe109c1dd891118aa1f8422b80cf146a0c9c302893480472dec47f8003120e005c25e88f1087e300c57685d70602263c00080931206292c4a382e1063a185c1ed86b71072227c3bd821f007a18541ae87770e8a1f1c3e28cdb0fde27d4580884f08be332446788f30366244451a84cb08320ddc018868f130619ec31184a90ca2109c2a083ba802f000c48388ff0002125447980170102291432788f1009a1b140118141042607e2011c4950102193c36285ab0f3d005e00b89030ef6262c08f8b7b15da175c01182e1085610644d188390a4a2c0422f8cc919b600c657685d70856106460d88f316a2000c4838c8b000212540d98d2919fa31a448883710ba2153c59c89111462261437a892e802f23cc47f88f1009a008c0008003120e01c400b80ad092a13144cd40178006241c47f88f3000223c4026828d00aa300c0118b7b007a2bb42eb84bf023e0b84215841906ee00fc27e821b11e605ac001890711fe0004038869d051a013424a801719961dec41c82f3089e011c130813b0266067c0c689b511aa1e7c0698399072600c4235401791e623fc0018907000200b462a804d051a01546018aed0bae0b84215841903662c04488837108d230341c38b51167228c46458d2919fa005a01fc8f311fe000c48388f1000200b462a803d097e047c5bd8aed0bae008c170842b08320134146805518060ddc20f8b5118d200fc0248c0d005611a46388c1b18462c04001890711fe23cc0008071009a0a3402a8c03167200b462a8c8b092a06cc5768d2919fa2444518807b0436023c35280770f450126011804911e1011e144816b008e0aec114824f0b2228e44da401798aa107c60d8c230166005c4bb85c7130a0232059c2d914a6336c00f407791320e5c1c0846a80e30a340268495049201c41408076811f12540e581db0f3d0236634854f19b501ee634874905b2294c66d8c5d0cee31b446f8241090222cc08c8c7f13de31e463d89d7130a1d9c4974055834e1aba024cccb11e623fc0018907000200b462a8b7b15da175c01e84bf05c210ac20c811f007e0e7c20f8d2919fa306c2e883890426306c0168c8b092a1d2416c810f1806303466d8c2314a6007a01fcb0115da2444295402396f6000c48388ff191600f4000849515da175c18088f3036634a467e84db015e23c458082e112220c7451a8023120633243bd845f03ea227c41c89f50e8a057460d81350fea00fc056855f12321abc4aa8453180613b40b588c519b601244a181e303aa03ac34e874e8093083c24a8c690e920ef416c886904c2315412483270966012201fc02312061dec41c803d113e1d143f786b70c6a02bc47989f511e21a3c00081b913061a5c352862d0632084c001890711fe000424a88f30e920ef413084970492042c18a8801055217d43bb402396f62bb42eb803d015e0b8418e88f303662c044888a350996106447f88f1023e00140018907191600046948cfd18d200b462a808d015a157c220803f02d616b406a84ef0cfe213c42a84050a561abc601802303ea114c48c40239996306c1bb841f0c86192c6068469184631c464188df110a008c66788b318fe31b462e8a530a2e0e9c2a0856b0ab900fe479828d009a125401f894303c60774327879f05ea172c42e85870186031402a403f91e6090c146804d041e12543a4804900f600fc124824f0d0e1b1412e82ab0b9603142c3408d91e6000c483824300020a3447f804d007a1a3c107849503721a9402a807b1286)))) (q (q (ReplayFast.packedGroup 6 0x9d4197400980ca1dec47e88390d6e20a44668062800f018448288f903ea0004003807511fd001e0308a6b11fe013c022890500ca0adc02481b300de0a5418e805f014a1f6c53d800110ee34a426c889f06022d3c47c84db0c42230c3bd8cfd19161dd447e8c0310721adc51d83f3183610ec42b885516021a9c51a80131346001c47e8001013623e40fa88c302d6177414784e3075a14dc2a580df0a16196432984a904a22382003c8290bfe23344ff805518aa0104606841f08d2001c611864514a631746398c8311be0904031850b0aea18cc5bd87c700121ef44f7858f00e101d6144877511fa1b644aa83ad0a6e094c4b6407195da0f62031c8fd0cb2194c254811c80c3240403082890f9501860528c57056e01240d98001120a01842ac8b0116120a5418e805f067a24040388b7b083201ac47c892b15da244451a85e9073e107c47f88c303d21b5427b84db169e1dd42d488fd00c6261459c8a3080e302944ff40658ef620d4427882c80c3240403082890f95018653582b7009206cc0378295063a017c48080a50fb629ec62b88f909b62d3c02289050ef6000419e88ff00c212f403a896b13762dec30c8b0115da10642f483d90d4e074c1cf838707d61224031817311f9018e02289050ef6000419e80491202013c03084bd002a315c47c88c319fa20e414e8829143e10ec0b585dd18ba138c1658c730a2e34a432487ab183612f462b8c8b0eea237c601824113de0a94459848119b5018605289fe80bb107c3224055836628d45bd85e880a72bb415e4049809224143bd88f31076172433e818680930114482877b11fe23cc000833d1202012425e815b0f9501264808341014a0cc2023c9190cf1011600088ff01c20cf2020c74d0a721fec154403f91f2186c2a284f6804f2dec2f4402187d20bba00bc27504b5004e47c8b4f09b60f9a001c281050e0272000c0210082076401088d111fe01240108893007e018400b8901120a1df400988f111e600e4000840d02d2011c0b186810d9e140400140178042234447f801311e2005c05686ae802f004c000827700920084449803f00c2005c479816911e2103401c874100822414070834304fa165c498829708fa0d743fb8709058612d4022802704161b3c3a48236804f23cc0b480990e821c3426a881f129d005e00988f1002e02b435788fe802f008446888ff0042009c48280490efa224c00088f111e6004c0b480e108ca005c09a820b10cd009e01388fe8093240c47f80278026000447888f302d20104482803f004203c411988d1112a165c31d8709051e012c01d80268027010401081d900250066005861716720ce2009c02111a2004c480800111e20d04267401391fe000447880210082004c48288930efa159447e86b70f86271c38480190ac224642c488390c1614fa00cc0210082241400088f10f86271c38480e10b2e23cc0b48045051e1af402780a50fe20b9a009c00111e200fc0208903002623fc4808019008f02b425740458dde018a009c9050042225400088f3120623c40b481c7008200fc47f85190f86038414289c70b2e1c24147804b07fe004c01d89190dc209a424b80b104c2020402e864f0cc5004e000890511e223fc3e183ff007e008444a804b138e1c240708597051e1e4400984b509720a1428c842f11e6240c2048169038e23f402084bf002e011434d820b0d7a255424b8269016209840f7830f062e052448a8530808b00840208697000223c401f8903112a23fc48287c3138e011462a870901c2165c69384b5097210bc60d88f302d2071c665801f19162bb42eb81b3180623f466d8b7b18d2004c25f80170f2226b4147804b08562c0434d820b0cfe229445886bd106610644ec8497074e0c1c4ad8911138a09bc2ce83710c8631c4606864b1906308c46f8a5318ba31b463f88b310c633b42e3842d013e0174472404591e610240b484af06ca1c74055813102f6012c1894043811203ec02180a501ed006648088f302d2071c1a080190f4e07dc3d1875d0d261a92020c8f1007e140c47f403f807e23c400087c311fd00fe4788905033623e40008021014a12bc0098900807b29ac35340318fb629ec353846c8057029438d88f919da33bc2e387b707de0fc4268865700a6086c3924029814a2052010c8ff11e200043e189070976000200fc57105c1005e2be88190bba17f2001c75d0e9228ba000c9050006241c47f8001002e23c42e4867d10ae007c42b890719162dec2e4867d1a5233f426d82b7078217e442880a5060212f4357832b14d620544d488fd18061ddc4808c550842240c6658793012600a45a78b3914f601bc31080a7086a0f6c02f8b43083217a41bb8c0d083e0e1c60d8064803f23e400f80210d2612f42de834f055e02b43c986af008900861ae80930eee240a00bc90511fe005c47880210006241c47f80010a06172433e8129097a024c28481df120100863ba88fc803f182410e40178002172433e88ff0006241c47c83c111e2029435788fd107e005c480801f1996163c3bd889f0d6e1ef43f687ef0fe6008425e82df14961cac1e8853903e50086480857d01aa1434179869112aa0f4c2548636803f00044788003120e23fc47c867d014a1abc47e85c9107e005c4808c5516f62c040058b4f09b6188460183db19160adc58483c11a52) (q (ReplayFast.packedGroup 6 0x8bc34e89170876098401781330055018e580885711460aba002c28f097a1a3c002831f0916110429386230f7101864828007000221dc02280031206024c47f405795da0af2022c0a50002001c013890511fe23e42a6868f0da6154446181170a921abc47e80b508e6255414789190a221f9c54283b513fe1fec35881890c4a189c24d4031919a19fc41e8520804f009c47e877511fd009e013850311fd00ae0df86f702ea1764516402799b62d3c53d8115060223e426d86210062300c02b8aed056a0c7402f83f300c223fc5bd841906ee1f6c02285e9181a0e1c1f58003120608cc67e80070002241443b8d2909b2322c665801d0b0a130c322864b0056000c6658c8b169e29ec08a830111f2136c31080311806015c57682b5063a017c1f9806111fe2dec20c83770fb6009c02285e9181a0e1c1f58001000e2414535801d0986161466d8065096e240c1198cfd048621dc69480a5002a018c3d7806f18bd00ae62a8c5d18e6320c46f888519ca19c41a4802b19e9018e0278ced19de127c2e383ed00c60c42037cb390526143c2a28c1b0bbd01960188c0314f61f6c47c805715da0ad403088ff008a2dec2f48c0d169e045418084db0c420c7402f83f308320ddc0018903046633f40038001120a21dc69480a509b2332c4ff8065003a1612032ccdb19163154015861e803b2dec47c84db169e261459c801c80af01840d980070002241443b8d290062300c0138b4f14f6045418088f909b6188405287db09b2322c0018ccb120619f42e4883f11fe013c02b8353087a064462a8cfd01f203ec080808b0b8e06042878c1b0a2e2c045358b090c22123451a831d0996004c1f9837712b6107c2ce86450c962dec2f48c0d1846294c62e8c731906237c4428665069233d46728cda80c3001c000890510ee34a40188c03004e2d3c53d8115060223e426d8621014a1f6c26c8c8b0006332c4798aeb0cfa172441f82b5063a017c1f988ff00ae0d4c21e8c5519fa03e408081811836145c53587130c7e0b1420f801312b61674322864b16f617a46068c2300c2294c4f7857a80c70b34081404594d60b02018c77511fd0076535801c804f2d3c53d8115060223e426d862100c6300c0188aed056a0c7402f83f30006240c47f88f3046633f40008905008a31544688d290bfe1f6c00384d91916332c5bd841906ee2ce45a18027181a00ac535801d130a161430f8cda8063011462a8b4f14f6045418088f909b618840318c03000e17fc4828a6b00de123418e805f07e6141c1bb88ff06a633f441f8001016a234469480a50fb6136464580031996240c2ea87fb00562dec0328b010c220b142f48c0d167200c44c285850c3e336a035c8f911861902032c67d11f204ac28785a508661a3446b854502e2092c30040638bfe0d0c4ab40458bfe029440a4007800e23f43ba88fe800f000c47f89031202001c022806311e600b400188ff12062404003804500c623cc0268071180624141198cfd15da175c0d98b7b0682315c6458ccb000223e45a785590daa01ac47c868f0a9a1b4c08b80051a52162c3c8806480d7136c0298b0100d6336c18e891100be28d420c85e906ee11a4606841f00d231742c288f30366261459c8a3080e3240c01b840711a901a648087af0f4e1eda032c23f0c4e260a031c67d0b9204a202bc0d90dfe0bca022c8ff000e24040018903014a03643e586ff008a062c47981bf1209011662b88ff0eea300c48080a513fe2dec47c84db14f604541808b4f0c420f6c00380d90dfe24140df8053063a017c20c8377083e23cc0d98aed0002230c0018903008a12dc67e833f0f96013c3ed8477199629ac30c85e908d2336c032816b0bb6174c2ee8b0107b2015c694858b0f22118411f806308760a8c1ea8103048a22640888107130d018e4818045014a039c08280e500c501960018901000e23fc06c8903008a241437f81bf19b61dd460180a513fe2dec53d88f900a623cc0d987db14d618642f48115063a017c20c8c5708d2136c1808b4f0c420f6c1bb841f15da33f423b8ccb05e6091403080571a52162c23088ad02220e44042898680c701a4440406191f2136c5a78b7b130a2ce400e405798ae24046458a1f18ba00ac3d74045814a240407c807311a6015c1f140078bfe240405289fe800700040228905000623fc003806100c61dd447e4063913e1dec41c80b50d6e01d40a885890bb6164403f802e80c3000c14485ff06b901561b78294809304cc15f404190ae174c41740258cfa172409440098cfa1724094400780020cf448088ff000e24140048048800702940228049000e241402088ff00aa000c35788fc80071dec00088391476112441485dd08e6084c02782ad004a0504001404191fe17fc02088fd04ea0d72020c06111fe015400380a5120a011451d88cf119a263c2ff800100ca0124020806300e217fc1dc40718ff61adc41c809b113e1dec39585550da216343de826304a21624379849b123218b431483610d1607b420540638106084c2da82f080c32414000833d009223fc004800680ab012447f890500020cf448080070013084c2f587cb02ca050413f8776800f241400088f903ea018400385490012255447e877511fd002647c80010a9a241434786d3008a044c2a481f5067a026c47f8919051e1f9c05280090686) (ReplayFast.packedGroup 6 0x29ec47a8b7b16720022016c7a918d200b205dc8ff11fa09d44c940b391f6000447a85bf0cfa19d42e187b1065901c602389f31441019647a885704ca01943e8404585ee23e2002cccb073e1b24002402d808a0564016403f96a223e457f88f315d602cc2db810c800b192c002402d98d23154480853b005a01c451540059996240c002803e8047315423480450152008a022cc5508d21ea462a89010a7600b4022845680ff2bfc47a80bb00fd020e53d83cf15fe23d435380830fca284205dc7db0eb502de07a806b019102ce1e78aff11ea23cc57584f30b6e2842019c5130a5a00ca057c2d3118e07fc16c409b92aa021201dc8f518f231ec2498809080a1db43b388530c3900ae057866900560da401380b319e200ec4648cca80170ce40054069864a002a026c8f510ae01a2023c51f0bd900be04d879b005d00fe3d4853b11be00d44c888b5007e31b40128a2106ea19ac00f84ad016100d66658035007e00941ba801f009a336c3d040398616026a011c64b11be264401c80230162011a015ccf70055013667b804c816733dc264402399ea008a058ccf5009902be6688ce0804b33f4012402f875e00ba054c41f005d029e3098642813f0ebc321409d8c26191204dc3af0c89000e00184ca813311d41db408f88ea317a03dc07b052500260478008810b1dec042409781aa23ea047c043079501ee03d837880f3139c308807880c318341ec404380860182046cb7b07b1021e634830b0a75021641c86a280f701ec4f7408380062d62040c90511ea215c10b407f930a130408d4009867613cc2608aed001101ee341860c80f32d640ca40778616144a03ac90308220e741d1810907ca0982039c8f904be167c319407198da19ac510406f83361bb44b7882080db1104278406b84360792034c0e302dd019602883c2801f23d422b800f06a1018e2cc81cc80c30adc2754057864a156a02ac00111f50026004893c809f297c1388404809b33f42f94049814a03ca010c23b0041011e00f8368808b31b43398a2080870ad43c18054807f19a466d4035999e00d201dc66f19e500e64428664806b2214673403398e63212017cc710c8d00b66388c848017002c30b402b9a4e17ea013cd2712c5009669485f6804734a42fd401f9a52258a00ec1bd0bfe0cc200bc4410a4d004e3a382f88023007c47d400980060bfa003c273046100162d988fe80070af416040019916000c66589030002001448388d1000e241443b88b70f22123c221890118ae26b4387828f06820024430866b11fe306c01a801111e62bb40d7803300761bdc0b485ad16f6015c4c5867b0c4e18c44e28013160206dc59c8911180610645a1833b19b63034234801680130004002890711a22414247870f0f22110c14788b7135a001c094862f00120ecc1574009800a241c000890510ee315c468848f0e1e1e44221828f11fe000c48189010012121c0088aed057a0adc18e8b7b116e26b400381291672049c3a884190076004c6018377083e223c089888d0cf60e9c318862719b60d0426b8c8b19962c04488852b181a11a400b8169038e1bc200bc907116e26b444788d1091e1c3c3c88443051e1fe443b8c570226349c2778c1b109e308c1838a5318ba01a42a183dd0af1004e480834104ea00e420a823b018e0a7c024869e802321dc48088d10cfa0d6c2dc81c48013001448388d1000e00944794007800e140c47f4007800a241c468800111f222ec003868f0a9a16c448289ad0f22123c22181170c4e1c3c1478046800f000400288f90ef224041a08c57120e22ec26d8b4f11a2349c645800314f61f6c0528905135a1e442478443111e1c3c3fc828f11fe013c00b892d12da1ff44d5806b11fa300c1ad81390df2209c4798aed1602049417081b7183610ec42a81b30b6e28d45ac801306ee107c53584d30aa611a460688f91996000406a801d0c7200fc26389ef0b0100160018903004e011403084bd11fe00bc0038027008a241403084bd11fe2dec66d800110ee34a42a48003120602d4004800511e62bb402b8b5103660a34011802d009a175c2158c0318aa0f1420c8b3906ee2d0c20f8b590056004401580031206001c0138045120a018425e84bb11fe0024479802d18aa00042a480b5000a015c5bd8aed0bae0f140118c03085610641bb841f051e013460d895b051a06cc67e8cdb10ee34a46458ccb05120a04194878d0d8a01e43db85170b3a112c5298c23181a0dc403189108023010c00880a90396172c2c380bd0cc5010e6018c1b12b62d445bd84bb19fa12dc25984bd000213646458ccb1206235412e80d3049e08bc40080430d2a24f460684690c8a192c0578b01122228c44c2858518ba112c639852f016e10a2021cccb12061edc28b859d0896294c6118c0d127a25dc100887b05a20812017c8fd004623cc2e489228057000401380070a92241403080b5000a2d4425e84bb0012015c43b80450006240c47f88f3009a2ce45a18b59005a31545bd8aed0bae0f140118c03085610641bb841f051e306c14684b70966336c69481131996055c135815f0e9a150c067893d181a11a4611802b0a7209ac24a8cfd19160a24140878d05e61b14043883d106e07c4330857907c215dc3e487170516112c3b98a528057013c109896d0086114406080bf017a01b446a825d049e))) (q (q (ReplayFast.packedGroup 6 0x23fc01487b111e20d741408001007623ec467868d10ae174c3b48003002623f4018800f003a240c04986bb15da175c029819d001a17e401a8c8b16f6300c01b83db0016306c12f801704d2188c2e6801118aa010a002cc691916001466d404398d2336c002403580521ec401d88fb0002040c028801d1996322c5bd8013180600dc1ed8aff09b61a3460d800311e201340b88a7b0d7629ac3ed80a512b204541e788f315da00340f08c55033a1ea41cf8469169e256c01780610c9600cc46f80350b062ce4174807a805323ec00081030ba6004c47e800b005100ee00988fd001623dc00088fb0ba6040c01488f7003a240c47d85d300021a343b481030006004c47e8031001623fc2d2885711e21ec44678a810126292c03181a1048e016c220880b02d900a603681710455007600988fd0016215c3bd801c804b23c41ae87b1131623ea00ec78911f6174c24e401391fe1dd4478400b91fe215c47888fb0ba61dd405288fd00161dec3bb84f10f620caa005c8ff11e2306c02a8c6911f6174c3468775180602943ed8b7b1916000c48180130116151c0dd80c914f609e43f3836119b62334014809318aa2d3c53588f71672033c00580430002136c33d805f07b61cbc3b4803b014624f40024013920623dc47f88f110ae169402a88fb0ba61a343ba88fd03ca02940a98151000600043b48013081e024c3d887e7055e070c024831b00d1004e47d868d0ba600043b481fb000614dc47f88f10b4a1dd447e8031014a0d9c20d88bf00b6048c358805d11f61a342e980010ed2040c47f88f10eea02940a5826700060a243c6801311f6054c0a888f1063e157c01287b1003a260c47980ef00ce25042aa820b012226da009c1210026146c18182d501ae14cc1aa405d865602543e587e7099a0d140e1862708e1015647f885700061c1c02a88fb0eee000c478896d11ee14dc080405580aa240c2a580030e0e230c47f85a510ae23c402e88fd014a23ec2e9868d025607943b485af0ca2088c1da80690f62024a034c8fb0ba6054c0a88279018619740cb81e101da1294071405d91fe1dd44784055800223da009c8f1014a23ec000810300a2215c2e9868d0b4a16bc3b48003004e00c447f87b100de1f9c26682f3012e01b40e18197106e06ec0fd805503c203a402480db08fe14f4009831b081d015601387570da61dbc09186270d621d7c399404581521e6c02e4011802223e2020c37703d61ea404c809f002900e651080c0806f000457f8018804b000447a88fb0d26246435d402196f6000457f807911e9005632581088007005400188f3120223dc00088f50b82009c41f88f1120a0364179401591e224043d880a513fd0046346807280072414001802711f61dec41c88f1002223d42e98041128e1ec45254011800223da001c10516f6240447d88f10682009c62b89031996041c3d888f7000223d457f8c8b0ba601bc00188f9169e136c11580550d1a014c08580a515da29ac19283590416175c20c81670fb6036400a80d10b8e241466d898b10ae1e4c3ca82f30b4a0abc12288ed14f6020c0108045127a300c250839f03d611a40468c571202011c28f80770072237c0124003820a24044818027020e23ec47b800111ea01bc47f80371806174c6458aff096e1ec423b80bf19962dec478834118ae1f6c06c80a50f7e261c13481c9025e036c242890519b6262c42b87930e620a441578aed002208e453d80490bae0c740348a6b002a02f41ed800300e90086480890308ee008203ac0750b8e06d459c8419073e11a43dd8155019a011c16b8c790181042e00088a911e90426484801e820f24044788341014a0cc2082c8f7000223d401388fb01962412012c37b0049040e47a85d3044901fe000807f11e1016609f813d00b100c63b88030809b053c0a5804c8203009c12988f0802300040084009801223da059c0b311e1030e1b180c281ff1c7c45e403f800200fa07ec0ad09e9016e02d802681f70df4483407180e223fa043c08711fd015602a88f0817f090c47840b991e202e448340b18ea2049c22340259322007e32f80250162007c05f400b967223dc0008aff0015033e59c88f700022bfc19c4027817623c200fc027019e007a069c0d3120d030606780c0818b03144834005819e0012011c0cf004500960678024806b033c01a40cb8196241a07bc35b120d03d62e7890681e31c4448340a18142241a049c0cf012503be067846681d7276c48340e9819e0fd2073c823120d03962ca890680cf033c03340e3819e11aa070c8a5120d037e458890681bb1c2448340db819e0f1a06ac9070e16064a069c8f101a602ec1ad889681a7034c0ec88f681a71724468879111e2034c27780ba81a7033c1af88f911e2215c47f850311e9033e06788f680f7261403d40cf800223d406780d311fa23ec065890481a723c41a180d311fe09d419940d3814a23c2067c8f109761f0c47f40c981f6219202cc147028a0162063ca7b0fb6010a000c00111e1031647d88d107ad015602a885111e9000600088fa80f727bc0b0807a81871bb44104011879e004453d4087944a17944f98098805b021c016403b91ea00ec515885f030901865a788f9144217b4341816100c1030602e85130c96237c32f8991004a02c400f80bf86ea1ec41b440bd91f6000457f86a70fb6) (ReplayFast.packedGroup 5 0x15e25785d3137d015648288fb007623e2015ca730bde0e34015400580160012029c00b01a9013600580d28087002c05c4041801622f201fc00b113900f600580c48057002c015403b80160d7a01cc00b0a3900de00580f6806b002c07a4033801603c2017c00b014100a6005863a804b002c07d402380162a2a010c00b01d5007e00589ac803b002c073401b8016038200cc00b1505005e00580de802b002c46e401380160372008c03d11e1002e008800b1209004625d88f10f8623fa007c00b1209003600188f5000223da005c00311ea000447b400591c60352001c8f111fe000c3ba88fc8007000c3bd88fb0ba6251c1448024800723fc002800b11f223c448180030f62024a001c8fb0ba623fc47887db001a00145a88b7b0eea23f44c587950f2623dc1578a7b079e000c01f8a6b0041000e47d88ff11e21dd447e898b10ae001447c85d3120602943ca8793055e003c0018cda801f03cc67785c70f8203e403e806b0849000e60d88ff001623c43ba8c030f522dec0068aff000a23ec2e988fd13161e543c988f7055e29ec1e780570832256c59c80cf0162029447c80f300320f6c48180c31916332c3ed8b5110ae000c0088c69092a022426c8013001623c400288f912062d4400688ff183623ec2e98b7b0eea23f457f8c0313161e543c98b39055e033c53d83cf0162015c20c800f096612dc044805912b6322c3ed801b12ee00544c28a6b0eb500563d48ccb1206000c043802f0c96007c4c888df006601c40478c55015e27ba009c0130d2a02dc2cd86c10bca0274535864b0eb6007c4c2899113de237c04780328027098416c82990bca315401c401191e21dd460187a912b602940798c8b1996240c3ed801114f61e9434a80410caa2612008c01104da008c2f581c901d1004613082d913ae029c2f28014801f024c47f400d800223da005c8fb0196009a002c003000a0d7c47d400591ee00ec47d868d0ba62dec0098c0311fa002c60d8857000623c40008037003a00c43b483db00521ec446780350882004405689ff18aa003c525842115da003402985d7033a005c05a8004802f002c01a844110ae004c47e88f111fe00a43d88a4b08422bb42eb803b00a60674006801101fa000447d88cf0d1a174c3b480030062003c00e8903012602b44ff8c5519162dec601803707b6306c2d2825f002e010c287863312161cfc314862b049900460098c03183600ec47d868d0d762bb42eb8053033a2dec01b83db10ae00042e9800d001600d42208029119e1ec400e89030ed2000c47e803111fe23c41ae8093001e0a0400880b5000a315423b85cd06da02041ab80fe8023)) (q (ReplayFast.packedGroup 4 0x240c00088f5010a1b5c32e4005804e002c48188fb0082001400088f5013611e447b400b920a23ec47b88f1000223d4001800b1202002434984af015a00f2005c03f00220034479800f0015004600085d311e9003e478800f00720064004800111ea1a4c00182850082008442b8023009604a44df84a300a6004c1ae801d0786100c1fd8269005e01442b6856900ca188c14184dd0c0e0972005c8f10012000447a8693004a0064001800d11e6102405d82850082007c42b8023025226fc34484a300a6005c00d801306ba00741e186af12e2004400580e48023100c1fd802f00a214541a28177086e098c23d86b101ad0036006804d1201003647b88f10682002400088f50d26000c14280b28003000447b4009920a336c02088f1001a002405284ae801323c447b800111ea009c0068285014a174c344832b001200dc479400991e2003c645890111ee00a400a808900b229ac0638a7b022a0c7459c875116f61064021800d0e76300c1bb80a5050a0cac25c8971068e31a400c8c5500022bfc00888f5004e1f6c024800908d2011401688df048200dc01d8031003e012c5768b51002e00cc441807f009e08040e0804706f2160c015402d983600b2006c00d1209003e47b800f11e223ec47c80551202000447a868d00ae23c447f87b10f85) (ReplayFast.packedGroup 1 0x23fc48288f111f6002400088f500060014480800d095e1f0c05680ab07fe00d4003800b11f900361348027001723ec02080090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004004000000400001000000000000040488400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004004000000400001000000000000040488400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004004000000400001000000000000040488400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 91, 94, 102, 156, 178, 206, 218, 235] 0x80004004000000400001000000000000040488400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

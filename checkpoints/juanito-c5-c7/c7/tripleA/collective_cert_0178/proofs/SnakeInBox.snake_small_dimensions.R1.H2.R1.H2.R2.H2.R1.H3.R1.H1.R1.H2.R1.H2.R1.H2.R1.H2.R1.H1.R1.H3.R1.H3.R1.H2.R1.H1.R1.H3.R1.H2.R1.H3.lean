import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xd2d9e244)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x145e84286)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x106e06262)) (leaf 0x19231442845)) (.fork (leaf 0x106a0b) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xea5cd252)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1538f6)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x125643274)) (leaf 0x1f23846c899)) (.fork (leaf 0x15a2744680d) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xdd5b324a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x15eeb6294)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x114e2226a)) (leaf 0x1c234464851)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x1822e450899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe21bc3582f) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13e84c)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x16e2644b887) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 9 7 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 49 7 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xd85a9350)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x150e9a28c)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x10d613266)) (leaf 0x1b63346584b)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xe21b42884d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xf1ddc3b6)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x2b5)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c651278)) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe35bf24e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x16ced229c)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x138840)) (leaf 0x1ae34c63897)) (.fork (leaf 0x13222443885) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xfedf625e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0x1408d0)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 11 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 18 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(start h 2 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 53 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xd55a3344)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1458da)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x10a60d264)) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xee5d5254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1857032aa)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12964b276)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a62cc4d893) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xe05b924c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x165ec4298)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x118e2a26c)) (leaf 0x1ba35469895)) (.fork (leaf 0x14624c42883) (leaf 0x1c2374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xfbdf025c)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x134e624c2)) (leaf 0x20238468861)) (.fork (leaf 0x1b22644b895) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 60 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 51 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 37 7 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12589a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x156ea6290)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x110e1a268)) (leaf 0x19e32c6388f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf55e3258)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21b43284d) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13d8ca)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1aa2d44a885) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xe75c7250)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda19431845) (leaf 0x151872)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11fe3846e)) (leaf 0x1f23646b899)) (.fork (leaf 0x15a23445885) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x102dfe260)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfa1d432835) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x142854)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 31 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 23 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd45a1246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x148e8a288)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x108e0a264)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21d434859) (leaf 0xe21a418829)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12a8a4)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x181efc2a8)) (leaf 0x1fe3ec7b87f))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x126e46274)) (leaf 0x1f23644c859)) (.fork (leaf 0x1a626c4b893) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xdf5b724c)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1626bd296)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x116e2626c)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1822fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12e82c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x133e604be)) (leaf 0x1c237c68861)) (.fork (leaf 0x16e2644b817) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 10 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 59 7 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 50 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 37 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0xd95ab354)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x153ea028e)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10e615428)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf3de0258)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x2bd)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x12d6534a4)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2644a885) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1288a0)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1706d929e)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11ee3646a)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x13222442809) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x130830)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfa1e43a835) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13be704de)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1762744d893) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(prev h 11 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(start h 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 35 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 54 7 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 31 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd65a5348)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14685c)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1338b6)) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xf05d9256)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x18c7112ae)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12a64d276)) (leaf 0x1b634c6589b)) (.fork (leaf 0x16a2644a893) (leaf 0xbbd70238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x12781e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1696cb29a)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11ae2e26e)) (leaf 0x1be35c698c7)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x2023f47c8f5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21bc34851) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x13766727e)) (leaf 0x1d639c71863)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 62 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 52 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xdc5b124a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x15b6af55c)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x11361f26a)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3785f) (leaf 0x1b23244c889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf75e725a)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x130e5a27a)) (leaf 0x1fa3746689d)) (.fork (leaf 0x13225c49817) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x129822)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1528f4)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x122e3e272)) (leaf 0x1b235464899)) (.fork (leaf 0x15a27446885) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1318b2)) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21dc33837) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x142e7e284)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1422744d88d) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 48 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x123816)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x144858)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x10760740c)) (leaf 0x1ca33462885)) (.fork (leaf 0x1f21e43b875) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xeb5cf252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x17e6f52a6)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x125e44486)) (leaf 0x1f236464859)) (.fork (leaf 0x1a626c4a893) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x12681c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x14b8e6)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x115623444)) (leaf 0x1aa34c49853)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1f23645c899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1c437867) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x13365f27c)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x13225c43817) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 58 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 33 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xd8daa352)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1478de)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10de14266)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x12c828)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x2b9)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12ce524a2)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a2644a815) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xe45c124e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x14f8ee)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11e635468)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444885) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xffdf825e)) (leaf 0x2023045f841)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x13ae6e280)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 11 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(start h 4 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 35 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 31 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 22 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xd5da4346)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x14ce9228a)) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x10ae0e264)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1f43d83b) (leaf 0xfe1ec1f83b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12b826)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x188f0a2ac)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x129e4c276)) (leaf 0x1be36c6989b)) (.fork (leaf 0x13a2644a893) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe0dba24c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x14d8ea)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1378be)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3105209411821441004) (leaf 0x2023e4708d9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xfc5f125c)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21bc36851) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x13f8ce)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1722644a819) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 44 6 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 25 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 61 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xdbdb024a)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x157ea8290)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x111e1c268)) (leaf 0x1c2344678cd)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x15a29446885)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12d82a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1da1f43886d) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13065927a)) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c49887) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe7dc8250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1776e72a2)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x121e3c272)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x103e00260)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1ea1f43a835) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x141e7c284)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62744d81b) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 56 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 23 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xd4da2342)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x149e8c288)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x10960b414)) (leaf 0x1ae32463887)) (.fork (leaf 0x1f21e43a859) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xed5d3254)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x15587a)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x13b8c6)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xdfdb824c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc216428821) (leaf 0x14c8e8)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x117e2826c)) (leaf 0x1ba354698c5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xfb5ef25c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe1c43784f) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1346614c0)) (leaf 0x1c237450861)) (.fork (leaf 0x1422644b895) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 10 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd9dac356)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1546a1540)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10fe18268)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d43685d) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xf45e13c0)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x63e)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x12de544a6)) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a885) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xe65c5250)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1736df2a0)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11f63746c)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x101dfc260)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21d42a835) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13ee764ea)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1762744d88b) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 11 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 46 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(finish h)⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 35 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 55 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 31 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 23 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 40 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xd7da8248)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14fe9828c)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x10ce12266)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf15db256)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x18ff182b0)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13c848)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a25449885) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xe25bd24e)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14e8ec)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11be3026e)) (leaf 0x1be35c69897)) (.fork (leaf 0x12e23c44887) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x12f8ae)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13866927e)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 63 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xdcdb224a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x14a8e4)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11462126a)) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc3785f) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xf7de83ce)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe1c43786b) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x13165b27a)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xe95cb252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x17aeee2a4)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a844)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19a2b446885) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x105e04262)) (leaf 0x19a32462845)) (.fork (leaf 0xfe1dc33837) (leaf 0xc216410819))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x1438d6)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 20 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 57 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd2d9e33a)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x146685286)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x107607262)) (leaf 0x1aa33462885)) (.fork (leaf 0xf21dc3a859) (leaf 0xc21741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xeadce252)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x17def42a6)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x125e44274)) (leaf 0x1f236464899)) (.fork (leaf 0x1a625c4a893) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xdd5b3364)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x14b866)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11562326a)) (leaf 0x1ae35469853)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xf8dea3d2)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1de1c43786b) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x13e8cc)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ae2644b887) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 58 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xd8daa248)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14785e)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x10d613424)) (leaf 0x1d63346588b)) (.fork (leaf 0x10a17b) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xf25dd3b8)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x2b7)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12ce52278)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xe3dc024e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14f86e)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11e635270)) (leaf 0x1ee35c69897)) (.fork (leaf 0x19226444887) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xff5f725e)) (leaf 0x1822fc58841)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0x13a66d280)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 18 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(start h 3 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 14 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xd5da4246)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x14c69128a)) (leaf 0x1e23bc68871))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10a60d418)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1f43d85b) (leaf 0xfa1ec1e83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x15687c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12964b494)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xe05b9370)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x14d86a)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13783e)) (leaf 0x1ea35469895)) (.fork (leaf 0x3105209411822042804) (leaf 0x1fa3b46e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xfbdf03de)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21bc36869) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13f84e)) (leaf 0x1c234450861)) (.fork (leaf 0x13225c4a819) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 25 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 34 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xdb5af24a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1576a7290)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x11161b268)) (leaf 0x1a233c668c9)) (.fork (leaf 0x1fa1f43683d) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf5de4258)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1c43684d) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12fe5827a)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe75c738c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x176ee62a2)) (leaf 0x1fa3d47687d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x139842)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1035ff260)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1d42a835) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1428d4)) (leaf 0x1f23a464869)) (.fork (leaf 0x1762744d81b) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 56 6 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 23 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd4da2246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x14968b288)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x10960b264)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1f21e43a869) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xecdd2254)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x181efc5f6)) (leaf 0x1fe3ec5f87f))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13b846)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a625c49883) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xdf5b736c)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x14c868)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11762726c)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1f23dc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xfadee25c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1de1c437867) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13466127c)) (leaf 0x1c237468861)) (.fork (leaf 0x1ae2644b817) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 59 7 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 37 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xd9dac248)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1546a128e)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x134838)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf45e1258)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x2bf)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x12de54278)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe5dc4250)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1508f0)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11f637270)) (leaf 0x1c23646b899)) (.fork (leaf 0x19222442809) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1308b0)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xf21d432835) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x13e6754e8)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13a26c4981b) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(start h 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 40 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x124818)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1468dc)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10c611266)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe21a428849)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xf0dda256)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x158880)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12a64d498)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a25449885) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12789e)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x14e86c)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x11b62f26e)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x12f82e)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc28831) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0x137e6827e)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 26 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 34 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xdc5b1360)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x14a864)) (leaf 0x1f23dc5c879))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x113e2026a)) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xf7de825a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10616d) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x130e5a4b2)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1298a2)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x17a6ed2a4)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12363f272)) (leaf 0x1f23646a899)) (.fork (leaf 0x19a27446885) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x105603262)) (leaf 0x19a32462885)) (.fork (leaf 0xf21dc2b837) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x143856)) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422744d81d) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 36 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 57 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x123896)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc216424819) (leaf 0x1448d8)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1328b4)) (leaf 0x19a31442845)) (.fork (leaf 0x1f21e43b859) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x12a824)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x154878)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x126645274)) (leaf 0x1b23244c859)) (.fork (leaf 0x1a625449883) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xdedb624c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x161ebc296)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1368bc)) (leaf 0x1b635c69853)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xf95eb3d4)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21bc3384f) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x133e6027c)) (leaf 0x1c237c6e861)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 50 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xd95ab248)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x15369f28e)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12c8a8)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x2bb)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0x12d653278)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2644a885) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x128820)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x16fed829e)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x11ee36270)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19226444885) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1005f925e)) (leaf 0x1822e458841)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13b66f280)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(start h 5 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 54 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 22 7 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xd65a5246)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x14d69328a)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x10ae0e41a)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12b8a6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1578fe)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x129e4c496)) (leaf 0x1f636c698cb)) (.fork (leaf 0x13225449885) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe0dba372)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x168eca29a)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11a62d26e)) (leaf 0x1b235c69897)) (.fork (leaf 0x3105208c11021441004) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xfc5f13e0)) (leaf 0x1fe3045f83f)) (.fork (leaf 0xe21bc36831) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x136e6627e)) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 10 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 34 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 52 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xdbdb035e)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x15aeae55a)) (leaf 0x1f23dc7a8b9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13583a)) (leaf 0x1e2384688cf)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x12d8aa)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1da1c43684d) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1306594b0)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe7dc838e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x152874)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12263d272)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x131832)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1e43b837) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x14267d284)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1422744d895) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 48 6 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 36 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x14585a)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x109e0c264)) (leaf 0x1ae32463847)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xfa1d41e835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xeddd4254)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x1558fa)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x128e4a276)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a626c49883) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xdfdb836e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x1656c3298)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11862926c)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1c43782f) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x134e6227c)) (leaf 0x1c236468861)) (.fork (leaf 0x13225c4a889) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 51 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 37 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12581a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1488e0)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x110619268)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x13225444885)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf4de2258)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1c436865) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x13d84a)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1aa2744a885) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xe6dc6250)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x173ee02a0)) (leaf 0x2023f4768dd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11fe38270)) (leaf 0x1b235c64899)) (.fork (leaf 0x19623c45883) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1025fd260)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1ea1e43a835) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13f6774ec)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 55 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xd85a9248)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x15069928c)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x10ce12422)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xc21742884d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xf15db3b4)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x2b3)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13c8c8)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x13a2644a885) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xe2dbe24e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x16c6d129c)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11c63126e)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18e23c43883) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xfe5f525e)) (leaf 0x1822fc5c841)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0x140850)) (leaf 0x1ea394718a5)) (.fork (leaf 0x3605009912c25044018) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 18 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(start h 1 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xdcdb2362)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x15e6b5294)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x114621440)) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1722dc4c897)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe21bc3584f) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x13165b4b4)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13e2644b817) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xe9dcc252)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x153876)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13a8c4)) (leaf 0x1c236464899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x106605262)) (leaf 0x1ca32462885)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x145683286)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ba2744d895) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 49 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 36 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x127c5ffc6290c8d2ff612a8ae504b12fee36281b703ae071a5fcc5b10cf12fde30e861f02a52fd632b867c97e30b0c1658ba4956301340a94bb393a62ecc4ea4bb191b62ec446e4be197ba20fc5f08ab097bb2f645ee8bf097c32f745f0881497b32fcc5ec87f697bb2f645ee87fa97e71fc41d287f297e320444118825165a202a5eccbd917a61fa25eccbd915661f6a5eccbd517b21f325eacbef17aa1ef25f7c7b70f722fa61c086ba97c72f9c5f1888497cf21e45db887a97c72f8c5f08bdd10ea21a45f68be7104e204c40a88070ff20f343f94be797be2f8c5ea8bd915662f745e9887517da21dc4318beb10a220f45f387bd0f9a2fa43ed87e90ff52fb643488670dfe206a5f5c86910ce1c144224be997aa2f645598bd310d220f441f8831104620445f387bd0f9a1f6c3f487f707ee1fca5f3c83110d20fe43dc4be397be2f8c4324bdf90b22ebc42d4be397c62f745f0885510ae21145ef87f9102a2ac441e8be5905e1c044184ab19562209a5efc8450fe21be43f94be197ba2f843ff4bdd97ba2f4c3f54bdd97ba2acc3ee4bdd97b22f743e74be397aa2f8a5eccbd517b21efa5eacbd517ae1eb25eacbd517522f443cc879b0f261e543c287730ede1b7c3b84be397c62f645ee8be117a62acc4218ab1104e210441887bf0f9e1f743f587ff102a1fe43fd87f30fd21f6c3e687bd07fa1ee2558cbe117aa2f5c5ec8bdd15662f4c5968ab117b61ff43cc88130f5a20a43df880f0f9e1fe43ee87ea97c32f845e987ec97c32f8455987de97c32f745f087d097bb2f645ee87c297b32f645eb87ae97b32f545ec879e97ab2ea45ea878697531e045d4878297b72f6c40d4be397c62f4c5598be117ba2f5c5ec882b105a206c596881315621ff43f687df0fa21f0c3d7879d17b71e4c37287949563206c3f886f50fe52cb640d88050df6201a5f1cbe317ba2f845e98ab317ae2f5440b8819100a201c59687af0f861f443ef87ed0ffa1ffc3f987eb0fba1f3c3df87ad15621e1c3cc83cf0f292ac63c08ab10f052cb65ec8bd50f3a1e7c3ca8787165a1e0a5f1cbe317a62acc5f08bdd17ae2f645ea8bd11002200c3f887ed0fbe1f443e087c30f6e1ebc3ce879f0f261e24006876f0ee52f765eb8bdd0f612f5e3d38bab0f512f8e5e98be30fdd2f4e3f18bb50fc92f8e5598be30fc12ace3ea8bad0fad2f8e5f08be30fa52f865f08bdd0f8a1f1c3db87b10f4e2acc3d44be397c62f843e44be397c62f4c3da4be397c62f5c3d24be397c62f6c3c84be397c62f7c3bf4be395562aa43b64be197a62f743d94bd397ae2f4c3d14bd797b62f5c3c74bdb97be2f6c3be4bdf95522a9c3b54bdd97a62f643d04bd397ae2f4c3c64bd797b62f5c3bd4bdb954e2a943b44bd997a62f543c54bd397ae2f4c3bc4bd7954a2a8c3b34bd597a62f443bb4bd395462a843b24bd195422a7c3b14bcd979a29d25e7ca73179b1b245384bc5978a25ea5e5cbc512f12f265e28976978f25d45e2c6c112e52f0e004872d00152f06004872b00152efe004872900152ef60028727000d2eee0028725000d2ee60028723000d2ede004870700152ed600286f3000d2ece00086f100052ec600086ef00052ebe00086ed00052eb600086eb00052eae00086e900052ea600086e300052e9e36586c30db12e9636486c10dad2e8e36186cb0da92e8636086c90da52e7e2fd800a973b17e40054b9b8bee002a5ccc5f500152e5e2f3800a972b17940054b938bc6002a5c8c5df00152e3e2ee800a971b176c0054b8b801617640044b898016175c0044b878b36001a5c2c599000d2e0e2cb8006970316540034b7f8b26001a5bec591000d2dee2c7800696f316340034b778b16001a5bac563000d2dce2b0800696e3157c0034b6f8aba001a5b6c55b000d2dae2ac800696d3155c0034b678aa6001a5b2c551000d2d8e2a7800696c315340034b5f8a96001a5aec0070a9200125adc0070a8e00125acc0070a8a00125abc0070a8600125aac53100052d4e218800a96a310bc0054b4f885a002a5a6c42b00152d2e214800a9693109c0054b47884a002a5a2c41500052d0e1c9800696830e440034b3f871e001a59ec38d000d2cee1c5800696730e240034b37870e001a59ac385000d2cce1c1800696630dbc0014b2f86be000a596c35d00052cae153800896530a940044b2785460022592c2a100112c8e14f800896430a740044b1f8536002258ec29900112c6e14b800896330a040044b1784fe002258ac27d00112c4e13d8008962309e40044b0f84ea0022586c27300112c2e1388008961309bc0044b0784da0022582c26b00112c0e004826900152c06004826700152bfe004826500152bf6004826300152bee004826100152be610d800495ef08640024af5842e0012579c21500092bc6109800495df08440024aed841e0012575c1f500092ba60f9800495cf07c40024ae583de0012571c1eb00092b8600281e9000d2b7e00281e7000d2b7600281e5000d2b6e0e9800095b3046c0004ad78232000256ac0cd00112b4e065800895a303240044acf818e0022566c0c500112b2e0618008959303040044ac7817e0022562c0a300012b0e05080009583027c0004abf808a001255ec04300092aee0208004957300fc0024ab78076000255ac03300012ace0188000956300640004aaf802e) (ReplayFast.packedGroup 6 0x379e4aa8d5512a537964f88bb913e5378e50d85bb1431378651d8bbf1479377e5268d99149537765298bc314a937665468a8f1bb2376e32f86be9bb32a3c69d8a8c9baf29dc30f8a789bab29fc6308a809ba704940a94dd1845608b433e4dcf974a333414282de9b9b0e5c5d14dcb999a31326e4caf51741371e6308629188d371607880e90d9d370e4be84fd12fd370630e864a9b7f0a2c6ae4dbd804204026ddc05d00be1b3a6dcc6310c952dc63628ba31906191c5b885149b6f35746804db589261af26d9c6c709f60df42964db186ce0f6a6d7cbbd174536b654b8a989b5714342848d089b5316e433e4da783021afa6d2cd790d7935de35b835b07b62cec6bb4da381c6037c3674da19aba04226cfc0e501e62e9269ac1dd1a6936760a7815705e6366e0948ba096230b8458882dc9b330a4c2f986c49b2f1b1c295874d0a51365610f82231741364e1a986b69b230e9402680550d6e0f041b083da9b1f31846c54d8d97ae2fba6c5c6950d9936261028254993b140c64e4d878d9e007c0834d8592fa141c4bf4d8389f61ada6c0c12502ad35fe0fb82569afb096412a81fd1acd35ce6b98d709af7012402b8d669af30edc6bbc3c7174535d634b86cc9ae71b1c39b852e9ae314ac3634d518d221b326aacd551aa135be17082dd16422c445d24d6d85de0ba433f4d6b8d8e073c37081d09ad3132c26986bf024a1af26b3c233046e2e826b2c6bd092a1cfc2474d6385ea0c2c6494d61811202345d04d5f8b0231843254d5d81da356e0708ba49ab3108c25084ee9aaf04940aa4d558346133435f4c4987ae31241b686c49aa706946a8c4d50d79353e36684b5089e129c34a8625174d3536284850d1a29352e2b785791745352635686010cf132f60488cbd1741351e26b84d30d7a038409a8cc69a8b039c07586ce9a87132c2774d418d6e0d6c39883549a7f1af409b816e9a7b07343634d3b8cb20c7c3664d3998c20bdc3264d378b0a348a69ac53d0d8d34ce0b686bc9a6311cc23b8d2f82fe1afa696c46f09e934ae36686a10c52134c34a4d298d8e075c0db81cc9a4f15cc2b38ba29a4b103c399840c9a4717c43224d21886a11e42424d1f8d9a195c265869d0d2934760e386c49a37103c39d84109a3305ac35e4d178c1618345d34d1587ca0fb43684d138c0a1182688c53f0a820b72687c6b51a1b11bc2744d0b8d720a3c0814d0988d611b43684d078d6e0dec682c4fb06a5340e0ec82dc9a03040c35c4cff999a0b8a67ec6b902062c1c67dc285174933e630e86a70c8933de2c2820d0d8933d60b486bc97ff1a7c5ff4cf38d6e1b8400986b699e31874677c5b91945339667289fe99c7338c5234ced99ca2802675cce5140533a66718a4899cf16841f8840c99cb27ec5dd89fc99c7290c5e08a4499bf337c35c4ce18d760abc15a8ba508c62f0464bc44f192d337e6038709020932ae6558a1299bb32ac50a4cdb9956285a66cca23047e289266bca6305a2299266ac6a919a61912582c2dd05c22c146664cd38c3a187c0a74b67881210345b38b351745334660086cc999f2efc13b4ccd858a0af45d24ccb899613c2664c4bf0d7d331e0b886bc97331aec23084691732325a662c2e9029d330e3668345194e0b145d24cc18be632fe08286b8997b0fcc04a86be9977105c2744cb988e2301a65bc2e50e120b8265ac1db04b132ce10386c4988331043228b930bda2e9a658c20103f62e82601c6a9180532be20b84e8995b167c2d58ba29957283c5de8a109953066c0d94ca7868a2c841a44ca58b5e328e3028678994316942da8ba2993f1ae406880e1180d327630d85b30aa9326e5ba83c716de1af40cd8c998d261b3264bc447174d32562c08c90992719243ad86449923160c2c486c5191f078412a4c8d8d7204040818ac7190d322635c84171912322e0158c4899131ae40808103019e321e58b8ba4990b0dec2934c838aee15b45d14c818452089433c4c7f84ae09545748aed174131f608e86b898d70a346354c7b8c0e0adc3634c79963e2c941714c7784b61c7c12b4c7585c61c8416f4c7396de31c65998ba298df2dbc5d14c6d8b7e2e8a635c1e105bd31a632a869298cf06540d184f098cb11242298ba698c70d6435b4c618c6618ac35e82ff0d99317e026814e98bb0a3c35c4c5b84aa3166112837f0d8d315e30e868098ab0ba4177868098a7089c12c4c51862e19843664c4f876e0e641ee4c4d86961b32625c1ff03f22e82624c023005e1adc1d383d6988f0d243664c45884613a2621c0b7017213a2620c64b0eae192261fc1c90d8930f654e8aac97672ecc4ee4c3b9766276a61ccbb313b130de5d989d697632ec44734c3597622392619cbb111c530c65d888e0985f2ec446f4be397c6224a5f3cbe7110530b65f3888098572f9c43f4c2997ce21f25efcbdf10c5309e5ef8860984b2f7c42f4c2397be21725f0cbe110a530865f0885097bb2f7441d4c1f97ba20e25eccbd9101930765ec880a97e72fcc3fa4bd397a61f9a559cab30fb12f565ea87ca97df2fbc3dd4bd797ae1eaa5d4cba90f092f465e8877498372f443b94c19953e1d8260bc6c90641305636081c298270b5419e825c9823005435b4c0f88e611f4606c16f0d79302e0ca816e9813128c30e864c980f042c35c4c05874a01541eb83670d6d300e30e86449803)) (q (ReplayFast.packedGroup 6 0x2cbc5988d08978f0ddc3684e459c8a2f1a723c9091c8d39264848e48985f30bc47d4de7915222e25f9c8a9117930a644588989847308c6144c918b0232425d4cba917e530765d48c1c97b32ea45ec4e2b975238aa720c24100dd2f7618081c497b32f645ee4e2b97b220d260ecc1d1c552fce5f988329c572fcc41b4dd99bb22a52655ccab15292f365348bcc9c47388c5304e299c5238aa717ce2914552ece4df8bb299bb26fc66e4e2d937a337270dc99b135533964cc89aa9c63266c4d64bc5978a2622713ce27131138de71b8e309bbf38dc6ef4ced920624526c6c905122d2ec64628bb0984f231c5d84be397c622ca60fcc1f184d2f765ee8d8c97e72fcc40e4de19bc2297a715ce2b145933ae7158a289bcb37945134bf397e620225eccbf317b137665458dd899572a246ec4bcd94de2f325e7ca6d179d388e51a8e229c5327a47144bb393a22eca66ec9cf176530ee4e68c3a99b7272c61d4c39939230e26f1c9c7187130de4e28c36978b25c45e24e2792de2f125e5c96d179538964b58bca979325a45e44ce392ce2f225e3c965178d33a64b18bc69c6325147184ddf928638c2719c9411c6538d649f8e349c4324f471a4e439276390a722c9391c8938de4948e369c73249c71c4ddd924a38e271dc9231c75387e4908e3a9c8f247c7234dd7923a391a724c91b1c912ec646c8bb0986b235c61a4e1991aa30d2619c8d3186537564688c329863233c6184e17919a30c2617c8cb185d30b64378c2c985721b46154c2990d630a2613c84f184d36364268c26984b212c6124bdb90923092611c84718452f665ec8bda983b30745ed4ba99752363261eca9b18792f365e68e16979f2f3c6ea4bcd979a38625e7cbcf1bad388e7118e1e9bc337846ee4e239c4638826f0cde11bbd388e7118ce89bc337846714e239472388a6f0ca371bc138a67148e249c5738ac7134de59bca378a714ce2919b538ae7158cdc9bcb37946554e299c522832715ce2b141537966f28a089c5338a46754e2b9c5633b26f2cde519c938a64f78e289c5727b47154de593d63792718ce311c3538ce7198e2c9c6b38d47174e439c863902722ce451bcd2ec65d88e1c986b30d471e4c33986638fa618cc311c9530be6178de897e72fcc5e98bd51565376e69d8dda9d6308242c386c4991312846444ce1855233826a7c4471a9d33f667e8c06980b01346024e638566398a708ce110d7137c60cb8df0993b180435d4c6598ca1aea6b1cd991ac52ee65dc8c9c9ab302dc6ac4c218cb23082679ccf31821329e65386cc9d5f060c35f4ead82fa1afa755c1790d7d3aa61a286cc9d4f130c35f4ea588ce1aea751c4630d753a8623286ba9d3f12ec35f4e9d897a1afa74dc68f0d993a6608486b89d2f041c35c4e9582021ae2749c4910d793a4626086be9d1f125c35e4e8d892a1af2745cbbb0ac93a2628b86c4975f2ebc0524e87868e1b32742c17b0d7d3a0e1a686cc9d0314bc3634e7f8a361b1273ecbbf0bc139ee1aa86b6975b2eb401e4e7988d21aea73bc35b0d6d39d61ab86b69ce7073c3634e71977207b2737c0110d6d39b628c86c49cd714543624e698a261b12733c5b10836103a732c12b09021af2731c225066939860ed82dc9cbf18842f6864c9cbb149c3634c519a76314435f4e5b8d4e187433c4e5980b601845d04e5797721552578c19503361afc32b86cc95db2bb45788d6a9cab1ae414781009ca7187c3538bf89ca31aac5fc4e4f844a39360ed825497532ea43cb4de99bd223b2725cde911dd3926495892c9c8f24ac4974e45928e2522721c9471295379e6f389569c83379c4ac4de59bca27d26f1cde3143937866f08a3e9bbf377c5274ddd9bba295a6ebcdd714f537566ea8a829c7f37a44784e3d9bd223ca71dc92b126138e649589329c6f24ac49a4e35928e2532719c947129d38c64a389509c5f379c4ad4e2d9bce2572715cde513ed38a66f289f89c4f378c50f4e259bc62882711cde1148138866ef8a509c3f377452c4e1d9bd223d270dcde712bd37666ec8a9097cf2f9c4484e199bae29f270bcdd515092f8e5f188a29c2b11bc23882dc9c2711542258ba69c230a1c07681089c1f033c06a8ba49c1b160424f864a9c1700ac01685129c1335840bf4e0785ea0ba43224e05829e331417a86449c07008435b4e0180ae054a6ffc43f086a2e9a6fec0d30d6d37ee5f584109bf3169c6bc4df780a62e82605cc0b0d7937d635c810101aa32326f9cacb174937c60ca81990d9a1af431486929bdf02ec12a4c8f816e323a6f6c3f1199137ae36683150d7d308663083370d2d2f8659c8b3d1991306e0248ba098330fa41f88ba297a32fa41bc837f1a5334a435b4b2d833a136c35e4c6586e211945f6843b18c92fb623086ba97bf1aec223846697af0f5c1ec8bef874635e25f5c3d707c215c42bd8b3917452f6e5ed881e97c72f8c5f3cbe717d62f645f98bd315662f545f78bd717521e5c3ca86b917be1adc012879297bf2fac5ec8bf317a62acc5ea8bef17ae2ea43cb879506d21e4a5f5cbeb17ba2f7c4388bed103d2fae5ef8873184e21c45f5884c97b72f6c5968c1d10412f6e5ed8ba90f2e2f5c5f78bd515662f4c5f98b2d10112ea65d48bd118321d7c3ae8c1b0ede1b6c3b84bdf97be2f8460f8831105e308438088449bd31ae4474812111d5) (q (ReplayFast.packedGroup 6 0x3afe5908ebe9f9f0e9402a8419081d3f3660c840e96631ae40118b309f9704747e4c1db1f5d3f1e22684450da13f16630862918993f0e24683d89f831adc2df85c11b9a39dc6c983e30a062cec6364fbf8d9a18a474d4c87964a321a74fc6bf1d3a1d1c74f4fbd86fe1aea7ddcf330d6d3ee6162828505c53ede0dd84fd0d893ed61888ba4968b2dbc5a28ba30b7a1b4272bc4f71cad3ece5e886ba9f632b245d24faf851e0b727d6c5a7183f197433e4be5830a355a732c1311cca1afa5f1cbe7114e2f8a5eccef117b221145f28c1e9ed327047b489c29f5728147588a0696c3297463d8a5a97cf2f9c7b2cf650d6e1ae444480db110d3d9635d8889087a221a778cef10d71307e7158c1e9e3f3c7c7b286c496cb2d945b08d929d9f345c6c54b49874a2d247674fa99d321b9c6034fa7899613d27d2c6270c8d3e8e3148e0c9f3704a47cd4fa18e5e0f727cfc02b040e021264ecc9d023a1ae27a9c97d037625fa704ce090d7d2e6635d8b991ea639e27cec06500d22e827cdc05b1a652c9e5938d6a9f33131427a4dcb9b961b327cbc055029d3c6e2c186469f271adc0db8e6e966f39d459b8d92993b327435d86090c0a1b1c7c986b9051e076c16e4f938d76182430286c71f26180c0c784a503b60b741708d990c8e1914331861b0d72340c14586c51e361af43178f15176e3d0a78dc1b3165a32a40ca86cd0d7e353c76086271a2e325c6a88b411e353e567588f8e9f2716042c48f8e9f2308ac6484f8f844e39327c6c28d1f17078416e4f8985c21c6c1714b419d3a2d047484f859f0a1afa7c3c6010d753e1664b8e909f0719343a7864a9da7033c7694f819c1e3dfe5898c0c971f04ac2418152965b354c5964b8d971a2e3a7bec2f918193dee09381509ef318bc3234cf799ee15f412b4d4f8d9a1afc74e8cc9192e18346a74f7786f210dc5f64f018d9a0bdc0938dca966b102459a840c9baf0de4692840917023cea717c379075a102266ec997134e26e466d8cdd13ce38bc7168e23130228cc6748ceb1c8627946eb8de3121626d447e89a31c2e264445d898d131614447804f7593c2078c4ef4d179a2e2fc27b6c5b91eda1b1a7b9c98d0e2e262a7b8c97d038225fa7b7c83107e620ba791ce431176375c791890a9edb075c7b5c5bb0b6209527b4c9b10e3a26ba5a8cd4116a23a8a7b3c0d3029d3cce363837d1e653d964be850112fd39f627f8e7c982b1b1c35b850718292e566a88b9519313d8e2038bec9ec31c0404e4f2f8b623cba794c65b0ca63ca27aec3f51eb93d6606b80d30d6e0de47ac8d249e671b1c29c8f329ebf10dc35b4f5d997a0fac5dd8ba29eb72f047074f4b81ae034c7a58bec9eb312dc7514f578c8a1d2c3274d038522340a6dec0d31b792eb60ef802717593d5632b86809ea7384c35f81251b4d3d4657886809e9f349435b4f499e9210327a6c3a5009e10247a5c3790d6d3d2622e8e9e9e8f306474e4f4583b61b1a7a1c5fd0c062e9a7a0c6250c9d2cb659686cc9e6b110c79a4f3f8d6e13ec5a48d069e7b080c7874f3b87360ebc5d14f3986a2350279bcae71a653cc636683e91e623062637cb8118dd3cd62208ba69e6713ec72e4f3198da189c64c4f2f8cae19fa796c5a70b6e3cae5d18c1907361042794c6cd032e1afa793c2c7057e2e92792c0711a653c8e70b88fc9e430f9c1f786d09e3f25f40dc897e9e3b0e942044f1b97022e8a5cbc647172e1b14765874d1d1134fe23886ba981f303c69f86be9dab078c76a4f198d7a35e45d1847f1d1d3c5e2658d690d7e068c6064f15999a2fc46954f13874a01f41eb4f11823a06ca5c7cb8f0c893c3e0da8e709e1b188c2d485031cad3c2e1bc8f09873e1022783c6c506f20dfc35b86c717f7008c5fd4f058d9a354c7544f039aa61b32780c8b71c2622d2610cb131842345c5d24eff8d8a076468e4db78dba03646db4dbf88e232e46df8e9495d70c941714ab98d7a0c6c0928d5702ae0bc41798d5d198e303455c8aeb17413bf671e8d009df70a443624ef99c7a033c06a8d5d19f93bde0d884e89deb30642084ef39832346a778c7931c7a1e52777c9b1135e3b8c29083b3077a2e8a771c9b1135e3b8c28e86d09ddb225c07788949dd708ec0ea825c98db17046364ee987ba3b9e03580671741345e5db8d169dcb01ec0ab4ebf96262e9276ec1e11db92f7e7528bdf1d7d3b8e4d88525135d2d265a48c6298df2ce46374b4d969a3a4a770cd5d19e93b7e3148db49dbb078c0ed8ed50d8d3b6e6bc86311b693b660ab8e99159e321a76bc4fb1d9d3b56362836709f639a2768c5eb1da13b4e09381569da317bc5d34ecf874a01546c94ecd96a22e9a6e6c3a91b993b2e36285eb0c8e2e5c7354d1386fa344a682cd050d6d2e4e3228b930c953b2630286849d8f160c6914ec583c21b12682c3671a093af62e28ebc9d872bac6634dc584b61c6412c4da39b4637145d24ec18c4a17ac3234ebf889e2e9a75ec5c317453aee6d18c869d732bcc5d04eb7876a2e8a559c9b10a4226ba716c997132638b45594eb58d8a3ace0f0829105b92ace4d389a3137226d466d8de313ce27947178ceb1466388a6f5c4c509a637aa725ce4b0d712f56188831917a71b346f4c4cb0d7d36260f08d889c97357474c4e3f80461ada71ec02506d21ada70ec6b900562cc61488e94965f) (ReplayFast.packedGroup 6 0x8cc6254f018d9a0bdc6a9830f048607fc7808f0505aa333a82cc2cf0d9d2ebe11e8baea0af3a243a68e6a9daf1adc1b38ed6a0ab3de435e4fd59faa40fa7bad01d1eea279471450538c0a168c33e4ed780aa1adc1be8ed69d3b0aac7e44b4d8d7a18a45a68ede972b2e5464c8c970c4e3a72828cd991752191a681cd3f1a061ae25eecb1b1be93da615e8df49873378c61c8f691365305658582b9182a2f7415d504f81a6035c68986b6a08f0624823504d82520542825cd3f05be0a4435c504981a61ae2823cd7b1ace04bc0a950458d7a13146bc8e8ea087168c60f50418c4e15c43254e939af23a4a81fc1550dee05427eec2391fb93b7e76f86bc9fbb08d475e8bb517413a7674e8b411fb93a4635f86571d2140f622d8e909e6f2ba479b503b9e862e9c32986809a1b1ac46865039882e0e7c1eb4bfb97f61b12803c4171e15406632d86bf1e52061480c4c858d8e13ec6424fcf95762e82600c1e1040e09527a4c8ab115a22947768f649d771aec8128ea29a7b3a345ba8e8ea00716c433e4e9f96322c5c6264fe588363f92572c69d1ea93c0636682f70252049c7808ba115ca330a7f2c5b1081137866f08a66985730ac7f24f01824e1b3417b8f0115e6330a6a7c1c10d6d388e45b8451116938a64f38e2919d6388a6cdc4191e1533461d18ba295b740d456d8cb1201d40ae354902a9f0315a42ba8ba2990f033c06a8b25190e3e02815c6010c121ae408e86050d8e340c36285830d721804815860919a2366a819c6bd057a40ca6cdc11d05ba36647d784a50c893b3e0c2901499a3334430086b90c1240ac7d7811d05ba0a2c6cc86050d8e340c3628cb70c36198c3018ecf1b36353c6668127025a3a7c35e4d4f8d9a18a435e81250d7e30646a74d9b9b361b3468b8d691b15366e66681270d7a160c6cd4ecf99a21ae4300811d2056182416e828b1b3218143638d030d8a32dc7d786630c0615b47678ccd176e049c7a186bd0c5a366a767c6cd0c4e191c26f8ecea06b0874119825899a3334435c86092056187481a90370c0a186c30f8671200634f435b4d4f8996353a56dcba11962088412a4d3d882e3c2a801c0d302aa05440c283a500b2012c35f900317422eec20b8fcca0071b1c576900299a3180435c86092056187481b811d05ba0a2c65b861b0c3e19c430286c7083a02f40558f0b0d6e034c668815502a206141d2805900961afc2048fcd17d22eec5d0821d1ce634f45918adb0396003c75d8c0699a3180430486b920563ebc30e9037083a19c478586b701a6047430286c71a061b142c182dd0516366465b8b110c36187c3318e6519a21afc7a48c19177630045db81271e861af43178d9b893e191a600c6c7199a2e943668b23180235ac35e821d0442366a668cbe5025a1af46668cd0a06f02dc64e50358c02182435c811d0c0a1b1c81a8d030d8940d630086090d7240ac7d7861d0c36187c338811d0afa40d43668fb9196e0b7415e8d990516373c7078bb71e8640dc7e781850d7e401c35e819b1aba049c6038cc702a238f403983a508323f341e583dea00f15f4317849f0c8d3f3e30e861f0d72106c6698155024e2b3c35e8c07093e40c671e8f12a06f15f430e861f193a063c20f8cd302aa3014093849f0d7940d681a80b719393e5e0698f96a06b180430486b920563ebc2be861d0c36187c3388663023a180c81a903708321afc069811d196e0b741458d17206230647a48fcf200d40c62e086271aea1a6466682bd06860d0426c90310d7940de35c80d3030a2f947b386bd074a013c20c849f18020f5c6cc8e3d1d2940d633886b708363c2a819cccd20633574817c127181940b660680f902a140ae30281db0d8d370624c8dc09e3f1cfc1ef4f719ee23c7c35b4e239466388a814c1850d7d2c3e72a8b0f1919409e44b8f351129409621c84371c063a52811c6b91c7a0d9c6fe8e5496670f5c59983d89e8317ac7a04e9f8d7e18c43178c19192e3a7a7d7c11d1f5d2f865908da699371a6c5968af1032a326c35f8bf517c232b2804c5392011408619d82e09d73012402b8eb8a03f0f6439e83daa03b29ac66b8bcca0372634287898aa03304740d95017877236ba80ac1950365404e30286c6a02307e4807c23704ad40360948d671985303e6308c0ea017187c1748678a0130acc36350079cca05427d6c1851f5a1afa6d7c3cb1b5e3b9a802c4c50d7d400e10e8258a003131426586bd05ee1b327ffc2b105120b727fec6bd024e055c5638c0c9ff70b7c16e82b119993fde7fb84089ff32e1c6a54ff79fbe10427fac4f51fe72cb40d94ff198f60b727f7cca108193cae5668c8699cf339c79d8f2b0b5a10227f6c2b31cc13fae6cc830b0c893fa627b8ba29fcf013c0424c299aa6066c2774c2d804231225d4c28f0d712ec60c58de909dd38b636686270b8a3eae32b8c9896c32d847d58e2c99bb3eac5b08cdc97c72f8c5d84c2797c6309a778cef1175130767788c1c97b32f646164e2b9de238aa714cfab1c513d967b28c289c472d847114de196c23782675cfab19d537967d58de49fcb3d944464fe39eca223a5f3cbe711413f86116822b0cf13f7e59c8fdd96f62e8a7edc0d30d713f662528e65024a35a435e86291af236d27ebc6b901a638727eac43d01b61ada7e9ce3d0d713f466a986cd09a6132c35e8c670d7d)))) (q (q (ReplayFast.packedGroup 6 0x36f61008e70a08b090c7388d66a023096412a82011acd3c063668f01202143160ad8e989daf047486086cd0d760ac436382af16120a2c06a8bbf18f63b5c86290450b72401c6de86b6a08b3b5c73284a50d52063c057804d18be06cc6548cd320ce315c0cb8f290cf21afc2d990451d313b5e20b86a91e3a063c82e903f02b219e4652804900ae01542dd8d670d6e02dc6e284371dae1b1278eccf10b720dfc78e8150a18b129435d82af082e047486086cd0d520ac43638b0901aa31ec86286bf030a065c09281b319e21af40a783a51f6a02dc68d8da90b720dfc5c38b670cf1431635d82af082e047486086cd0d520ac43638b0901aa31ec8628be302e6065c0d98cf1029e0e9405b8d1b097236a2862c6bb082e1aa426286bd218a36a42dc837f096210325f1c93705621b1c15786a90d7639942528417177e13d45c5846f08d611b45358cf105621b1c1578c7b0d522f8c2dc867897c7232435d8e23055e105c4348bd9114e2f9c4608e1917c63a3c4808d8d120e24446ef80d50516047474c8e9505621b1c63d86a92086399440d84a521821b3466b8c3d1b5a2c2c4be89c115262efc30d90451dda05840ad815f02ba227448c8805115e377460e88bf1c6637545e288ff121e387c7108bcb130e43144228da90b720dfc7b78bdb1bb6401c2068b67166a3bc46158c47189a1adc66c85711846226c11f82d516623d247b289df0d8a267445d8de71a4e0db46a68e1b1c2e30bc517901f11fa24347238e4907863bbc7218e451a2a2f244c289810a662d847358bcd0c7e2a1c65550c5831e02dc65450c3893a105c84450c185621b1c1578b0901aa31ec2dc86a90d7619e433e8bf50caa430435f4e898e16054279fc6bb074a013c02686b706fa102c35b8e1d1d2a1b147e984fb1e7e318c5d38ed1167e2e8c641850b1d11430630e861b082e3f6482e90c09f7700840158fbaa18305441d290bf86fe10227ddcfbb0d8942f620b84f4a17733346e58ae71d0d42e63008680a16f04946e98e0118352f1e1b98bc6a16b3fec666872105c542ce05b825ea1631ae408e8e54a15f35e41ee4f3597863cd2746cd5d1b3e3a32856cd3f17523a52855c6af09d142a680b8d3296533abc5948d2e95f3369c57c8eaea14f267c7b9899ca14b376c33e50a1a1421afa851cd790d7a405c6ae8cc6993735e464d86bc97171afc5c5865b1f0937b635f865d1bd9428632b84cb1991427e69f8ba920d5427635c836706d21b1484dc2951d29360e0158d830d892f4e189831b17a5360e7e980211b06364a705c0211b06382a787c20300a608bc7875099992e3a8a84bc3151f0942567bb86b69eab008435c4fe38b763f327dac571078e0f72754cea91d0e0bf47da4cdd9b8633725cacb950d7d2f9e5f388b097b32f647f15093887a037435b4ab986322ae2797c1911e5d3c5e2698f169b6f36dc35c4c21964230825efcbdf0d75340e2378d029f5b06447d64bb183222ec2825c46f20952e3e30f8b8e969301545a44bad823e2eb26decdbd0d713d360268f4c9eef3ddc35d4f0d8aea3c32597c3790d752d565aa8b2e9a27344c35d4feb8c3e3faa7d4cfa90d71420e35f8197062a369a6d7c2f9174942362ff867895c7132c83b50639d0e1c447414d278a72349c2ea50879aa63a1a6e1cf711b861b1a847c41707421022678c6a919e141fe83f86bb1a7e423c843861f0d4e3ac4127846f20c61084252905f20c20b7c7f8832f16122c6c33c85ab0c3e2b8c84686b91aba323474c8e3d07b22ccc6d7813f1a31418e83f86bb0d7211bc69f908f210e187c3538eb1048e093c10584a520c6417c830864b05be3fc41978b0916361a0420b8c8d210201dc2778f511dc1423e84786bf20fe34fc841508f9d621a9c30f908f20fe093c35d90930c123852849c24f20fe421c75886a70c3e423c35d909321223d52849c32f1c293d5612386791eaa17343669093188e126c614509398c20bdc70650918c3e0c9c6ed8680a10f1af430f907f210e1afc69f90838d763ac4353861f211e093c84186bb1d621a9c30f908f20fe091c127909105d22fe2848c61f1f461b3424f8e0d084211bc16e832f0d02376c8408dc7032e13ba847cd9906123d5a846c3031abd421e35e849f0d7a1aec353908b0b62421a845c4212111421e353907f1d62093c7f59086a11313142775087824611bc16e832f18f619e283fc6a720fd4216630864ea1033184840507f894a106483f50838c12180416e507f848e0c3430f8eb10c96357c27a908104a23f4483f86bd1b8e0c9c2d8867ea0ff41f430f8d5f09ea3f4483f8ecf023a1ae2840cddb0d0e41da83fc61f0d7e132c62383271bb616c433f507d88421294274507b88420f5a83cc49b09e93cbe0c28f2f0d7d41de3668d53188d41d624d907389a613ba78fcf1f07ad41c636385af1e6541be8348e94a0db32b433c506b9b7a1ae2834cd3f023a13a2747c8f71cca23e2638ce0f1d313b8677086bc9a7b34f46388e8ea0cf315c5bc8678a0cb18142d18678a0c73184183864aa0c3385482fcd991752191282ec61f0c3a40fa5a0c6bf0c8a191c318862f0c36186464b8ba716822e8a82dcaff05163fea61cc2bd18713dd606a80cf199a373c61cc2ab196d3b5e02a8ed6987726dc61d8c391ee92d0632d8b40a08b1af479a9044a02340446ca825504b2) (q (ReplayFast.packedGroup 6 0x128c69984171851354e74f86bd05d2128c17a8c611a723e0c6cc8d530d893d7e74f86bd094605140a682f50b061b147af8d391b32354e758858103c2354c77b8f8b05be0cb46094d538b023ac46488257065a0cf41724f5f894630347e88fa89d3f0c9c17484a30e1e05140a682f105ea3a7c3628f8318c218a43668f5f098a354c83b848d0d7e369c6978fc51b963cac56c810f158a0b342c184a30c8a3fac6608e990d72047c367801b003a1adc1b583a707b53d7e17482f509463a7c3628f830c521b343178f5f0e1e053417885830c8a3fac2f78c2d082e38aa616c6b91fa23a5474c841702ca3cd427781970d761afc2398c97185a3e1475383ab170e34f274fc4171d3d3f3e0f082070456095274fc4a3029a051438783271ebe3a7c7e78fd10d76322c8438c909f9f369c2628e2a9d3f05341788e9f1e563f3c69f8fa89f9f128c27a8fcf1ebe1c3c5968d0903653a7e7e78f5f064e0ba4251870f028a053417982f51d3e2f4427a8b2d09a613147068d2f0d9a1afc7e28c4d1d0e192c5738d671d62358404883a11a36103c36385bb1b192f4669f8fa89c1b2cb47e28e0c9d3f128c17882f3028a1c3c1938fcf1d3e13d457a86ba98b316ec115908e95eb07848254e9f959a2cb426984c51a5e1afc6268e9f1d0e2b9c5d28af51ac22e8435d8b1f01220e842088c5917a13f3e19382e909461c3c0a2814d05e20bd427784e92112134c69f86bf1756369c7d48f2b159a3f1474f864d174a366435d8d0d18f13d7e19384a30e1e05140a682f105ea108c79f8ef71ebe1b1435c8fa91f9e34bc6d38ac1156a3cac56b82911d2a00ac55b801f00461b3c35b83a71b7a075435d8423086e1214243904b09e93f3e0a684a31dee3d7c36286b905ea11cc7e782911d293f3e25180230d6e0e9c24284370d75322e35c8feb19152ba657a8ae91f9d3d7e2518ef7029a3d7c74c85831fd53d7e2c186b905d2128c77b8f3f08460c9c3878145029a0bc417a8feb0c963a547e28f2b1b4e11cc35d83a1185b12146168f5e9e07303474c8c611b32193277bc4231a7e3bda79fc4a321863cfc7814e378d7235747d44c8b99163a526c6c1d704a934262518d3f09d21c3c78886b89c5713d42778d3f03652ebe3258c611dd1403e31486a10c952eae0d18d530d7a136c3664ee98d7a34cc72c8ee8a1371ae4011909a9e0316ec113822b19461b1a5cbcb970d713aee0578c449fab160c6244f3f8356108c25186a11a86430c35f84db03461af2843c5bb045631648474f359e6a367a7e8c1a91a7e3f4427850c3884606ac2774f7f9e563dfa83dc58120f537a66f484eca18312743188646972f383c7254ed78d5e16bc33e4f1da0ae1b12585c4a518f60abc35d86a905621b1c58585b90cf2186c6d4837f0516035478e86bd1dae105c2068b3520d22e1c5d18d790ae2407c5cb8e949daf3c7435e8c7b055e1aec35482b10d8e2c2c2dc86790c3636a46ed837f19e23b5c86086cd16120a2c06a8bbf21861afc8438151074a011c79f50879bb61aec363837f0b721b343548c7b0e1604bc0a783a51e7f014c2058d67170e3cfc3668d3f05ae421c2784f3f8d8e3cfc70e8b9b1b2e1b12861c6a921853c7663d82af0d761aa415886c7161636a476b8b0901aa105c1bf85b90d523c7420684ef024a12c435f4b0b9dae430436686a90d760ac43638b0b055e2c2406a8afd18f6105c25284e91faa410c84486bd1b7e2e5c75d85810af615c475885831e022e8c3628bb503c22eac6ca8703201d3aee25286bb055e105c76b86a91faa422435e80d509d22bf46df8b971d762ccc1ec8f1309de2ebc25888311c56376c585897d12c2246474788c910d22f644538be71c46230470c89011dda227445788bf1baa23fc4898ddd18f62c2468489371c6638944c38c271b1a38dc713828b20d23a6426482b10d8e410c40d846d08d643043668d531a1a30f46d689c115262efc66c90590cf2186c30e905d1746241c826815f02ba2eec5b983c3121e313457188051b2a26347718e1f05aa359c77889951c42277c73881ff184a38c467181fd150e30ac4c186c5133a32ac44d901d115633741238a2ea0b3376c35e8d530b6619945d18b750796192c800830f03fe34cc57181291acd2ebe15786a918f60ac46d486c697573ac42c18e710d8a359c0f0825c9e0335ec7808f129a1312cc0c48c571aad3f5675d86bb055e105c76b86a9094a13a486086cd09de354c83482b10d8e2c2414580d518f61afc0c48fd50b5e32942c08e5b0cfa186c6ab86bd09a23a545cb83d907820f246bc8b7f0baa14d429c8d090d8a2eac014801f175e078c82582cd20b12ebe04380a9175d3f5635f8ebb055e105c35484a520d2430436682b10d8e2c2414580d518f63f525cbc36906da1adc01186c49fab062474a8fd500aa35ec35b83691e263c0675885830d8a078412b809904b93f560ac814f19a6049483386790d7a16cc6bc8dbd0d6e008c362858306da0f626dec369074e0f8275dc6bb055e105c76b86a9094a41a486082b10d8e2c2c584828b01aa2efc63d8e1d20d63a5436286b7010602047e9858320e23aec35f818919e2317a75dc04d09de1b3484486bd1d76315c6e8904d1b7a359c12d4ebb8d760df4362804d095e196c7518ebb08663f548268ba71da23c045cb5011816240446ca81fb201d) (ReplayFast.packedGroup 6 0x34c35c50959cb6394c0a84cfb898a38aa7accdb50d7a066c69a81e31e0617442e985cb01761ae408e81b31d9e06440c786bf0d7640ac729867d1cb63d640a88e1d024e1b1429c86c71ff630e482d8cfa9a6b3ebc6da8f030b9e17442e985cb0a7e34d429d86c70d7202ec84a86c500563e7c5fd86bd1cb208840da8f3d1a3a12947f54bfb8d76180436280bb1f3e1aec5fd8191044a3c3c237825f1ace2af47a581591ebe055a5fdc6bb0cf2396c30f8bfb031e317c2378f4a97f7187c362849f1e161adc7798bfb01a63eb46cc8f930c8e18c45b34faf9f5e14fc3628bff052a1ae284ac21d0466097a5ffc5cb0ba22ffc35d900b1f5e11bc29d86c70a7e082c6da8f030ba60c3c17b86bd093a3e6435f81850d723d2c5fd9095029d3ebe35d81e317fe082c6da85d10b9602ec7d78b8f0366354c79882dd1e5e0b7a5c7c11d0d71354e30f82e90cf13cbe169833f061d3ebe6da820b032217442e58bff0cfa376c33c861f030a1afc0c78bf51f5e3cbc35e85d3098a127427a909f1e161ada797c19b05ee0c3c1698c4c9f5f3ebc35c4bff98f61ae47d786010d753ebe0f18fae9f570e840a74db59b6a047435c4db58b9636d47d585d10b922ffc79786cd1aa63a6c5c78f3f1e06078c3098f3105be334c30c8d17161a0b72798c28f0d712e3e63d860f03c63fc417082891a2e180c35d4d538d9a17442e48fab17fe02ec79781b31aa61afc0ca86290d7936d66a986bf017617442e48fab17fe3cbc0d98df10cce02ec2e885c91f562ffc79781b31aa61afc0ca86bd0d9a173c314849d1b6a19426a9c6cd0cae3eac2e585d10b922ffc6a982e90416173c64c8c610c720c3c31d905e9aa71b3432b8d530cfd3cbe36681850d7e3cbc32b8d538c7232625ffc6cd01762cb45ff81b3099640a25ffc11d0d713eae36685d10b963eac5ff81850d7e1aec8158bf497ff3eac5ff86bd0d9a3c0c2e885cb1aa61afc26586570cfe2e3c30d8f309aa73c0c2e785d10ba6172c05d8195024a2fdc252864b0cfe1a1c7154fab97fe1af405d8fab1d9e047435c4fab8d7e3eac0c886cd1e06173c2e885d30176132c25286451aa61b1c29d85390d8a078c27a8d3f15b20b747d982de95b30a4435c4d538d9a132c2e485cf0ba2174c3338d511c5613d40d486110c3a078c1598e051fda18641708b071a2d3eae36684cb094a36d66cc81910ba2174c05d8e2b09ea06a430b8fed0d8e078c29c82dd05be1b147d9c2a91f6637d25ffcf030b92173c2e88bff1b6a1b343148fab0d7e06140928bf7201d3eae7d586cc97ff1b342e7849d17fd36d636685c90ba236646da86c503c614e429f85ef0d8e1ae408e8d1105be0ac468b84d31f7d3eae26c8faa9b6b1b3478185d10b9602ec35c8f9f0d763e8c24f83c91b6a17242e886670d9a18a42698c989b6b18a48158bf50d7e06145fb8e6509a636d2597c61b1f993c0e2e985cb1e9a1aea749c6bd0c622d6c5ab849f1d25403e24e900e98ff049c24e86bc97233a845f68b91192d424e84986ba9d3f102474f8d1a9f7b19fc3a986809c9f10245b18ff6992b17c43628fb380561ae2787c2f31e1d3bce0278f6698b7263c6f189a5136931662658d2c9e7f1abc33c4b53a0562fe2791c6bf126e388c7914dff9ac20c6c6974f9397d20de471fce3f1f25425e62890969e633cc46644e858afa1b127aec6bf1eba3a127afc6a91ebd395e6508e569a0f3f4c01083a10d6e10dc6834cc78d7a331c3888d189fab3ac412e81e10b061b12645c6cd16060c446e54e9f8b6a30627afc4a30d723d7c20b90689ebf128c7af814d1d3e1b1420b8c8a9d3f1ae474f86bd05e20ba42518f5f1fd6053474c8d5d17863a5417a8b930c8a3b447ea906b0d6e37fc1d08b529fab128c20b83a11fa92d4e35b848516a635041bc86ba9cbf108c05d84e89ebf3d7c74f832705d21c3c0a2814d05e60bc417a85711d6215ec2c08e5f1e7e31642518ef71d8e1b1435e8e3708460e8462d8c431de61b1c0eb8225055a09745748d2f1f663bd262dc46f0d7531662c084a31d8e1b147588c5908de1aea62cc417094613a40d981e118b13bce20b83a11de6346c35f8f5d1a5d316677b825518b2316c35d4e5f85d2128c7af82f51d8e1b1474f86bd064e1c3c0a2814d05e2078479f8cc71a6631843268e5f0d7236642f48d5d17860aa45d38c95082e41a264acb3105ce1adc79583a71a42369a79fc2e909463d7c17a8ec70d8a16040f08eb11e7d3d7e7af85831d62160436281e1192a3cfe79f82551c9e31647de86c6992b078474f86bd05d2128c0a2814d05e20bd46998c610c9a366464a8ef71f160aa471b4c9584aa316462d86ba9ebf3d7c79f8eb10b0232547278c591f7a1b1a7afce9f0d7a0c9c17484a30e1e05140a682f305ea3d7c0b38c7f1dee3c0a7afc1451d3e30347af86cd064e1c3c17982f1165e369c6978f2b15d20c9c251870f028a0bcc2c18eb10b0231fc3628ef703c23e24196825c965f132c2c185710af631fc36284231ab22cba7afce9f0d7a0c9c3878145029a0bcc1788f5f1aa62b640b18ac50946160c2b8857b0d8a31fc2118ef7165e02dc6a18c4d057a38da597c3a11fc63bcc77a86c717d22cbc1598d28958b369c6978f2b15d20d3a63fc5830d8a16040f0857b1d6215c47c88c9118fe16ec20b83a115763f346974ad98d7a))) (q (ReplayFast.packedGroup 6 0x3ea47328e8c9ddf3adc77750df882e41d286ec46f1eb5426e069909aa1b70f6c3a183e09eb7108424d8f5a9efb1af46ae8f7d174937c604b8b2899db20144038ced07722e8a5bbc6550cfa2ddc6f850d98c363f645fb50d7884602bc1ee4f5b89a613d25efcea50d7e04940ca8bdf1eb6369a865d0cb0d7137f602a80d319a9432e58180cf1c6d416609e905897bf2f7c35f8195024a1aec7528bdf21952b5e18c8d5c981f35746074e3f8d6e00e471f4ebf81aa033c6b486bd1aaa321c6d38ebf15ad435635e86b9094a34fc2c18f8320be318469990d507ae31fc1b38dfca1ab41ac03186b706ce0f8a869c0cf025a055a868c6651931433e2c18c04a19b1afc04581131d5d3ce679c86b699ab06246c04f819f02192a58fc6bd1b4e382458f8cd4a197384c6d34bd3a1260de45f650c98d7e0494864861f05e62ebc56f8bd2a1931afc6ab8e0101ea3b0c5e950c785f23b825d6c03717592f4e35f818d1aaa2e845e98e089c2f1aec75087351d493ade1e18eb69a4f34bc0468bae9e931aec2f485ed1c522f7a5f1ce651dbd3e962b88fa49f873f0c3234c37986e28c2738cc9d0cf92ac60c48ab09dc715a47c08cad0cba19fa7cdcf9b0d7941660ad8fa89b7b195c3424ab789e21d042764f538ad637325edcbdb1ea53de62f58f7895af3c5c5908d5c9cfb17bc73e4ab59626383a645c49d19152b067f58e989eb7045c7ad4c419cca35a47484e818d8e373427d85a31d022e0c33e4b478d52352485c8601080e2d1c7508b9d188141c6363860520e137960a98d6909dd3e1635f86570c323e12611c72f07b13d967f58e949a9f12748444e6b8d8a39ac6a78e7e97e730745ed8f53113622ac45d8bf3116e3d9425b8c2310623bc260fc59f183d30de61b8de49a9f1cc46a78e6e99eb33d43868d189b1b1ae400e80eb1a0138363028ed6991718a47c14db78d7200846db4ec98b5e3b22742cd9905223a146014abd98ea0b8c3638c7b15792bf657e8c8a97a304a46634b078d72357466f4c259ea630947b78ef09bc7378c5834d0998463d92843cff120cd3c8e0108b751e4530b621086a520e933062108d0e9a5306fc7374db78d72327c6df8cfd01f236da569d0511d293e9e3528fa69d5b3ab45698d2e958b1a247c24fb398c2313256ccb75174533ee0588fce97670abc3668faf05fa372a76dc6bd1db62e8a5e6c6c51ee629ac66b8bcd13262ecc61d8ab317452b365668acf1b4d30de61b8cfa9e5f19548294ce399c64082798c57f0a721752855c421215530ee362899d203630ea6a9ce95171f00847914bff8d52105c2744abd8b5e3cfa7ffc1db1ffd30ae08a8c2a9e1f1a7432b8fbc99db20141e5880699d333a45a04bc59746352c82b4cdd8e2a3a0a615c10d0d9d3c8e0118e3d0d8a352c1ec50578d8a0f645b990569d1f3a3c7914f539ea630aa6dace8f1b6a3372611cf531845370e6e18bc49c4f370c7134c2f9d1e30ba613cc271d1e33b279ece8f11f92d066e1898099f736d44f14be797ce23025eccbd9113d34d65f388c297f73a3c47f4d119d1e2402810cdc3130542566e18986960f36d44f24c5b9b6a279a72dcbd911392dfe5bf8e5aa14f105c6864f1b98c23c6a5b0d04117453d8e69f8f6295932b245658da69bef011c6fb4e29887610cc5d34bb39b6a265c4c989a91372336c5d98e2916c227948538c5a9eaf076c61c4ce785ee303266acd5d1d853bee0928d85809a055a7b8cd5509d52ac60928ab09d873b0c6064d7da06631326cac6bf025e1afc0448d2e9aff35fc6ca8d7c9aff08dc6bf4c2797ce23246134be797b2229c5f34dc39b861b147b88d850d8d41566b38dc49b271adc1b384ff1b2531fe71e8e9497b32f647a9c8690846219a6c2cd851ea61ada80cc48b07b930ee4d1898f137626845d98c3a9cb72db45d14c7da16a1b327b9c997134e26a44ce8f73132141fe6bc901e9f570e947d55009884215fc6024c1b80ae306a7acc3672071353e2808d4e9f5f0aa41578ba4a17f16e485f4b4797da2d1c7504db593c2078c4ef4f038b9e17442e580bb1e0636d47d78f59049e081c36285390a7e1b1c804907f18fa396c08e86b89cb731ec33e8e5b0cf20aac15890190d723dd46e78c7f02a1406605d86b90c323dd46e7901902a22edc0938ed120aa2e9a63ec0bb1e0636d47d78f59049e081c36290090a7e14e412385cf0ba2174c2e58c7d05c20b746cc8efb0d6e33540c781851a4a1afc35d837919ce430435e819b1eae191c6308627188e376c815867c9eaf1aec273902b1d4212dc33e4cd59b3232a435e849d19aa3d5c5838bf71596333277dc6c70d760b8415e902b0d723bec010905b212a337c5678dce98fb047435c50098a7e14e436385cf0ba20644252900918fa398c810811d0d71408681081b298fb40247f58c7d1a213d667ac849d0d763d645fd86bf098a1ae42e88f031b6a3ebc69a81e31eb2173c67d8bfb2056047477d8e1d0d8a14e43638c3920b6373c5db8acf1d3236647f58cf916823eb40a74bfb9b6a02ec0c281970366047435c4cfb9b6a02ec67d86bf030a065c0d9811d0d7133ee35d8db51a6a078c67d902b0d723bee08e80d31eea035406786b7199a41c477d82de99f702ec2e585d30ba23c0c7ac8cfb2056069c5fb815702b23d7c33c4cfb99f606440c78f0b0d6e2fec815909497f7) (q (ReplayFast.packedGroup 6 0x10847fd86c70b5e38347988ddb047e41dc840815f20a23a627fdc46f0d9a34fc7fd828b050a3d5c5d24ffb83b63fea6fec0d30d6e11bc69f86c520e2076c7ba5037a06e37f25e8c6bd00b62f426fecdfd18f62ca435c8d3b084241f42c084a51a7e350c3668fb9074a30141eb86c51c7a3e241488f689f731ae4594907d1a7e37f463d8421094a350c3668fb921161af45d78f7b0d7618143638d3305163d5c5d24d3b965234ec24e908a9a772ca469d86cd09962b7a69dcdfd0d7234ec1458285175e013435e8f7b174a1aec3028f570d8d34ee63d86bb0c0a1b1c699d07d03b638527bdc0cf1ef52ebe35c8baf05221b142be84a51fd52ebe35d861f175e34fc2378ca50d8e34cc0ed8ff095bf108425284ee9a67187c5fc4baf975e40ac83e4baf8c3e2fe25efcd5d160e049c03a8cc69bfb180435d4e51893642227c3c5ab0c3619e27a9c0cf02ae2b3c74c4ad996662b6286dd0db1ea60f627b1cf630cf92ca62528b291f0e2ca4728846f0d75394635f818916521ae472886bd1bfa2fdc02684210b020e941ee8057024a3dc45ef905d1abe2ebc6998adf202e38242d58d3a97bf1ae47a586ba97ef160435f81251ba636045fb90930d763304848864508de17b45ef4dfd8d721afc72886bd1bfa1adc59481891ea2358423786ba9ac30e9402b8d61009a108435f86bd1bfa1adc7b88df1213a41ea6f8c6bd0d7e049406780d50d763df46f88cc09ac3108435f86bd1bfa1adc09281891a7e3dc46b08d5705d62f8635f90911c2e369c0888be09ea31af435f812521a6374c30f82eb0d763304848846f1ea2369c70b8be1822e3df26b0c6bd0d7e04940c480d51ac139462c08b291ca211bc35d4e5196523e1c35f81891ca2187c35c8f970d6e10845f08b290d76437466090790d9a36447e1811d19853f0e323848d1f423f0a6c8cb290d7643743668cc10d7e1ae46c8811d198536467288b290d72108430f861b0d7643743668cc10d7e06247cb86b716fa364402b90090d8a075c1138205208e42ca5bec6c70a7616bc5be85d49b231aec0c48f4b029d31e61e0836107b139465948f871ca22ca2611c50316f92f865f08b2908de1aea5becd7316fa308a5f0c6b917c2187c2c084210d7e06247cb86b716521aec3009079099e134463c83a5009a364478f83dd06ca0f1c1db8cad0bd2186c63286d1168a14dc2ea4c7996521aec30086b917c2187c35f81891e96053a5f0cb290d7618047284c23a15e35e46114e87815e06ca69dcd3b0d053dc60ca8f7096531afc0c486b916520e940268e8717c21af40928421094a41ec8048e3d0d8a0a4474a8ef918f237c42778bab1b4e2c8458e82e29be31afc0928189032a37c47674be19d0e2ca435c90b5809a160424f83a50842301478f86c51c7a0a4474a80d503c20b7c866c2dd19ab2c6c6464e878d7234fc08e907c9ac303d46b04b298d7e1ae459486bd0d7606246e9861f1d0e32943638cd501aa033c21090cd0b02129482f84ef216a2af475f86cca19b1ae459486bd0d7e3a1c0c48dd30c3e335406a8125032a43342c084a51fd6357c55e8c0b1e562f846ae50cd8d7e1af476780a70166065430f80d5019e04940c4828f05da3df455e8d61057e43346a24e878d7234fc08e907c9ac31af46b08c0c9daf1b3466690b505be0b8c3638c7b1dae376c1258e8696532ca485d86b918d21afa661c189015e2d02634c18921a6127c2c0842118d2167c2d785ab1af21b1c66186cd21ae13bc5d58fc503b6416a7e2cccd1f8a42d286bc49f0312065c0d980af21ae0f6471e872f0d6e3d9c0698f649987403c7ec8bf698d331a435d4cdd8d9a333466e8cc298d3127c0c484210b0231a483a84ef0d9a2eac5f180d505162c2c66982dd194a3d125f1d0d3199a2f8c30f8f670d6e3cfc7e2c28520a22e9418e8fc49e7f0b7c63a81e120e21b12634c49f016e062464e81b3202a31a479f4b298d7234fc08e907c97c7192c33f8ddb1f8942ee2c086b92176126c21090690d7e2f8c0c490d3051e2ca47b3814f01aa42d466686c705be2af40f086b70c7e3b52594c61f05d6333455e4be3884241d436650bb8b621ae435f80b7093604740c48c9d0366405433c8c69832e2eac6344d618d7e0bec6b04ac98d7e06240a9815705d60bb456490bb1c1131a636686bd0c52186c5fb8c6917c5358617c8d6116523ec47574b41832e06ca70ccac9161a378261ac1e10d8937866668de11749316e79386cf0592316a6f0c28305bd39c62578e70986f26cc61b8de09a6b34d461a4be797ce38625eccbd9115d396e72d88ae9c8b39145a04bcb979642525e4cbc9204130d661a8d109c3338646884c3398662fea6eacdd517f52e565ca86cc9d7f134c75f4e8589463a12754cea90d99437635a90dc9dc71d547714e5796ae395a5c8cb910d7542ee85d86cc98b31a8c62c4c1598f6305255cc7131571426e84d86b89eb71a947ad4aff95fe432a57dcafb1efd2e265c48b8a97730ea45dc4cf599ea1af25d6c0ad175931fe69f8c7ea0c7418c36650c39aaa430a786c3b11e1942362dc908c9e7b195479e4eef89962ada559cab31ddd316e1608ba49e7b168c3414bb98af62ee2618cc311e793b7e7328d691dbd31a636683b71af231b46344f198d7a015c09e90171a313a4e7498f1899b7336c62d4e259c4a42527d4c6b9207e) (ReplayFast.packedGroup 6 0x1b3418a9077032e3c446e58ead012e434a83bcb2903263e9c24f908b0c3e0ba46af8fa30d7e1b34210831505e613bc3668d5520ee36546b3508b9f4e127c84580b71d053bee7518c8d212638f4789814e9d071aec59481931f4e127c8458e831f2e1adc77d86c706fa40c408e84210b0232747cc846d19c231e47d08f3318461b140f1853505220b7c16e82af0552323471e8f1307b2053c1dd90931f8e3a8a670cfa7093e1aec8458b29032604748188c9d1d063e5c35b8efb0d8e0df462f9093019e035461a82a919c23ebc28282851ade16bc72e4d6f8d8e078c3a882df1f76323261ac11d04560cd461a8d6e9df740c459481931f4e127c8458e83023a08c41598335216a054c0a78acb01aa076c6b750319f4e127c35d84211b093a0e7d38b2905d2187c7d1849f1abe16047f581930d76422c08e84211b0a3a0c0678f5320623a52741c6cd05e233fc666832505be092c7414fa18b3a16a46bc8fa0984717546118e5c9b0b11bc7cc4fa78d7a16045948421094a3e9c6c286bf06360c6477d80cf01aa3df46aa819515bd3df635e8d5d024a2ca40c98f7d181a3b0c6af861f216d3bee35e81931b023bec6ab8ab9074a3fac7b88c7f07ad36167d384a508421af42c08d8501a6033c06a86b71c0241a45d78cd3163a2c846b782e31b323b72669c421094a41a406986b70b023be481c4baf8842129435d8baf1aaa13d42c08cd2975f10842528d851c0241a406a80cf1f4e1af45948baf09962f543668dcf199a092c7544baf88421294594819315be02dc7154e019b0a1aec23786011e95361625284210b022ca40c98d8518be053c1d28c0507ae1b1471e829120d23a526c2cfa7064e2ca27d3c6bd1652064c7d386bf024a36147008bae9b0b2ca41798baf8d7a3e9c35f8125175e361425284211652064c8348e091aaa065456f4fa7975e1aec06986b7019e424c25286bd1652064c7d38e871aaa430c56f8c9d175a0acc363837d15e22c425d6caf117593a1e35d80d30d6e033c8498b29032608ac73183350d8e2ecc1be865716213e9e21084a51b0a2ebc35d906901a61adc06a80cf21261af42c08b290326187c17482f3027e3fac6af8b931f4e3a1c6aa90c315be0de464e8dbd0d8a3e2c7d782a901da3be468c907b07b20ea480b4e87884212946e584cb15be02dc7154fa7975e1aec21084a501aa2ca4174861f1abe3e9c2c09069019e064c7438d5519a53a1e7438dcb09962b7a5d7c4a508421af42c08b2903262ebc35f8d811df6355c1d2804905d23fac1eb8c7f1c7a3dc474a90c9023a13aa5d7c4a5084216045948193175e317c0a783a5180a0f5c3628e3d052241a474a4baf9b0a129421086bd0b022ca40c9861f05d20bc41798feb1abe41a47d38c7f1d2a3a6478980ed01c2055c7d7812902b60b745d784cb04a638aa7d3c4e91f4e13d43668b2d1af9361625284210d7a160459481930456361406a86bb08de3a9435f81251ee22fdc19a8e01163d2fde35e86bb1652064c30082e902962fda752c6bb0c0211bc06986b7019e424c62c84e909ea3a94596844f1e92381c5d983349b0b129421086bd0b022ca40c98d851c0a1afc6c081251aae0e9402b861f05d23fac1eb8c7f1ee2349a702c421165208ac25286bd0326381481f8335024e1aec2378c59198213d45968bb29c0b108459484a50c3e0ba41788d5f0d7611bc62c8cc109ea1b345969033189936162c08b29094a1af40c9804d18be36146628e050c3e3fac7638c951d2a32fc3628d3f02ba3aec7cf4e0981aa2c7c6d38e09190e3b0c07c82e29563187c174900e99ff127430f82e91fd6403c67f86cc9b7b1aec7518e7d192d334e2378d3f1652064c02686bd1da6334c84980d301aa1adc6de81531562399481e8f3f0d9a195c620845916222eb46b781db186b41c461a4b1199c20acc30c8ec90d8d2eb66e883349e7f3cfc07f80f9050a33f47d7831104560cd26dec0d30d6e424c2378d3f1652064c02686bd1da6187c17482f3065e0c9c198813f1b7a2eb432b8ec90d8e340c3628e7d1e82325c1bc8ea2975b03540c9804d0d7a3b4c33586050d8e2eb40ed8ff11eea32dc58880f91e4e2fc45d28d8f05822c8c68c8dbb006a39ca6dec0d30d6e035435e86cd175e3cfc07c8bd099a72ca40c9804d1da6317c0ab8cd31b020bc417983271cca04a481e8baf0b6236f25d7c6cd199a359c831503d8cd640f2594cb290d722ebc81b8f87183e41f40c78f970d6e39c42108581094a3e846bc86bd165240dc60f8baf0d7241f40c78f970d6e39c42108581094a3e847fd8f871a7e02dc64d4f3f999a3cfa64dc1b31952326c3664fa19f42436a7fdcb29206e41f40c78421094a13d45968ffb21263d8c05b81b29ec7129421084f51d4a12bc7b14ffb8d722ebc83e8e7108421604252818f029e0e9460283d70d8a38f408e82911d2939c65d786b920fa063c7cb86b7165240dc60f8f87015e317c35d9093084212947388d3f1d0e3fec23784e31a7e129406a80cf033633346fe86bd1d2600ac1488d01157a186479a4e719c2e2fb427a84071ce13fee3668657200541f659486b9084241f4252908b15be34fc6a186bd1aaa1b3435d846f1ff6033c06a8e0d05223b5a706cdfd0d713fee35c8baf1aaa1aec2378d3f207e049c7fd86c505223b5c5858f8a9ff71b3469f84a50b02))))) (q (q (q (ReplayFast.packedGroup 6 0x3da616c82db1ed1314e7d381890d7e063c35d8c2d18f6180430286c703b6314c354841717fe12946a78d3f0d7213bc170905b1aaa0cf48194d8781f603f47f84da39b46361a64cc65709963262642c6c70b7232127cbcb0b199936e62b88db89b63160c6d84acb985a35ec82786c703b6314a7d3c6bb1f4e30b43548417094a2b2c05b870318863bdc86190a709de1ae47cb8b1d012e433c36281e120960a4416e8b0b1636323471e8f131faa35ec3668d6921be350c0aa8c871d5d2c7625286a9029e379484980cf01aa1b3473a8ccd1b9e32dc82582df163a1b146cc8ba91e363132565c6b9185a1aec20b84a51596433c36281e100aa013402b83a51f4e35fc354906905223fd416e82df1636383c58b8b151dfa0f5c7588f95182a30fa565c6b91f4e1aec20b8d7f02a62b2c7329093094a1aa47cb80d520d21adc73a8ff51ec21b141488ff105ba0b7c58d8ccd1c1e1b345e08b171ad23e1477e84ef1c562ddc7ec8cfd0af60ea401583d69ec31aec3548417094a41a47fa8fa71afe424c7cb8e750d6e03540a98acb0b060d9c7b086c706fa13ec6828b37195235546b486cd199a373c65b82df163a3ecc8284ca99f4e3e5c35b8bb90d7618143548417094a41a47328c2d1c5632a43668f3d1e5e357c30c8dcd1fb2374433e8b950b8a0962654c417094a1aa42778ca9032e3b6c35f865d20a53d862c186bb0d52105c25290691fea3e9c6bf90931f2e39d40a98e65044e3dd43668d6909de38ac8158f6117d22e7c7c28b7721b2340a7c2cf850d7d2e7e5e08ec11d3a383a7b0cf61013a05d48504ff5894a105c354846f1fea429a73ac6b703c607840ed86c50d8e160c1b384fb0c0a0df476e8db31d4639d42f585ef173e3b326bfc4a50d5230b40a781550092433c36281e11afe1b346b48e2b09ea3f4482586b920b20a4435e8e150c522c2c58d8fa8999f2c2c6674d5f8caa195c6af4b4983c22d2476e4d038d6e39f433c903b080a2d425cec2011fb93e167c28ae49f4f3e9c18582ed05d60c1430f86a9094a2e7421180b70d76343477b90c309de1ae4681814b027e392c36386051e1e424456490df1c11392e0ed8f7518ea3fc43668ae51d7d340e3548b9d0d761ae421180b7094a13bc8618ef717fe34340588fa706160bb417583050c3e3a5471e8d030d8e18146519065212216cc5be83a50286433c1f086c5214607848258b1b1f192df635c81571ea62df2681c6a9173a30b435d86b9094a3bdc05b8bff084634343818fa706160c34175861f03b6340c63a8e9d04ba3ff47258d7b0d7a437c3664fe19ace33725cec6a91f4e0c3430f8c2d1f1e1b1c67786baa117160c3624da59b4a0f827d3cc2d1f4e108c252908b173a3f8486786c50286015c38180b70d522c2463d86b920d20a4474a8e3d1e263f546bd86cd1a86437c84890c3163d2e7605b8b0918f61ae421184a50d52187c06786bb17fe424434090c309de2e747c186c515ea33345f886cd1697347c75f4b9d98c21a1c6e5506fa01e1b327f0c1571f4e02dc21184a50d52422c5848c7b0d7241a435d8bff2122430c2778d691fc21b141488ffd15e93f86584861f0b063e0c7f58c611ffa31327d3c4a50d52422c63d861f1f4e0e94026805502961adc20b8fe119223fac1eb86b906d241ba7d3c4a50d52422c5848c7b0c3e30b435d84171fc219e4848868119222de4203864517263fac35c8fa7019e41a4849813f01a62fb47518b9d16961b146008af5163637d46668e3d0d9a2d945998b6096971adc75184a50bde0d9c6de8ed11c262d9435f8da716a22d2c5a78d551a7a40542774fa798f61aa47f08c91082e129435c90691ffa3e9c36281e115ea2d1c16f4fa78d52105c25286b920d23b1c63a8cef0d8d3ff658d8ed89fe742f47f98cae9e1f108c7878fbd218639446ed8ffd1b95422e8458d3f094a1aa430f86b90d7611bc20b8fa7016e13bc68186c71f7a3ad435485831f06418412490809a07076c68190610b061b127d3d08b0d761aa430f84a51f4e33bc3634b498d8a3b4427d836716913e9e61681db1f2a4182845c6a9094a310c35c84a517fe105c08e8ff49e7b3c3c79e8d5f9fb21afa5ffc4a517fd34d645f8d34985b1a9c6164dff83261afc09281951bfd30b661686b896fb35a46e54c2d985a02dc6168b7d023a357c84586bf1f4e2ca40c98f1121ba330c85a817702a543766168c9d1652064c08e908b0d7e405435d8fa7093e16046af842121ba1b343148f5b20a2134c7cb86b70d8e0df476f8fa11e66308c36281e31c2a412c15782a91bea3bec7d48e3d08ae033c7e08bf11f7d3b7e59481931abe30b47cb86b70d761b1c1be8fa7093e16048458b7d21ba1b34314905109a6047435f804d18be054c869909301aa399476f8c351aca0f4c1548d9f1b063402661c23105660cd27adcfa7211630b486e8f5b0d99437659481930d7e065c05b8f1096fb3e9c594908b0d7e2df418a86cd21ba1aea5bec421165208ac35d81931abe30b47cb86b721161afc7d383350c0204741598b7d198643743664bd397a6053a616d08b0d7e3e9c5948c2d0d9a0c5435d8d5f1652064c7d3849f185a3e8c19a84211a1e2c2c83486cd21161afc7cb90b50d6e053c8698f3e9f4708ac5944b7d8d8e127c2c08bb916f9357e84586bf1f4e127c59481930c3e0ba41788d5f1f46) (ReplayFast.packedGroup 6 0x3546338d3f08de3f3c1978cfe9f9f12947f58fa70d76319c2378d3f1fda1b1c6bf8fcf1b7a1b127e7c6bd01a61adc6168fcf1d660aa477c90389b7b034c35b837921260e7c6824aeb88de34fc30f86cd199a2bd41718aeb0d8a31ec5d98dbd03421afa633c61f1f4e0ba42528b9303261aec6bf80d30d6e0de409f909318ce2ac43668bed1cf22e3464b8e130d7e420c18a84f11aaa369a633c61f1f4e0ba4252864b18c22e4c0c986bb1afe034c35b8379027e035484986bd17da39e45c68c970d7e319c5cc8ad7181935fe3548d7f016e108c7d38193196a317c25284e91a7e053c1d28c0507ae1b1471e82911d2935fe35d8fa7032632d420b8d7e9b8b12946168fa7045637143628417219d41560248057094a30b47d3822b20aa1b1420b90ce996b12947d38cb50d9a358c691804d074a1a848208423016e0f5c63f8c44a0833e9c17484a5196a1b343508ab10d7a358c69182f120822d2408e8d3f0d7a01241d2819319961afc20b84eb1ee243225a4c0550d6e1aec7d38fed1d321b1c6ae837f17860aa45a482dca083410430f8fa705d2129465a86cd0d42192c6308ab10d7a358c6918143009a0e9417986bb082e0f5c71e8e951b6206a47748f3718b237fa6d8c6bb08de1a8427450419f4e32d4366861f05d21294691804d0d42410402a86b7074a1aec616822b04b237140f186c506ce36c40ed86c706fe181427d8b4918c636cc59d851f17722e8a65acd23009a0e942528cb508460f5c71e86a91fd63bdc74a4cb5985a348c6bd80550d6e013402483a5094a3e9c17986bb0456415412c86c503c60d9c6d88cb50d8e0dfc30284fb1692318c6d98e6d1676147c5b98bb91745348e2528fa70326348c21180b71b3a1b3435081571ad213ba6cec6a90c3e3e9c17484a50c9631847f58d23016e108c17982f10d76064c0ab8d9d1da61af45588d4f1fc31afc097812d1fc13b4e21182f11da6333477b90c309de2bac5be4d9d816e108c6864d23894a3e9c0c98d230d8a0a446ce86cd0d422ac435e81571ad2105c7159069218936767d382f3185a08ac0c986bb094a348c36281e117fa371482a8d9d025e055a6cec6a904661afc0f082f102ae367409984170d7a33348258f989a473e9c0c986bb094a0ba430f8d230d9a1a845588c931e821af42f78d8102ae1afc7328d69192e3a42691c6a91f4e064c0ab84a505d20bcc178861f0c963184691812f1b02434c6b386bd15623372691c61f1f4e0ba4252864b18c2381c2f78b931fd6064c0ab8e65185a08ac35d8d23158a3c1435e8db91cad3c1673282f305e23b4c0948ccd1ace3c12562c68d15893c16782909720c5348e17482f30c3e1ac469186c51b8a36143668ab10d7a360435f841718b1361682a82370466055c6ce812f082e1af46c286be9caf1afc64b84c51d4e0fec20083e9183241a472b8fed0d8d348e3588d229b47368c35c4fa79f4e063c0c486bf18a61b343548417094a350a629cfa7031e1aec0c486bf0d52314c20b8bff094a429c2c18d4f1a7e1ae436286bd15fe3e5a629cc531b323e9c0c786bb03121afc3548cd9082e2ffc25290a71a9e34fc70a86b90d7a0b7c58d8b0b1aba0b146384cd998a636646168cd91f4e063c4b08189126e241c61388c90d761afc7118be71222377c71386a9152628bc35c88a7082e2ffc25290a71a9e350c69f846b08da13bc53586bd123236b42648cd703b607847768ddd0d8e2704362899d1cb638cc30290430bde17ac45f8e251baa386c4878e1f1c42338c7b98dab1fb641ac63f881b16660f645aa8ced17462acc60e901b137230944c88cdb1136268c45589b51d1e36d46f18ce9203a33ac4c78dd91466268461b8bce96ab186c2d98ca29b571aec0ed86c70c0a078436281e30d521adc73a837d06ce13ec6d98e291cda148c6d58b551d02318a629cfa7031e1aec0c486bf0d52258446486f7152630b45178c53084602c46a7881b0d72229c35e891917fe12948538c291a7e350c2778e0b210240bc3638605208638c2817c6bd20b63d5c6ae902f1b9d42067d3818f03121afc3548c53094a108c2778e0b0d76350c124824d03b62b8c78286c705b218148409091061d314e7d3818f0d76062435f86a912c2232437b8a93185a28bc6298edd1582410c20b8bff094a429c6a78d4309de34fc35c88a70d7a24646aa8e0b2022206c718ce311752385416f8b0b206538c67768dad1a7e129466c86a9120e2a1c3228cab0c3e186c7bd8e311f2f2bd41488f971f1538c649b86bf1c462f9c4888ddd1c66389472d88bf1baa243c70f8e2119c6265c6768c1d184a226c4558e8f19d2264c4d48c271bbe389c7188c3b17460dfc2dc8c19072a104a808cc2d1f364042705cc612002191a560c6c71dba3e9c0c786a903121afc35d86f7082e2ffc2528d4f1a1a34fc35c86bd1eae3dd482d8dcf1aba2b047bd4edd98a63e9c0c786a903121afc0f181e103b61b143639043082e2ffc2528edd1a9e34fc6a184ef0d6e1af46aa8e0b2102408c7348b3320ae3fa2840cfa7031e1aec35481890d7e105c6a786bd03c63b7435b8fdb094a13bc0ed86c703c21b1437b86450c8e187c826809b06fe16e46d48e5d210213f48224e0b9fb61ae469f86bb03b61b1c35481e10d8a078c8358e0b1b6e417c8288c0720ba31840ae8ca704863f9a6d6cdad1879)) (q (ReplayFast.packedGroup 6 0x3352780cbd309461aa435c8f011a7e047465d4f019e022f4c2518c0517ba380c0588f911806366435d8cfb0d8a0e847f686c720d62b2a701cf010d522f4c251861d17ba08ac60283a10d76380c8668423016e02a405a8c431dee430c6ac86b9211612147af8e651bd60ca415482af21aa1b140f0829115ea303c83a84c5203234c436686bf1c323ac40458eeb059e368a607c2af05520ca435c86bd181e2bfa86ace651f06122486a4deb9d660cd43628deb21a9422e35c86a90946187484984370d6e422c63f86c505223a5263fc58307ae417c63f50cd97a61aa425186b9219a105c83450cd97a630145ee8f011f221ae42518c031b32433436281e11d660b7c15482af191143365e98f010742128c8668bdd180a3e446018d991fda1b1c35d837f0d7234140698c00a19b1aec5ee8f0117a6128c7c88c031b320e84849843718021ada6d0cda10d71380e0c98bdc9e031aa45e984a11e02105c83486b89e0330145e986bb18ba3c045ee83a105d208ac7f686c71c061ae48668c13090a39947c78acb0d8a08140f08c8f1b123e34635830f084635641948c6120ea2bfc35e4c138c3a2f4a866c6b91c062f746028bd30d7631747f686c71e020e84174822b0d9a43342428e651f1e2b2c362820518260c3a7c7c05501a60562866c61d17a5380e0c98bdc9e032f4c2508bd30d761ae47808e03082e41a2600c6b9082e422c74a4f018d723c0469f811d19753c065e983a10d7610dc35b90930d72105c8458e5497bb2f4c5ee8d990d720a3c14886c50c3a128c35485830c892f763548bdd01622f4c35d861d1e02300436290cd1f1e421c36350cd97a618745ee80b10d763c0460086c517a6128c35c8c05082e020c84390690d8e3a540ed8c7501aa4332843cbd309461ae41d08417159641a48354b559d62082c6014bdd980a2f4c250861d0d522f7435c86bb082e3c048348b55210e32448618d59098a134c35f86cd03123ed416f82dd1bc22c6c1628e0f1d2d3ed65e983a11f6a3c040ed82490d8e3f546274de18d7e3fc416f82dd1bc22c6c1628b0b159a2e92648cbd307423ed47808f8f19221b1c627cc4f20c92d563548bd30942301435c86bb082e41a430e8f0117ba0e845aa90c31ab22cf484981490282034c72584851cea1b1c16f8fbd190e376c2558da6967b310c78086b917a60e8474a8c7f211631241f086b70af615c47ea8437049212147f88b3d20ce2e8a5aac6b917a60e847c78c9104aa1b1c62481e11d2a1b140698aca97bb1aa45e984a10742301475886b90d76105c8348c491d2a424c0698e7505be2f7416e508797a60e8471e8c4907c215ec7ea8c911af209248435065a0ca2d545d15019a032192a845cc490046422a609cc6b18263e32701c6b9212610dc7018e5495971adc21b837d1a09301660286ba9fe7376c6d44b838d8e168c5c186849bc3376c18a8680980b2f4c250846f0d5a310c35c8c050d5a11bc6f0811d1fe53016356846f195d3786237818f17fd35ee1ee873907c13e0620d85d495c740045714d73891a0f72628c67918a21a125c1cb831ae5314662883349a1b11d46868f80963b16ec19886789a1b18c423a8ba298cf195c62a4fa78c3e376c7de90910d8e30b60ed8ff097671ab485c4b4b98ea3a7455a4ffd85d631d47fe8fc89fbb345c7ee8d7495ff1ae415482af1aaa38dc57f905517e22d2c5d94bd397a630b47d3822b0326319c69f8fd51a1a1aec23786b9163a108c05b85830e8a1b1457a8eb316360ce415786cd0d4241d427786bd09963afc71b4b1d97a63e447d34d0d97a63e9c63381931a1a1aa435d86b9163a108c05b85830e8a1b142778af51af61b3483a8d430d7a1afc75f8d569af730b47d3822b17a63f5458e82490b061b1463381931a1a0cd435d86b908de0aa41578d3f1af63784067814e963b3e9c7c88bd29a1b3e9c5e98c2d04563f546338d0d0b061b1412486b905221aec1978e149a1b2f4c7c88fa698cf2f4c63387450d52310a6bfc6a11915319e5e98f911f4d2f4e35c86a917a602c425280b70846319c6bf80d501a61aec7d3819318863bdc8618d0d163a0e9460283d70d8a38f457a8eb30522335258ec42316392f4e35d8bd31a7e11bc2528acb009a0e946338d7f01a61adc06780d521261aec6168fa70456064c73a825917fa306c5de8af3066a330c1548faf0d8e0a141bf8bb905be2c4c6468b171c7a0f6c6bb8f1895972b2c3668c671f4e064c0a98d691cca129435d8bd308de34fc6bf80d30d6e033c06a9093185a08ac73a8259207a374c35e862920a23fb416f86c71e2a2ee46af503da07a1b3435f90a10cae38b42018c190c361a125e9cacb0d9a319c6bf80d30d6e424c35d8fa717a6371435b8c2d1f4e08ac0c98d131cea1b1c5fe8eb91cc52f4e0c9815317a635a464e8ab6959735fc06780d50d763e9c5658d3f08de41546bf80d3212639d435d5055999a32dc1548dce959735fc06780d50d76319c5658ccd01a61adc8498fa7032641545e98c7b1cea32da565c0d30d6e3e9c0c9860115962f4a633c6a918ce129405b84231afe3e9c174861f019e035435d8feb1726192c6308c45218613bc5758ab11bd6372a575c0d30d6e3e9c2378d3f1fda1b1c1be813f05e6033c06a909303261af46068aeb1aba132c5ea8e08988b02dc6224c678d523e9c35d8d7f019e) (q (ReplayFast.packedGroup 6 0x305c7708d5d064639647738f9d15762b0c7618e4100d92c9630f82e91e0233bc3638bb303b61ae414782eb05da41e467386cd082e36e42768be118f60b9430186bf164a3cac6a38c0d1d8631841818cbd1a5e376c6108d6d0b8e3f7265ec6c7197a2aec5748ba1043a2bdc12e8d6b0b623d3a5f0c6bf0c3e33bc36381db21222c745fc8be11b4e34bc86186b69767187c1748cef0d8e1ae467386cd082e41e417682eb08de2ecc6a486011b7213b46ed86570b7616c46aa8d691b4e34bc35f81db17c21adc861cd550d7a2cac7708d5d15d23034181825c96571b1c1558b2b1ad530b6174861f1859339e35c82e9082e339c6dc861f051e30b436381db2186385435d50c38c3e0ba483c8c2d0d8e076c35c828f082e339c6dc8d3f18f6402c35d846f1eea3a641868d4f093a3dac8618de0a0ff126c83f4ce78d761ae430f82e919de1b1c67386bd05ee105c17590b909da34fc2378ba9205e0d0c63a50b999de1b1c3458f17217241d2817cd3f08de076c8174ce78d7a105c17482eb0c3e339c6aa84ed1a7e1ae461686c703b61aec657846f1eea3352616ccef0d753ef669f8fbd0d021b1c30a8c2c99cf0bac17686bd05ee40346738b0501c21ae2582c2eb05ee0ba430f8dcb1bb642447de86c703b62ffc63d8d3f0c2a2c12806c127201939ee3628e7b1cee06e47e98d1ca0f30ba430f90790d8e1aec3548cee9e130dec7844bc7978e10325accb5916ba0e547e65027a04e1af477686b8a0f31aec83c8ba9180a34fc35c8147215a38f40ed8ff11e022d0c68c820b213e020435b8f6b200d346624d84171a32407c1f08eb1073e1adc2c18efe9a330ba478084170c3e0edc68c83d11ff216dc6fc4ff99d6219ec204840f1ff23c1a68cc49b082e0f5c1d18d790b4e1aa480550798d522d0c20b8db9030a1afc2629078980b1aec23786ad1686105c83c849b098a40a42744b4396861b3435e82f70276301468c906d034e35541758ab7195e1aea55bcab70d5a3132602cb430d9a1af4836814702c633543548c04a0db2d0c36686bd05ee04ec1758c0d20da1aec657c46f189b41d435c506d96861af40a3906d035e06b435d902b0d521b3417b82e905d6187c8488679189a076c7b58309057a3682836d06d0d5a1294657506d82762d0c36686bd05ee303417586b920eb3d5c6ae4b4397521a745a1841718ce1afc0c2907505d2187c34e8b430cf216e436381db18ce1afc35d8185028e1af45ff8b9785d634fc70a8e1105562e5a5a1cb4320da132c35f818517fd2d0e5a186c715f63a5e63d8d3f175239825a1c6050d7541b634e86bb1dde1afc0c28ab69ddf1a748158eee95f70ba434e861f15f6195c85c86ba95f71afc0c286bb08de2ffa633c69d18cd2c965928afb1749304635d860506fe3a82846c6ad21193f7617486cd0d3a0bb4175861f176619fc62a85bb0b6e31ec301825d1fba0b926fac6ad1a923dac21181af09d136e6276874909d1339e67386bc99ab34fc5d48e989c7f105c7d5840e994b2ea41874e858d7a016c35e8ba51aba3a1262ec6b915fa0a2c5834ef99df236fa742c139198d30166aa819b156d36be71e83e09dc33b846a38dae9e032f4c2508f00a18f1af415882ab218e2e92694c6b701b234a2855cbd309423c0273acbd309423c067808e751a7e1ae408e90aa9ceb39d46028bd31e021ae47428c5d20d61adc6528c750d76187471f8cd50d5e16046dc900f0d9a0af46fa8fd3182231ec159906d06f22d0a608cc0503b60b7271fcca519aa2f4c73a861d18ba3c043578c0521261aec02684370d721adc7428e3f007200843628e6f18223a5c64581bf15a231f2652cbd31cea187466a8f010d5e1b1c35d8ca5158e064c7648ddb0c0a16bc62e8c050d723a147dd8f69055e0aa483586b71d2a34046b78f0d06fa2e0c7078d5d1b3e39747518d0d178214142428d3d1c26325c6aa8c489ed3301473a8bd31e021ae474282dd05c61aec62e86c70c0a16bc7dd861d19aa16047b4906e958f3c045e98e750d76317435c8e85204933565e9861d1e021abc66a8ac718f60acc5fc4ac79cea30145e98f010d723a1466a81db05b933565e98c5d0d7a1ae473a8f011d0a1aec30e8cd50d5e1b1c2d78605194a3eec0c68e951a021ae40768ac71f5e2f4c30e8bd3029a08ac6284cd58d7a2f4c73a861d18ba3c043578c050d7e1ae47428cd51fda1afc35d86bd0d7231745e98c051e0239d474290250d5e187466a8c7520d61adc1d086b90c3a1abc2428d2108f63b8c67c8b931e861a04572865b0d9a3b445d382bd058a1b145df8e0f1c6d335635c86bb0d8e16bc7648605194a195c7dd86cd1d2a34045868ac701da3ebc7b482e2a04b409435c4e759e021ae473a8d3f023a42aa73acc5d1cea3c0466a8c7b0d5e342c1598bf89a1731ec35d86b9051e1abc3638ca50b5e0cbc7dd8e951a162b1c7d78b1904160c3a66ac6b91e02335469f811d215533566028c5d0d761ae41478f0119aa1adc73086b920e23acc3624cd58d720a3c8354e758c3a2f4a624c1411b4d2d0e35b839d090a2d0c73b4c5d9e0210843578c5d20d21ae262ec6bb1e0210845e983a1180a31742c08cf91b321ae46248e952126034c73a8b0c98bb3c042108bd30742301462e85810d720f5c6248e5520462c340f086c49dff1b1401181b71dfd2c3616e82df161a) (ReplayFast.packedGroup 6 0x2d9c35c86b701a605445f283a5009e016420b84ef07ba355485450498c521af430e86190c36189c3128f470c3e41245f28bfea0931ae478090491e961adc33890069e8f1afc2658c970cae3d1a5b3c6190c4a3c0430d86270c521af431b863506f22d9c2d38f3b1fae2e9c5e186b91a7e105c7fb83e31c7a3be27ebcb671e0216e436381db0c36189c2d38ba31e761ae469f86370c6a0de42198351082e3fdc1f183dd06ce1b1414882071fae39ea5b3cf01200d350e3668d431baf3d345e985c10b7e375c5b386b708b242b40698c4102a1350e7a685810d9a1a846a1863709ba326474d86bf17e242347444d4388de34fc5e98f4d0d9a3e040f18f0309de350c6f28d551ad2134c35f8bb102a2321c85680d50d6e2fc46928eab200635d47f88c6120593aae26986bd0d7e35542378d3f1bb61a1c7559051011e024c5868d8d004e316a608c4f509d230442589028a15b3d340698e88a133426435d4c478c3616dc33c509b82a21c3c0ab4f398d6e10cc79c4bc7837a01447374c119e9a3d2c0a7504f8d76413c3028e8918221afa74fc4a5197533de12e86fd04b1371e6e38cf70c8d2b6e0ed8ada9ca339447f7cfef1d3d35ce6b986469e433c845e34bd796b615c45eb4cd1872a334256cc64715b2407a75bceb7203d39461d18e9e9e3b3c0420b8ef51fdf0e547f74b658d761ae45b28417094a41e478e86a91ca20e941ca839f07420e8c7d581510d6e3a240d681a71cca426c35f86c5188e40ac23790ad08d611b466a8ba909c63eb471e8b8f159e2e245d18d791a960f2c22390c71da22f12728cf1d094a105c35c8b651ca242c471e858307ad42c65b290b11e39394635c8f01082e1b1410282951e0e10242088b5f1c7a42c278ec6a91e393fbe60c8fee9e3b41e45b28f1d074a0e8474486bf02a23eac252841709d213bc7288d3f08de2ea46b490010d7a1b346528e111ab641340ff86c71ace1814571832b1fe53c762528f01082e1ae45b28f1d09d242b45d48e3d07c20f5c7588b690af6160c7838ff69e3b12945b286b91e3a13845ff4f1d882e13cc27790ad1c7a190c1eb4d4b8d7234fc84d86c51c7a41e45b283a502a239941d183950d7e105c25284e30322069c7d68ea717462e3c6a583ff1a9a0f2c5f78679218e18fc78e86c6988f0e9435c8b65082e129483c84f509d23e646aa9001099606440d786bd0d9a0a3c826830f205630446238c4b0d8e376c1198aef03b6400c12c4c478d9a1ae46238d6703fe0a3c1874e899d12053a608cc11095e36a27efc4cb0d3a13d25e2cbc50d8d2d965b286b896bf0ffc1f083d716be3f7a5b2cb6501a61adc8498bec96cb034c35b84a51e02105c84986bb1e160de41cf841116ca0d9c3628295204634fc834866f1e952d961f083d716ca3f7e5b48fdea047034c35b902306d21b140f08b0c97db1aec1bc8beca11b035435c4de9831606446f44bed8d7611bc3008bec9cc308741108df79bee2e8409981509aaf062c6ab4d5b8d723a6474e8fff1ab5431e8638e60a0f31aa483c4fdb97523852673c5b7074610225ebc41709362f5a83cd079051e1ae27f0cb87081940366b486cd201a1af42628fe0a0f341e4673839f1fb61ada673d079027e339c8468bb3036230b436381db1fe2402c2d385b71cc20aac63a84a5017606ac20b82ed05d61ae458790a31b5d41e6673908d176606c461686c703b63fc480585a70b6e39841558c75094a02ec20b907905d63b6435c8b0f1b4238f46d24ed985d60e941d08ed89767339c846907917660c247e585bb0b6e16c42dc85a71b121b1c362820b1d62076c58e81b31fe2408c62a8af120fe1af258ecce7023a1ae27e5cbb30612339c84682e90c3e19e461686c71f96047435c4fcb98f639825d9c2e9211a2ecc30f867918f6339c61686c71f961ae25d9c5bb0b6216e472686c6a11b105c8464d2d817606ca846d08d094a34b435d508d8c3e0ba484686c719ce41e41758d5509be2ecc8488b1d0d723db41818eb1041608143628f590d6e40e45718c470d7e134c6b48c0b0d7a369c0ed8b2b1ab940e66738d5520f2091408e81b29edb339c1748bb3201616c430f8b1d211a1b1c7b680bb1c993db635c8ce705d22ecc80585b10b4e16dc30f8b1d2122137c271908d0d8e41e41768f6d0d8a40e484e8f3703b6097279bcd551ace1b342698d6909963cdc6e48d2ea13b2ed46a58f5907ae407c35b83a5074235e4069815702521af281ccce71c7a0d9c35b80d321613db678085b71eda06c484d86b7207242747a586baa0730e7c81c83e116d23fdc1bc86ba9767180435d4ce78d761ae467386cd082e41e41748f0105da0bac30f8cef0d8e2ecc0ed828f18ce1afc7fe8db91aaa13b42778d3f1d2e31d47d38e9d201632342db8b972126034c0678e0f01ee2d2c35b8f271782126c1bc86bd19ea3a8c0cf8aaf1eba30ac70980290d8a0e7c6c94f5d9eba0e7c2084b97972e126c35e4ffd97661ae4147861f05d233bc3638ce70d9a105c83c8143028a04fc6b484ed1a7e3ff2633c61f05d2195c6338fbd1ddd36e65d986b9051e187c1748cef0d8e339c366841720f20bac6dc8d3f18ea3e9c6d38f2b19aa3afc643849d09dd36e635f8bb30d72187c1748cef0d8e0a3c0ed8ce70d9a105c83c82ed05d636e427686bd17c231ec1728b251b4e2be47578ddb1642)))) (q (q (ReplayFast.packedGroup 6 0x2f7e35c8bdf0d793f6e67380b10d6e0de420b86cd1fb62d745ab86271d7a10241cf86b69d7b105c23786b919ce02ec36690730d7a076c69f85bb19ee3af464c86bf21a2385463a8b0d05620aac03a8d5d1b422ad467a50d197d636645d490510c9e13748684fdb8d6e0e7c20b846f19ce02ec36690730162076c69f8ea71fb61b12796c5bb19ed41ce24e90729fb7105c35b8379081210445bd86b919ce2fac69f86bd1fb60ac41558d5d0b6e3cb45d186bf167e3504849843719aa2c1c6d0807900ea36647448cf50c3e42127edcbeb1fb638546cc8b630946300a5b1ce151b323f6c36686b919ce2fac5b18d5509ba35a43238feb18c23c948164b638d7211bc70a828b1b3232dc7ed86bd082e1adc1bc840908222dec36684ef16c618dc3128e9d0b6e105c204841116f61adc6738ef517461afc59f81251a82424c714909b178601e45834e9d8d6e0de42db8f3917463a743404b63882e10242088b7b0d9a1adc5f5864f16c62e8c59f8d410876345c3328d8a9d4f1ae4015829103c22c327f0cf3b06f2169c7f0867e95a330e43664ec58d6e0de46a0840908222cfc5bd8c8297d72fac2c186c497d711bc0f086b919ce00ac1488d3f1619339e67384a517d6160c7624beb8d722fac568839f0d6e034c1d28ce703b61b1c75385b920a93a9e67381db0d8e16e47808ce703b61b1c1bf8ad10746105c75386bd024a1afc7f78b5b072a40145b286b91a7e0e7c35b80d316621b140f186a90c0a397427c8fb719da36fc71e8b8f16e23b2c5ba8d99192e192c74c8c410c3e03b40af815b199e2bf45d24dbf8d7234fc74a8cdf1b7e36640af815b1f4a2bf2676cb5b0d722b441cf86b701a60e8c1ca8ce703c6105c69f867d19da2dfc5b790511aa53a9e35c8beb15a20e7c35b80d3074a339c0ed86c71d4e41547328d78a0ab1aa482a4d799e02105c67381db0d8e0dfc753840d0d7234fc568839f0d6e034c59886c51af22e143028d969af31ae4568839f0d6e034c1d18395082e34fc6688d790c622e3c76d4ea799ce076c2dc86c69db73a5466f905102c2138476d4beb87422b466738f01082e42fc0ed86c699cf339c78084170d7211bc69f84a515a22fac1ee83d71c7a2c346cc8ba905221b147ac86b71d4e034c30f8cdf1762393c22f86a91636187430d8c9f159e055435e8d73215e3eb42774ea79a7e11bc20b8f01094a2b4435c8beb07ae38f458686a920bd2fae35c8eb10b061b141488b0d1e0e38f420484110b4e2faa5d8c4a516ea1aa48284ad18d720e941d0839f072a0e8c35b80d315a2426c8028ce708de0acc35c8d3f1fb630e45d886cca00b39947808417200a04b40938b5b0d7e1af42628c191d4e332422c8b7908192b4635c83a108de34fc1cf86b701a62cc43628583074a129467384170d522c6c79185a715a2361c74c8feb1d1205447bd86bf1cca1af42628dec9b0f361c56786790c3e0542568ccf315a2337a791c6b907420e7c35b80d307460e541d284a519a240140a8861f20f23fac3258f231d292c6e35486b908de34fc61c86cd163641447a3905e96371ae42378d3f18ea3a6470a8b1b162e2c2c5d24c399872416c6e74ce78d8e16e478086c706fe105c35c8d3f200e103435b80d316621b146738b850c0a365a673c6c71e021ae420b8ce706fe103484790070d6e034c5b2840907460e9459a8cd115a61aa482a900519da2ec47ff86cc99db1b1c780837f211e105c20483a50d72401c35b80d320aa2894453884510360e8c6768c1d17b62f642378d3f16621b14668901b081a2d945c08a2f0b062a1c4ce8907184e2cd44e0846b08da2a4c65186050c3e18646d48d711d12357c5cd86bf126e1b346d690271c463dbc6a68bf3195634d445f8ef118662444684890f1bbe379c71c88c9186230bc719890b1c8e370c71d8e351c8633945e58bc9179a3914724891917de18c4745505582a2426c30f8ca2a00b12947328127025a1af48028eda95a734fc35b8b310d8a160c25284170d7231bc5b68b8f1d2a1aa48284b818d723c041bf90070d6e034c69f8b310d8a160c252841708120e8c2068b350d663cc46378b8119a22e3c5b68ad299cf339c3634fff8d7211bc69f8fff20a9339e1bf86b908de34fc5b28ce71a360e941d0839f07462ec435b86cd01a63ffc82a8b0321362b3c0968cb90d7e38f45eb8f1c9a3711bc2528f0106fe105c35c8d3f1a3610242da8b5f1c7a2c3414886c50b0635ec7fb8b750d524142586cb0d1d292ec625284170d422ec435c8d3f074a0e841cf86b701a62cc47b386c50c3e0bc42c18d7f20c2417c35e82a91b41339e2528f0106fe105c35c846b08da34fc67886a9217e18142dc8ce719de0e941cf83951b52103430f86b7170e034c5988ba31d121b142b886bf0a6634541b18eb696071ae40678b03094a3c0420b846b08da34fc35e8da11c6e36fc07081271b321b1471e8cc70b0614cc80f8b3320ae0efc1e283d719423c846684fff9ffe1ae2809c1e303b6404c6424add95b63d5c7ba903515ba2b846fb8dce9fff0a2c1578e14a07718942f586509e731adc3298e290caa0de433685b70cd22e8c73e8f3920753a7679c8f4296970c3c63a8b4b1d3a3ffc63b8e4d16262e945738e609f933f247268c7b19013d1e30e861b0c32187c3548c610c6a189c31286290c6e1af47a381252092) (q (ReplayFast.packedGroup 6 0x61c05d8f10a0f33d5c35484e897ff355471f828f17fe047483c820b1a5a0c3c80081850d7d2ffe7ab8bfe9c7f3c047ab8e3f20d23d2c06986b70cee401a834cf57094a105c35484f51aaa41a465d8d731c7e3ac41d283a1073e06440ab814f0d6e331417882f3201a31847c18b310d893ac625284170d5241a46b98eb107ae427c5b286449d633c0420b84a50d5241a475885830d8a0a44783840908222dec6fd4d738d5218747ab84a51e02105c65d861f1c7e06447d58d731d62160c36282911e0e19d42044d738c3e3c0471f84a51eae32ec0c88fab082e41a427a83dd07ae427c5b286471ae62dd435e8d570d7e19d45974e3f9c7e18747ab8bff0c3e1aa42528f01217a105c8158f4b16721b1c7ac85a7170e19f259cd0bf074a413a7accf01094a105c7ab8bff023a38fc30e902b1e9637ec36285831eb21adc59c8b650c36187c35490bd03b635ec1d28cd11e463eac7448151177606bc35f8d691f321b3435e8c39206a41342f88ba115b2191c0de8e3d0c5a39bc5f48b909af7076c78084a5082e3d5c5ff811d1c7e18748158f4b1bf61b142c18f590d6e2d9430d861f0d5242f46aa90bf1af60f5c8578e3d213e1af474a8c070c8e2f9407080ed051631847a38b750d7e2e946e58fe305562c9a71fcb651eae3c042528bff0d52047467786c720563d2c71f85a70d02076c85e84171bf61b142c18ec71f061914343909f0d9a0f5c7918c389bf70a445988e950d6e38f41cf83791bf538fe815867896731aa47ab8bff16a63c0420b85b11e161adc3548f5717fe034c59c8b872056400a5c3c61f1e02198c5c38fad1c7d2ce630e8b651e02105c2d88f0b0d6e034c7ab8bff0c36187c2c0811d0d52129485e8b3918e617547538f310cc61b345fa8d690d7e06140aa4c7398e62db484f864696733c0420b84a519a22e8c1ee8b391ccd427e71e8d991d2931ce1eb8c7307b13cc678084170b623c2c35b80d31eae2ffc30d8581023a1aa425281e30b922cc43628f310a7e1b1c61c8f2307ae42bc71e909e9d4f40ac8014f578d5211bc7ab81db1d4e1af471786b919ce3f6c20b8d3f0b623d3464f8e151fe20b7c7f68b0b0556394c5fc8da11ef63dd46a14c9f882e38bc5e98fdb0b62327c35b8379166a3f942378f5703b63a9c35e86b917d634fc6cc8ba9176e033c7ba8c6d0d9a13745a58646976f2ea46cc841717a616c41bc8b351fca339c7a686b917d611bc69f8bb7163613746364bb797a62edc0938f7b2136187c729864f1fc218b47a14c6d85160a141d78c39174a1b341558c6d196e2fc474d8d510c4e195479d4c9f99ce3d5c0ed8ea70d7a1ae45f58d3f0042034c64f84a516353a9e2378ce71a7e3a9c362846f082e1ae46738e2f093a3f6c5f58d3f1eae076c83986cd1eea30e474c8feb1e06353c35f8e890b623d32781c46f0d72339c24e8beb1eae076c69f90730d9a3dd461c8e991fd602ec78182b3044a064419a8cb706763c42781cce701763f6c781846f0d7212745f58f5703b634fc83986cd1eea30e474c8ba91ef2417c6cc8bb70b6240ac30c8f810cfa2e9c11f8ddb1e52371a74cc46f03b638bc6738fdb082e34fc7f68ff11d32394c56785b11e9a0542839c46f0d72339c717849d1fb62fac20b8d3f20e618a478190511b0e3fb45a985b11bae3e027abc6c71eae341a717cf0119ce128c7ed8beb082e34fc2d8861d1c5e417c83586b6a13f327c35e4fdb97d6339c69f8fdb213e41ac6cc8cdf0946300a66fc46f1fb63d5c36381db19ce1ae401080d319be34fc835804f2026394430f863702a22d2c5678ad09ca33f6c69f8ce720d62fac252905e9eaf339c35c802101a6337c69f906b1b32427c0278beb082e3d5c8098e5118c2430431386bd193e30a4677909b02b63172614c6cd18c21ae41458637185216e43028dcb18ba4292728c37f19ce34fc8358beb082e3944252905e9ca32f4c35c80d3009e187c7448e510d7d404e5f584a520a13f6e7ed8d078d6e0e7c6838bd30d8e105c85f4d078d8e1adc69f846f19ce1ae475386c51a0e3d5c8098b0c9eaf128c5f58d991752300a7edc6b706f234fc2378ce71d4e1b145f58fdb1eae1b3462384a3086e0eb45a88b4b20a12d460ed86b71fda3fc45a88c570c3a194c81d8e7d174d311e35b8fdb188e1af47ab86cd08de076c1bc8d3f19ce3a9c362841717a631d43128627094a2d2c7f68ff11e8e3ef47f08f390cf12d2e5f58f4720bd31d6252846f03b634fc67386b91d4e1b145f5841720a2361c70a8c751fe22d2c15882ab1d823e0c6ae8da10c32424c707909916261afc78b8ecf09dd311e7ab86cd08de076c69f8ce70d723a9c3628beb082e127483984d30c5241446c38fed1c2a31d47f88c4721560ac46e08b4b201e191c30c8d171a56347c7df86650ca61afc6928ed11d9e31bc5a64b4b84162d2a6e0cdc10d713d5e23781db0d72339c5f58d3f1eea30e47ab905b15b62c045da8e85008e12745ef8fed1fe22c3474c8c471cea361c56e8dc19b8218741058fc89b0f187c83c864a9ceb105c35c846f0c6239d45d185a71c5e361a5efc46f1a7e1ae482d8beb19ce36645d48feb18062b727edc46f03b61ae46738beb082e34fc05d8fdb1eea30e47ab905b17be127484486bf16ba417c7f5861d1d12014c0238f4d1ace3cb25aecce708de076c69f80811619) (ReplayFast.packedGroup 5 0x34fc70e86b91c7e1aea5b2c4a51a7e1ae45b29079073e1adc01080d31ca941e635c84a5082e41e435d4e5f894a0e8420b86b920f21aea69fcd3f1cbe32ea784c6bb1c7e2f4e35d875917fe40ac3ac861d17a61aec5ff8f090d8e187c6cd80bb1d3e3d3478586b701a6008477990ad02a233cc6f486bf157e2fd456d86cc9d3f1d6430e86bb17fe02ec74f8d9b1e121b1c30c861b0c3e19947b58b410d7e2ffc05d8f571f323c040ed8f4b0d7a40d48264f6b8d761b1c7ab8f6aa09b01fc8268cb09ed702ec36685bb0d763d2c0ed8f6b173a01fc74486bf09962e5274fc7591a7e047474f4d9b8d763c24363861d17a6186c3ac861f0b62366c7a686b701a6008477990ad02a233cc6f486bf15aa2fd43668c1f03b630e260fcc1f17a62d645d18d9b0d6e0084069858120062fa47c98e6f0d8a070429f85f11cfe2dac2ea500397a6102420683d5200530e661c8d3f023a3c425cecdef173a33da6f4c61d17a61aec33a8f4d0ce63c24363861b0eb2187c0c8818b06661afc7ab8de91a9e13a42768f4b0d9a1af431e86411aaa131c7bd904d183210346928be91a521adc0108ccd178e359c7544c198d9a1aec7a586c7183212b45dd8ea11c2e2fa41ba8d291f261adc36280211a9a33345e38e6b1d522e840f18aec9e1318745e985b90eb2187c78486b701a61aec85f8fab074a1aec5ff8f570322413c85e4d2997d20de435b804f004234a2733c1b31cbf047435c4f018b723dac0ed86c697ff3d5c5ff4f99893a3e62788c4a5084213a27a9cf530d712d060c28b40978f2f1c35b4f999eae3e6285ec4a521792ffe2528cbaa0f33d5c83c86a909e941e671f8d5520f22ffc0c880bb1e212ffe5ff8e3f20f23c0427290bf0d8e397c733902b200716c47ab90031ca6304272fc4e5023a38fc6aa8f571cbe076c0d981850d7e3f7c26286cd0d7a2b6c5da80471f362f4402d80e11f3e30e436286010be23eb46418e0a97ff355471f907909ca04745ff8f571a5a33c430e86c7212606cc76281db1bea3acc63d8c811eee37bc35b8b55004236645864eb385ba3acc6cc86c50b06300a6facf571bea34dc6594ec58c3a2d4a849c0bb1c7d34b66aa8e3f20f234b426586bf030e02ec7884d2d9aaa38fc83c811d09ca34b435f84c50d7a3c047ab90931d8a317474a8f550d6e0de420884a90c3a121262ed02b1e953b166aa8e3f20f22ffc08e84e51a5a1afc26286bd21263664142828b1d8a317407c8afd18c2302257ecafd1be63032762c2910d8a366471f8f0117fe3d547628c0298bb36643668c5d0c3a34e2849c6cd212610dc81286b71b32008462e861d1a7134b66aa8e3f20f2))) (q (ReplayFast.packedGroup 2 0x397c35d8f5717fe40ac7a58e1d094a34fc5b2841703223c243228d99213e3a54789814f0d76105c2528f5709ea397c35c8d3f1c3a2ffc0c8902b1e9635547338ee51ad23fac6c382f1028642446308f531b953b960aa81571dca381c1d2909f07ad387635d8f5717fe1ae470e902b1e9538762c186c5094a) (q (ReplayFast.packedGroup 1 0x105c35c86bb1cbe2f4c71f4e5f9cbe1ae435d8f5717fe40ac7a58e1d094a34fc5b28b5319de19e432286c70b7636640ed8e951c7e020c6f74e5f8d72) (ReplayFast.packedGroup 0 0xd52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000002100001002200000100020002000000000120100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000002100001002200000100020002000000000120100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000002100001002200000100020002000000000120100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 56, 97, 113, 128, 153, 157, 168, 188, 193, 249, 253] 0x2200000000000002100001002200000100020002000000000120100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

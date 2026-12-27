import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da394668c5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121892)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1101d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x10f18d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10d613266)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4d62234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x107607262)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c728a9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f80e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe0dba24c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c4f89b)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x111e1c436)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd0d9a244)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x103e003fe)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf8dea25a)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12689c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb8d6a236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf0dda256)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239464869)) (.fork (leaf 0x102a03) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x120810)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf63ea)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13625449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x114e22442)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe7dc8250)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043c861) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xced96242)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x102dfe3fa)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12d8aa)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1101ef)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615266)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17627c4d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10960b414)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f82e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x101147) (leaf 0xe2dbe24e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2043e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd259d338)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x106a0b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f2fc)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d18f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10c145) (leaf 0xdfdb824c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2c45782f) (leaf 0x63e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x20230440841)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xcad8e240)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1322240c809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd212422809) (leaf 0x128820)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x1368bc)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f871) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1025fd3f8)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d42a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc70881)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x10de14266)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x108e0a264)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e638c59873)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12789e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da394568a5)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11361f26a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39853) (leaf 0x138840))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0x103145) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c45788f) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x10ea1b)) (.fork (leaf 0x17a2744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd8daa248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f73ec)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0xf61dc39833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x129822)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x122814)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1dc39867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf7de825a)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161ef)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f44087d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b8a6)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfe5f525e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639471863)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11a804)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106605262)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4581300)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x72064)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11218f) (leaf 0x145683504))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe05b924c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11161b434)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x12589a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2944682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12266)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcbd9031e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19222424809)) (.fork (leaf 0x1131a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x11762726c)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61d439853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcd593242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1025fd260)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2444788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10d613424)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd4da2246)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1328b4)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe0dba372)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13583a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb155b2b4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd159b244)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x131832)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11e88c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4778b1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10813f) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239454869)) (.fork (leaf 0x104a07) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x120890)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f725e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc037e)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61dc39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc838e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x20220438861) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcf597242)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x85)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf75e725a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c264)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12f8ae)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x104147) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb355f2bc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762744d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc3d802fe)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6b056)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3d479873)) (.fork (leaf 0x11018f) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb836e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x17a2ec4e89b)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11161b268)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14585a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1288a0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x116e2626c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043e879) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xce595242)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc60881)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10de14426)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x112a23)) (.fork (leaf 0x1b627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10960b264)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x104139) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x113e2026a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb255d2b8)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd1d9c336)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x152874))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc357f23c)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x105145) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744681d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2ac5288d) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12222408809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xffdf825e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13683c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac738e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x122894)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e00260)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x87)) (.fork (leaf 0x16a2b4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf85e925a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf05d9256)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x10a60d264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfedf625e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1622bc568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb4561234)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x123896)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc4d82302)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x73066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11518f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe05b9370)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1de39c678af)) (.fork (leaf 0x10e18d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f45688d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12422)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x121812)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762744c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e964a584bc9f4725341734fa192920b427cfc94902613e764a680929f37252401c4f9992be2454385884e9f2f1fdc3e64f9592a618044ea85fe9f27180c2aa85ca9f23310c6228f8f8e1e256a7c6cc231e8e30927c5c6710ce619d433b8f3f1f131dd43bc896c9f0f06f44a94f85929a3d840a94f63916622c44a98f5d80a2255a7afc07d00e93db641788311e753da65868f45161d3d965958b2d1ec33d842b8857312aa05444af4f6192a605340a789550aea257a7b7cb1b13422c727bfcb391e9a2cea7c1cafb15f2266c5684f7581ba2b927c0cf8115ea2b947ba8f811ef23dac57a8f83154e2adc5648f811ed63ddc57a8f8315ee2b7456f8ad1158a2ad47bf8aa49eeb2aec4cc8abc9f072b9454e8993153d3e067c08f831ed62ae47bc8aab1eea2a6c7b88a8b1ede3d847b28f691eda3d7c7ae8dd71baa286a7aecf5d14513d7e7af8a369edb3db45204f699ed2293a7b2cf6514bd3d867b08a6e9edf3dbc53e4f839ed63de47bb8f711ee62b345678abb157a2adc5538aa9153a2a5c5428a771f063d9c7b18a5714b2294c5238eb714893e0e53380eb14c13e067b58f791eee2b845718ad11efa2b2455b8aa91eff2a54546898d151d3df65688abb132e2af27bdcf7b14863d045224f7b9ec6291a7b5caad1e962aba7bccf771eea2a627bbcf771ef23dac7b38f6314d229ac5318a5714b2294c5238eb514893de67b98a789eef3dc45434f759eea3dcc7b78a7a9eeb3dc45444f7394e23d245394f7194fe3d0c5404f6f9ec23dac5364f619eca3d8452e4f659ed23d945264f699eda3da451f4f6d9eda3dbc6ea8dd314313dbe7ae8a269edb3d7c51a4f6b9ec23d9c52d4f619eca3d845254f659ed23d9451e4f699ed23dac6e98dd1142d3dae7ae8a249ed33d7c5194f679ec23d8c5244f619eca3d8451d4f659eca3d9c6e88dcf14293d9e7ae8a229ecb3d7c5184f639ec228e47b18f651b9a372c5084f659eba287a7b1cf5f14593d867b08f631b9e37345094f639eba28827b0ca2f1ebf25345154f5d929228727adc009139e002a7acc009139a002a7abc0091396002a7aac0091392002a7a9c0091386002a7a8c0091372002a7a7c00512fa001a7a6c00512f6001a7a5c00512f2001a7a4c00512ee001a7a3c00112ea000a7a2c00112e6000a7a1c00112e2000a7a0c00112de000a79fc94f129625a279ec94d1292259a79dc94b129e259279cc949129a258a79bc00b128e002279ac00b128a0022799c94100153cc649f800a9e5f24ec0054f2d9272002a795c93100153ca6497800a9e4f24b40054f259256002a791c92900153c8646b800a9e3f23540054f1d91a6002a78dc8d100153c66467800a9e2f202c0054f159012002a789c80700153c4639380069e1f1c940034f0d8e46001a785c721000d3c2638f80069e0f1c740034f058e36001a781c719000d3c0638b80069dff1c540034efd8dca000a77dc6e100153be636f800a9def1b740054ef58b1a001a779c58b000d3bc62c480069ddf161c0034eed8b0a001a775c583000d3ba62c080069dcf15fc0034ee58a8e000a771c54500053b862a180029dbf15040014edd8a2a001a76dc513000d3b6628880069daf143c0034ed58a1a001a769c50b000d3b4628480069d9f13c40014ecd89de000a765c4ed000d3b2627580069d8f13a40034ec589ce001a761c4e5000d3b0627180069d7f13840034ebd8956000a75dc4a900053ae625380029d6f12940014eb58946000a759c00709420012758c007093e0012757c007093a0012756c00709360012755c00709320012754c003092e0002753c003092a0002752c00309260002751c00309220002750c003091e000274fc003091a000274ec0090916002a74dc0090912002a74cc009090e002a74bc009090a002a74ac0090906002a749c47f00113a4623e80089d1f11ec0044e8d88f20022745c47500113a2622f80089d0f11740044e8588b60022741c3fd00113a061fd80089cff0fe40044e7d87ee002273dc36f001139e61b680089cef0dac0044e7586d20022739c367001139c617f80049cdf0bf40024e6d85f60012735c2f9000939a617b80049ccf0bd40024e6585e60012731c2f10009398617780049cbf0bb40024e5d8596000272dc2c90001396616380009caf0b140004e5585860002729c2bf0011394615e80089c9f0aec0044e4d85720022725c2b7001139260b480049c8f059c0024e4582ca0012721c163000939060b080049c7f057c0024e3d82ba001271dc15b000938e60ac80049c6f055c0024e3582460002719c121000138c608f80009c5f04740004e2d82360002715c0a9000938a605380049c4f02940024e2581460012711c0a10009388604f80049c3f02740024e1d8136001270dc0990009386604b80049c2f01cc0004e1580e20002709c06f0001384603680009c1f01ac0004e0d80ce0012705c0650009382603180049c0f01840024e0580be0012701c05d0009380602d80049bff01640024dfd80ae00126fdc02d000137e601580009bef00a40004df5804e00026f9c025000137c60028023000d37be0028021000d37b6002801f000d37ae002801d000d37a6002801b000d379e0028019000d379600080170005378e00080150005378600080130005377e000801100053776000800f0005376e000800d0005) (ReplayFast.packedGroup 6 0x3ddc7bc8f6b16122be45858abb1efa3dd455d8af9017a2a327baca9515523dd455d8af901b62a727bacab7154a2ad45658add1eea2bc27ddcfbb158a3efc7c18ad89f7b3efc7c18fbd15ba2bcc7c08b0a9edf3e445a9515596ce2d948aa8b551ede2d5a8aacfc7164a3f3c7eb8f739f222d427e3cfc71ee63dc457991551f7a2b7a7b9cb071ee22bb45728b0515f6267457c4f71a2aa2b6c56c8f7d22af3ee456051559f723eec5634fb99f7245548ab8f711ee6454c7bd5157a28a2a4a8aad1371545454e53090cf14c5454660a8f51182d453e6288f4f18a5453668c90bf1a2d452e6bb88931af145264ae8d99221e365a7dacdb91eb236ea8a3cdc11eb6370a7decfbb15963ef489b8f79154d3eee7dd9147228a3ed28a3d137154945165468089151d3e465a385b51691450e4ad9143188a310c7c882e512bd450e4ab8c430e1a31128a0c24d0102087a89fc23b12a944f64aa856f0d9619aa89dc953039e01148055139979a098c5e75137953a409c54f513583be3cf281bc9550ade1b2c81b513392a606f471c81c0a26312e43f38734a25f44344b04f0592ba3c1477f883aa25b1fb43f5896ca2573d848138661047544a66ae839d1abd449e4ae88411406210a892c1ed12d5448e1228954a243386470e821ca23f38ac712821ca23b21fc4fb8884a237443c4ae51198862258288bc961122a208c47351159032206c79d51138b8e2542888c04d061d443e480844312c1443647e880f11dd442e361829312a1442647e895ca20f1c2c3d85105931e0882881c95102e644064a8812d039606ca87fc24b025a088a87ec445049e087a87dc539052e034a87cc1f300e9433e867805312a543de05a80b71e7143d61c0837f1e7143ce1e783d112d543c64ab8315130a0c62877c7730efa3cfa876c9590df21f7c47e90e6a1d725643ca8a030f2d43a64af8e3b1c920e42873c79312b1439641e895ca1c7092c12150e18476090471d90df849a3cf286ec087019d436e14282970d4d43666ae88631abd435e446887ea1ab08744c48220a1a717e44a950d1872a26941c750cf80aa133c4ab50cd81fe3cfc7a78feea19714bc3e650c999761e1465e50c78c3218744b650c592a6255c84383e520e60c3c0de8e611c723cf2861c9151232257c80e8954a1831b3431d86aaa17f1ff44ad50bd8f921f0c79f50bb9346070a85cc68512d942de3d5895aa16b209c4128f3aa1670c4c4ab50b197062e62857cbcd04a22f3a856c441088642ae3cc8958a1531ec44ec87aea14f1c1c79d50898fce4222852c953209e26948055051a09a1cda771cee320a1428e2cc90a18aa2152284fc95f122a4014429509d9b0e3d546c4509b8e0e213a84cc2a901fd425e4c880f8a12b32dc66650939a463d4c69250919176221a842cda32109423e15380f8a11b2704219508b8cda2552844c5230fa1421e4ab83e50625419e8338daca10b419c6d550839eae25b2840c85d10b625b283fc435136610aa83ec6fb12b93bb64a885c71dda1712835c91520d541ee2ab8f3ea0f3255c1f28314a0ef18ac2a4505f9242417a83ac3f502a9415e4a9904f201641cc1f989a512be224482b507392a60f9480550718c0a18244b6506f92a217542f085c6a0db1d744ea875aa0d71c2c3d450698f8a25b2833cda71eae36a2832c6e90dcd418e1ee895ea0c319143218f3aa0bf15bc331505d92aa256c80c89191e0619a47748f3ea0b73b7479f50599ec208c481250579046221282ac95b0fee1eba829c597110d414676f85c4a09f071c4a9504d8ec61d944b64fa39f46412e7c7895ea09325442e289ef0b8540968128954a08f243c489896ca08b1c0c3aa504382960f7c0e450418df223f441e503f8b3e1ab281ec6ef0e6940ee3fb87d6a0731b44354503792aa18ec48b8662a06b22442cb88bb110140ce4ab902f13760c4a818c8ab117a25b2817c31712ad40b631d8960a0573d5c23050298aba2572813c09112aa141c4ad50258c764062810c9510d7e167c8105023885e25827cec95512b6141c7ce502192a212e444885c4a03f255c79f90030dfe1d6a80ec95302960f7c7c3501b92a212dc30385cc9e071ea478187aca033255448c8662a02f052c1c55015920623a2809cf450a9e166c2a4501192b61c1c3d4500f8f5e281c3d6500d8b223fc2805c1c112a5402647d88a31279401e043828501a54016415882d1e75400e3b387611e7d400648a89609fff12dc3b387389ffb1fcc3fc896c9ff7114c49289549fef1ed47fb4ff98fc21f6c4b64ff78f723cfa7fac95508a23fce047823a9fe315ac41685489fdf04040818f3c9fdb255412289a704813fae04789551fd324644ad4fe78eb2255a7f2c32f065a3ce27f1c3650fa53f866e48dd89f1b3e346174fdf9f1a30b27eecf8d18553f6e7c68c289fb33e346134f7f9efe2d127ebcf7f16853f567bf8b409fa73dfc59f4fd19efe2cf27b2cf65166d3f3e7b28b349f9b3d945994fcb9eca2cc27e4cf65165d3da67b48b189f8f3da458b4fc59ed22c527e1cf6916253f067b48b109f7f3e045844fbd9ed62ada7ddcf6b15693ee67b58ab29f6f3dac5584fb59eee2a527b8cf7115093ece7b88a829ee73dcc53b4f679ee629d27bdca671ef63d9c52c4fb19ef629527d7c94f0e213eb64a785789f57253c26b4fa9929e13527d3c94f09a5)) (q (ReplayFast.packedGroup 6 0x3d9a7d9cd131f65424e6889093229a3472849d0931a514a8666a929f997e4a76656929b99324a666419297a30631b27e1cc3f1f85450e6208fc29f9730f47e54fcd98763f328a7cc371fa9460e7ec9183229e30d48a18c46a29f453c62a518398be31827c6cc051f193f7e6018fde9fbb30047ee515197fa3f6a7ecd2951fb245445fd9183181545468a88c18a52b2f94949cbd125232eec947cba5251b2e5c8a9cb811f832db47e4cf9116b13f4657f91369f23452c7c88fd11f922c7c57e8fc09f233e445a5514b95ce3ed655f8ad29f6f294c7db514794a23eda7f0cfe1228e3ed46df5147a28e371a7f0cfe122963ed46de514ba28e371284ed09d1b0a452c6be509da13a36327d8cfb11b06452c6bd4fb1a13a362a7b3cf67229a34827b3d0931a593ece7d9914d1a3d3ece8498d2aa28b45148a68d1aa28b424c6934fc39f8645148a18c4ea28b453c62e4fc398be31a27e5cfcb1f86450c6264fc3a29e316a7e5cc5f18cd3f367e68fcb2286312a7e5d14f18b13f3662f8c649fab3f547e6914318913f368a78c569fab317c6314f8d9f1a3f548c18c129fab45446104fdf9fbe3f548c18c109fab454460f4fdd9fba3f548c18c0e9fab454460e4fdb9fb63f548c18c0c9fab454460d4fd39fa63f547e28b231f993f4e7c88b4ea26f44dc7e98fcb1f862c8289bcf9116993ede7db9137228a3ecc7b38fb122a54a2e1bb895f102a2572944c8210aa618cc8f7528786ca255c401895aa19b14148138501219943868708954a1f33d0c04790f8a50b3d140c0814502494a0e7a387050dcd4a067a184f709e549fe7a1807b00e949f63689176a4f73d0c056808f00e949e64a8888f0aba172a882c24b025a441487f50a19e8a4282886d10d12c1438e4aa813f21c541967a39064a4ef24544af89191236405c4aa4f939f26254293acf750db149ce7ba82b0a4e3258447f881f11d13fc67a28ff0a01b3d14806526f9e163c3c39c526d87b23d541cc831f07fd49ae7048dff01fd49a63e789e10fad499e4a881af133e06c2932c961086a26d42174ee39dc6254284bd09701f93c0e781895aa0db41b44ab52639e9602aa930c5fb12a5497e3008952a4bb10cc4b0525b8856258292cc43512c1495e1c5895ea4ab19ac4aa52538cce2552928c66912a9493e33289549ea33d44371524d8bfa254a925c5ff12a549262e68950a48f0cfc4ac52459e8e1b9a921cf5511b1490641f895ca47f21444af523d90ae257a91dc85312bd48e67ab8932a46f3d3c3945235909e257a919c85512bd48c63aa8956a45f3d6423b522d8f2e2562915c7af12b548a63d8895a9f5b3d847d652279e8e0b32912c75d12ad488e3ad8956a4431d5c4ab521f9e8a049290ec33d12b1486e1a08958a4330d0c4ac5217868e256290ac34512b1484e7a6858ea4233d0c03a520f9e8200ba906c1c312a5482e1c6895ea4130e544af52078726257a902c39112bd480e7a6816aa4033d541ff51ff837e254a8fec1b512a147ee0d78950a3f33d2403451f7835625428fac1b112a147ce0d98950a3e33d844a78576a3df3d142a451ed847e25528f5c24112a947a611e8954a3cf3d4416051e5848625528f1c31112ad4786420895ca3bf210c4ae51dd8b9225428edc5c312a147662e58950a3af17144a851d5908a25728e9cf591279474618c8956a39f0c3c4ab51cd8f5a256a8e5c7a912b5472647689609eb73d6c4a151c791ce25828e2c83b12b9470e4778960a38323ac4b051bf91d225828dec42d12c1403e807895aa3773d0c27951b99eb612028dbc399073e25aa8abc9510b2e22442e451b392a2182444c85c89ee3257444f910f21c946d601b84bb12a13f167e291b516062bec0848af8a36b46d47b891b322ae2b5c55f8fb7226e45147d98f6722a63ec4528898114a546d67b88ad115aa455c8d9cabb01662af28d8c1ef05460a028d7cbf922162fda8d6cce7217a33a28d5c6a713ea1aaa8d4c1ad12a1469e18083031e7146964a98181028a3e1a8d1c953027e072c82751a196fa182c5bf5041a08225728cfcf5b08da1202821ce0d1c02410a8cecf41099612b28cdce0b1e794666459887ca2a7454c5325149a29236728cbd1491b353dc67b88aeea28b45145485137a26e2a828cac9590df21fc43c951939afe36048c783ed12bd464637c8798a31f35fc45a8d80a31b2f3433c8bcea317339c3dd8ce8a3132f3433f8bcea17f3dd485f853d01ed461e3f387cea30b18440f58f3f1e9e3cf28c1cc091eea301a8c0cbdb17ba2f345e78bc1136e2ee28bfcc950ed2325a8bec66312a945ee0678995019945e636886a4a2ef14b435251758d6e1a9a8b9c3e712ae23041f0895ea2e3052c1c9516f9c5e38b47c3516d911e21fa8b5c35f0f9d45a60e28952a2cf3dd4365895307d601447c351658292051c4aa86cb12a5458e47d88f712d945863db87b312d9457e48c891b22bb25541248242a2b70f940b983cca2b312cc39a4f7b8b36168c79d4fbf926a12fa7bac2af0daa254a7bec20d04163ce283fd07f12c1434e4a9856f21a53dae81490d49ef30d4c3dd89589eef0c544ab4f818b6216cc79d4fbb871e257a7decf4109593da62d685a71e7540a6097902912a13d964aa85670ce6199a7bfc88d103a44727b7cc950656325a8aad1551ede3dfc7b28fc716523da47de8fbb1f02) (q (ReplayFast.packedGroup 6 0x4ee69dc873ca7f30c8479e53f792a2180c2aa8f9313a6492276ac6031e7d4e8e8e593a324523b5479f53f596fa077c5bf53f3979a1a0c5e753f1970e2e249f7d1a116d64a7289bccc51f07336c6774fc79f8e3e0c89b53eda36a12e40674fb796d63dcc4a98b8b171a4f945b98b551fa5451e8a391b51f6d4fae6398c88a7d32df430b8b7ea7cf35744398d5e9c07034c70180cea7cb2df40e98b7ea78b256c9e28954a7c7257c7dd89bb240d4f864a885550c2e47629efcd3f1aa14eee3438f3ea77b4ef44a9539fa73e4772869c95321a615bc9dd53dd96fa18445bf4ef397462eaa925c95312aa15949258ef321154f6e4a989550aca4954779924aa7b32f343438bce9dd34944774917ca7af224443f4edba1563b6c87353d592ba205c37c888d1de14f4e1f78952a7a307e40fd8f389fcf0234931522192ae48845028fe6a79f2df43068b7ea79b01148ff53cb986241f461953c9922a115c4af53c79a164c5468653c58a02473476e9250a78748a476a91caa78315849dfc54b23dd4ef62b788b321a64eee761924aa75f19c49d753b993a61cea9b3c9550ce64d9a9dbce5724294ed627c8f3aa7672bec57c811302323cf29d8d1ef1e754ebe33b896ca75b337c67953ab9d963b1492f53a980ee48429d3c5031e754e961719226a747255c4ad86ff24523c349124ec7a3ae3b1c8ec53a1a2ae4e7e4f19112a73b35546b2539b9ef23cf29cccd7f07de36029cbd2a3229a419c8cb8fd7210a3f129cad1b71e794e4e38186ef103249129c8c6751e7d4e3e2c885951e754e365d58bc0a717186c8ed506d8e5641b29c4c89f12a14e1e21c9258a70b13ec3cd53838cea14049284ef1a1ca3bc48ea5381896e1cdc7659112a6ff12bc7de537d92aa15943399254a6f73bd47759254a6f322349bbc6f91d931cd4764873ca6eb11048de53738972227c39a53718d7e4d7a9b7c95d26624cfa8cac959121a46529b6c6f325054dae8f689a323d54da679d93591f794d9e2b39254a6cb22dc7ad5363911622129b0c6b726bf164c358535d8c8a4d449a79060a61b400c340930ca6b71a944f886aaa6b316a42d28f3aa6af05e479c535592ba25b4840889723c14d4e1508280a24f16fc2dd9126a6a316742cc8f3aa69f12cc7de534d806643729a5c83312c20df4414895ea69304ac9a3c147243d4d164ac84f9121a4d029a1c59921414d064ac86f9260d4cfe4ae91d523be1bd42ac8f3e9e17477c78590e4a67b1f743f29080a67720444098f3aa6731bbc92253378d6e167c3585335a11627b492853339c0a382406a533190be218479f528ba5160dc44ae88ff237d4cbe3779282a21f101c88750bb92a642ec805532d8882443e88791bea657167c4478886a1bb0a4486e532992be245c4aa532792c211041019118a64b2564220807f248d4c8e35386b1040a1b344aa532185120a6c355531f86f60de479c51a9a3ee26a48d4531d8396073c79e531b810e491a98cc2a1051205bc14050d1a1a2257a887d10f12b945b62cf916ca62f258447e8817237d4c561af87f112b14c4e4e891b50fd21f7c0679311810e2562987c81f10423cea986d04d0cf6400a985c81f0e064912984c2010256086a983c9590fbe439a982c5930d6e1ab2804c5a90a621a927acc7e51eb21b14804530381ae262c06853018292495a97fc08301a54bf669e8d52a5f734f46a751459a66343c8a252f999d633f297bccc119b94bd66608cd6a5e7326c65752f198de32128a7cc6f191545468a8914ea5df2f4c5f3528d97a62fb294ad15317793f665d38bbc9fab2e9c5e14fc19f822e627c8cf9116e93f6e5ad8b74a52f3e445b7529d96b62dba950d29f254233b294fd29b253e336294dd29b253a330a94dd299253632c294cd183253232728c1d183252e321a8c1d1831fb63f547ec8c38a307460c6384fdba5263f6c94a8bfea5274a449498be8a5234a3c9488bd4a51f454c9478bbea2a7454c9468ba8a2a73f048a98b9a9f833f247e08b849f933e447e48b709ebf3d0c6f08fe51ebd3e467e88f9116b94bb60c28173031645d44a851858c1a078c8c250778b4a204c7a2856b0aa641da851cf451042190c8515059a04e3dd482c52eb900a137a974c8cb0af94b9e4938712a5cb249c2bd52e3926e2322970c93709b54b7e49b8780a5bb24d431052db856a04da96cc3f500794b5e22c82d6a293116409a4fb588e60baa8a5c47304cd3ee623882d29f8f3f1c7dc51379f8e2ba489b914b16013f467e38fd11f6a2baa84ed09d22914a8e9519148a5ab356c6b552d39ab235aa968cd5b1ad14b3e6ac8d68a59b34e46a452cb9a72351a964cd071ecd4b1e6728cf8a58b338c67c52c399ca33da960cce319ed4afe65b8ccea57b32e466752bb9922329a95ccc93194d4ade6498ca8a56b3f0c63d5143a28631f27c6cbf31f194ace5fa8f8ca5632f2c5ef52af97922f7a956cbcb17c14aae5d08bb2a2ab45545c852a9a2aa2e3a7dccae91fa13f1e7e38fb915853f1e55f8ad69fc336c47f04fc59b5e3f827e7cdb11b693f5e6d78db4a54f4a9c5bc4f73a54e2dda8aad2a722aa2dea7e9cfd316bd4a9e9538f731fae3f3c7e28fc7164d4a9e7e98b62a54b3f4c5b04fe19b663f82833cda520cd45266ca9148a32f364c8cb509d9aea4272951cd7321393ec66b88fb0a29b35bc7d84f679a2a) (ReplayFast.packedGroup 6 0x256c09489511cfe457c4ae4e7f92b6254473f86b70d86087c744951129e539fe4a894f31cda39ec73f8f3d12d638347008e89241a52bc2c986a8aa135294a848e872a0d457e725935b1eea487c094915f22ba394c365880f29e9394e478935b11fe3dd48ae86cb22d2394c728821e9c9718bc31d895522ba0924725821eaa2738146fe920caa2339ec73f896aaa1f3dd4154947126b554367a28e2d29f2087410d8e891c76393ca8685310a5e3ceca84895caa1b542c73f94f312b5441e3fb9106a9e71f3494387f712ae42cca72804729e5542e4b5895b1cf639cc1a58f3d0f9a1fdc4ab8e7d808e42caa84d4a52a1239f4a83895aaa131bbc4b5895b1cf64c2c38494e4aa0f1c1c3849208a83f257479d930f283d54163f487df248d540e79d90050e0e4912a80c5230a664ccaa7cc95b29f22572984c1390276254ca6c8954a9ff2574095921f12b6535ca7f862f05224c22a7fc12b29fe3d8447f88f1103e203c4af91650292051c92a901912aa254c325850326b21ab2a7fc291043553f629185330206035a994ce2d250a051c99454fb9eea4952a7cce2d1ec223fc31794d711e2203c4af91650292051c80c895512a6140c804930ea9ef011c8e754f592a63dd44af9165290645a492b8dff29e7398c79e54f18e0242daa77c04529db0aa47c354eba6a21ab2a73c59323b153964ab8f77130a4742a71c17929c6257447f94e529ce23c2a74c6cb2011539e0bc94d712b5539690f8f611e8a238440f880f12be4594a4a814722fa25544a9895b0a06402479d54d792322454a6b54e3824e38b479e895d12b6398c73888ff1f765386407891511e1537e40794caa9bb46ac3558f75209d536e7cb895aa9b31b2c98254d792be52544aa51f592a246ac35589531eea073c8fa8e2d22d1535635b86bd23f5534e7318e7112ba203c90454d1827a05e490f54cf810a4862a66c0f91c3603d2a65c91511e153262d58952a98b1cf476494c4a98f1be4446873d26f253167868f3ea9872584a4891c0a9832df45bf81e303d63cf27dbcfb7254a4a9c5c68b8b286e3f6aa5fc7e70fa152f610d8e41043d52ee7b0856f1f7552e6082810712d54c9e4a8855b111e475aa5bc961296e0e0499390f4a96f2584220925d24b207fc7f253279fca4c9aa5ac35f0fad52ce38682e512ad52c6a118fd0a95f3dd436591e4a95b110492354ab8ffe14b43e654a98fd24a1c3eb50398a5a40e2a53c9530282072c90653959e9a3cfa71cc95f24ae482471c9394a94b4c3c99c54a3a0fa49128a2c957115a1d9491053978a4646aa8c9c95d2326355c96a946b272d3f4e8c78b6b12a625445ab93e51fa62dcc5c34fb7a31e3eda964d193272d4f1e9e392c8a7334e649e39144a1274f1c84952a5a31e4a928a8d3cb22a13f369e58fcca523463c8a3929117d93f2e9e58fcaa56b4f2c95a4f73a31e3dcaa50d18f1fa53e468a3918f1f214a9e8c792a6a537451c9e5918f2536335a8c1d18f2796451c8c15295a31e451c94a528fa31e451c947529fa28e4f2c8c7929ea533451c8c793cb253232ba94bd147231e4a5a949d18f228e4a4aa4fd147231e4a445f34fc1a31e451c7e04fc9a31e451c7e44fd1a31e451c7e84fc7a31e451c7e35153a31e451c8a98bc2a5574aa495552a3a3264a8a84ed19321393ec68c98fb0a29b464c8a652cda7324b32965d39925953ece9e38fb29ecf4f1c6848f66a93b4e6469a549ba73234daa4cc51b0a3e3ceaa4bc103006a035aa4ac149243d524e0bf81831e7152469e4895aa91f257ca46c14b23c9522e0c6818f1e7152268578bdaa90f1a3c3458f3ea90b03544bf80d2a9070f7c0a38f86a90339a479e547f92a249244f29112a8fb47fc4d5904ea8f721ec3535479979a09845e754778c7640faa3ac8b312bd51ce4b0863b1232471aa38c63b12a951be28090b6a8db2bec29f8af8a18318ec86086cd13e21a92a35cd651ace43646a68d50a8d33574a178d5ea8cf35746af946590d221bc7fe5463a28e463c7e490b11f8246845b554618fc614843e7545f902e470aa2ec291019d516e3fb87d8a8b31f7c3e7545781a2262406a545581020934111545399023294a28cc8918d631caa27cb7d27ca18644a8544d994231ac978544ba0ce51268cb90852881511e92789f922f9455643183a712bd50fe1f283f3288b223444252a9a31e4aa4a228b69288650fc8aa54459ee64552a21d3e516a94e66697934b1a61463e58d90291639464e8c98957231e257c6c09399280d51066db8fe0a87f3f4c953543d87ba0f32a1dd00321de40caa1cc0b7051200cc0675437a3422d5aa1ac3dd24ad50ce0218031241d50c66408c88a85f21cc4388f3ea85b0fbc1ef8880a8570d6c1ae896aa85306140c3887ea84f245c41188f0a84b0fbc1ef8884a8472bec0848af8a843257437a873d1e1e4712a0fc6ef21c950767678eb71e75506e05c87cea833149c2958f3aa743254430385972741505e79d90b50ada404a9c1d38312a950560269410a827205c47854118066483aa07c95d1e7e4cfc37a8f0f0e7950360188041241d502e1ef83cca81322344ae54079176254aa02c89120a5500e4a8889f0ab64122a00c957117613349184f078e6e3c1c39a53ff85c2489a9fecf0d1e0242da92fc9530c06159492f4f9592a6180c2b28f94a7f7400c79f86f50e79)))) (q (q (ReplayFast.packedGroup 6 0x45940a3900912a5546e0289086a2bf1fa43e74e4b9c962572a86c95f247a27ac91d5521aa4254344ac87df0f9d3ee64ab895300920f948598e0d20e53e8e02390969cf7257447e880f1c953e3ea178f491e7945ce4af90b3205e45cc7c79234a9f3011c79e54df8d6e4d44353515d8c5e240c47854efa9de254a725d24113ca4752a78c63b122e23c2a90d50d12b23d14298852f1e76548480286ed248a1c1c4ad4f998252092c86a5521aa42543420e840f0846257c2988f450a5e3cec4ac895d261e23f47cc8e2d1c6205244aa863b11e2535c4ad4f9992b21bc44ad91752489394e0a39256aa4354342988f450a5e3cec4ad89590dda1f7c81d87bb12ae42ac1ee88dd2602257aa69c95f027a487c7218fbaaa2b409c81b550daa1a54542988f450a5e3cec4ae86ef294a534c4ad5515aa1a0ee41dd808708de118c2348405083a103c21184212a2a5484729921f1f3254644a987cd07ca255c3fb895a9f3304ac4a85521aa4237ac6f491731ec238b410d821d2216536c4a991ab11ca18ec4aa87cd0292089ca7989510b26256c3548f991fde53c485f5521a43e04ac4a895211c964d6c7ba915d0d96254c0ec94deaa4304ac4a8895d113e3794a6d89530b265484a6d895312ba40a46f583d507ba257c4ad880f20821f3494387f7008e53e410f8e8912d639ec73b902f248e3e8c83e82e91f723e82a90c9571f2e256aa8ad5152a42457ca8c89511ca6546a8afc95307ca255c7cb895aaa43548479e895b1cc639b41a8834b0f9a4a1c3fb902f12ae01441ea895312d646ac8af910b26b6087c365824912a94c063839244a9a74c2c383906312ad537e022947ca9f3084c8859528a9e3011c4ab54db87ca536c4ab530991fe23c2a8ac62f0c7654844aa8f3d12b60d441a58f9712ae0f544b58e4b049238b410e551d822a0a34066550daa1a021c237846308d2101420e840f08461084a8e83c52a2a25449848de51e8a256ca7894f912a218bc4ad93091c5a537c4a886b70c5e256c7a285932a32536498290390a6614c429789551eea534c79d9301227e3cf47f790271e924fdc85e922b20aa4a1ca928956a9bf085c4ae88ff29be18bca698e872a163cf2a6fd35b29be53d2a7cd4f9243d53c6a788e2d20522574a958f970f9e1f343f48f130fbe1f94a7f889f248e39a483e8f3d1fde3e8416a8fb52a5e1674259934f23ba475c39c8efb0d863c848bd8ffd2a2623cc2ea90e511ca4d6aa97c95b12ae011c7a4928712a254bc8ba906126b63dd47c3859321b645ec70391e305ca3e8aa97c95b12a2227ca96906126b63dd485f8f87204e164c36490db22f646d48ee91b30c06411ca9754f192b64c2490f821d0436535c88594f111ca18ec4aa9495250a089c4af89530b26427c29890610e0e4914377895ca13f3e5c3e787cd0d52255c3f487df248e39a479e8fef213d53c67b0895b29e23d847a285310a5e3ceca8886ad0b26254c0a3895f200a1c1ca6592452a4e48eaa78cf9726b61a9c8d587cf12ae3dd4a7a859d12a61fa43ef8051234a544492389550a0639a49298f3d0d0e1a0c7a490bd29e23cfaa97d0bd216d54b640f9338aa5714c42978f3b294a45d63839174aa5352bc356863b23db25548f2899123d9427e02390beaa233d1479d8f6122ca54444af909f200a532c9229527906a2572a85ce0529f9549602380f8a9a7398ca69895d24ae23fca655523a95e4c12743c953241a260c8b45309aa4218bc9848129243d5486094921f23eb38ec10e5515825653cc729921ea9c714cc0819484a9e704ac148821aaa3b54744a894f30c5e25440bc895b1e8a538ca8a91f50a4614cc298852f02063cec7b69485292e1fa414787d72a423a1ca83933912b953ce0958291043553fe29187e70f9d546e095921ea3eb37a44a881791f2e1aac8d591f52a36255c7ba8dfd20e554566f486bd006a5354a7e951aa2bf2544095910b243e394c10d551d92b63d14a8e85310a5e3cec8af951512ba3db4a7f8e712a0e4ce2a8ad51d0a623d142978f3b0b3e256c356895d261e544499c515f8a623d142978f3b12b6239431d895526024ce44ae53018e0e1c24980895eaa231c1c384895f22ca495a8bac70924ad54762cf951d0c5e45d2a8ed51d12b61b0c10d94bd043e54447178e8912ba457ca8a8e6d29e5545679e95210f995476a8e81790256545490f551d92b654742c991ab0d522394a9191ab0c7625542c986a91eea238c4ad8e311c9652bc89f8e890496409ca92950b12b61f34a7987f7064e255aa92cf3d1cc639b41a991cd0fee43c2a91d515243e257493c85d7265554764a981810b3e545435386a91c96487c31d8f75025247948b4895d1d12546c93c8f3d03c25472a90d2870fee255c02390b31cf6547e193896aaa3b0d2c4b5551b9c1a53caa8cc62f0d6e46aaa8bc8b328095456716859f0d521a9c8b288e50c76257c4aa928512a622cca024e519122221a729ce3129f154467188e2d29f240f614b821aa9ff1adc36195090a623d142978f3b0a4614cc36180d326061fa48da895d0dde53faa84d4bd1fdd39fe8da9048a9ff224439a550d810e11bc2318469080a1074207842307620ebc1d4950d29fe25444ad8e7f0a6214bca84852f1e8a14c479d85230a660414146895d01a64c0c45087e9236a40f2a84cf451e7654244ae4e7fa43e) (ReplayFast.packedGroup 6 0x44847a5852f0a5a14c4299910b1d224a1c07d80fd1eea433c4c189530b26562492f86372a2225744a9959d1e7e567c7474e918806107c8908e270a5a14cc74895871c46095c12685231bce1f5c3f480d5236a49cc20f84031c46086c74582572242389c29685331d22097c29785310a462b445d19479223e561c1268955176e46bc88587d70fd203548da840b1726565497c896b19f6339c5f18abb15ca3f1c7db8b9f175e2f145aa895115f252847c893f1173a2eac8c08bef1fbe3f2c5e08bd717d63f747e68c7928c63f64977915118ea323c635914f194a4aac9578f8d22864adc6558cb5257a32846598ccb25864f1c2cf8d9f084236446688e7519be4bcc6798cc71a06336c7d98cef293633fc9669093293a3514914898512b603fc7ba86ad0c6e5444ac5870712be35348948d5525a2359484e8d3b20ce55d2ac5d58b28922572ac5d21d20fa491488a895ca45333ec20f8403223e339c65591af17c609345db8ba3172614cc55d852d15ca3f1c7db8b9f175e2f14ac38b5512a2148c5688e2715f252847c893f1173a2eac8c08bef1fbe3f2ca3c8bc117ae2fac7ee8fcd18f2518c7ec92ef22a231d46478e232242097c12b895504363a2c88587d70fd20354635914f194a32d4205852f0a6256546508cb31996334466f8cf31a063ecca4d8e911cea4bcc6638cdb19de33fc849949d1a8a4aac9578f8d22864adc95e92c3278e4b348da92f912d63d542cf8d9f084236444ab92290a6614c4296852f12b61c0cac5522992b648a48648f3b1e8a18dc3568f750d9e1b1c07f8df31fca45844ac527381f603f46f9898324e60acc96c8f9aab4333bc6688cdaab3f1bf44ad559d92a2181c25b947eab373254ac78c969d1f445499c51618fc24582a24d1150de2491297cccfb083e100c88f8ce7235e2f8c1268bb717462e4c55d8ae51f8e3edc5cf8baf178a561c5aa89511c4e2be4a508f9127e22e745d5918117de3f7c7e5947917822f5c5f58fdd1f9a31e4a318fd925de454463a8c8f1c461f5c635914f194a4aac9578f8d22864adc6558cb5257a32846598ccb25864f1c2cf91211d22086c885895504ae379c2058d9f08423644acc92f3198e33846798d031f66526c96692f919a20d8466d8cef19fe424ca4e8d452192562a97cc0fb01fa37cc4c1927305664b647cd50c992b6255c7118e2712a2339c7a587032452432497a92f9273251246b68e8f11223bb48014e8fa446489443b8875248a3bb48898f091d863cfa748ce911d1e03eaacccc97192a0c94acbd17f12ad56564a8859f0a4614cc3f48c6b235e2f8ca3c8ba315762be45aa8ad10a5a2b94a318fd925de4544298852f25e256546408c7f00a203fc4ad8f750d5a18dca8887032452565c88a895cab2f491483e8783243956565aa895112a62da48d09182ab2732544df8c96ab230c94194896a9ceb325464b8e7512d6563e3b4832912ad563697c9398ab17254479d93511e8a18dcac486ad12a63dd407f804b1fca1f7c4ac55898b261b2c35654499a82355c96a8d3b25464bf48338d672891561e040841f08060a4410d5449a29a5122ac2c6a90d4e3dd44fe91eaab07014407b558180a2254aabfc953030a54daabec5310a5e42d2abdc6a513b61ab2abcc9550a021a1cabbd25113d2494aabaccfb19fe424ca4e8d3f1aa235847d89197210a5102ab9ce6d1e7955c64aa8bb7231a55be5e08bd6a9632b44a58556d9f2e277481d556b8fae27743e6522b9eda49127f3cfef1fcd437e12590dea453256c914922b204e27649319569849a2552ab3d2571cca481aab2c95d0aae439282fd05f12a9558e4aa85030c824062ab0c5032375557e8b29166aabb2f345e791890d1225b2aadcf3b20c214bc3525559820a041c8db8feeaaaf14b4aa8518197ba46045db8bc0aaab1f7c3e7555392be203c9989232aaa31fec3e6554f83de43f2886c9152219553694387ccaa9716542588fbcaa934fcc9ec8f3eaa8f0e8c4b5519d8b2a4672aa2c7e30f9d412e13f8be2a90f2f34a438bcea96752cc825505b9dd2494482d90b6a6231f7c98855439c0e382c0665541aa7a4c0aa9fc1e503d225aaa9ec0ad015e3ce2a9dd49b1a8554e67aa8ffcaa6f0f947c355358d76226c8e955338fbe4c448315531810e43b2a93c14927c5532e4af83df24ad54be4af83df240d54861d2886312bd3bee77d9521080a1084a9755118a6214bc79d54d7810e022498354d381ea265407b4e31a04e472a9a3c181268d418e3f487df2431537e29894deaa5f54bc298852f261e2572a97c7cf0fd21f7c4ac808724313ed681491c4a9eb1fdc8e54efb92b63bec210840f2a423d14a7a85310a5e3cec20e84051f6a54bc4ab8423248a418c38386fd0e123d847168e3112be534ca6b949507ba45944aa9507204a18ec735850124aa3cf47a48f3f0ce61a0c86a4efb8842103ca908f4529ea14c42978f3b083a10147da952f12ae108ca958efb12b6544483187071ec238c44af949522ca40943d387df0fad544621084052a423d14a7a85310a5e3cec7da9244a13f18ec790c91911e13bee7a28f3b2a5e255c716924520c7256c8ba870720c554be922870312b53ed62988f450a5e3cec83e86ed2a57256490b898b243553d6a908405084253d4043945922be4862a7ad45912b1537e7518e9f29bd5496366917ca0ab)) (q (ReplayFast.packedGroup 6 0x398c90a56239ce239ac90a56218fbe1fa48318e69248d587e16e9226ac3b254435b9326a02f257c2289016ac372034459888d110d4dd64b08fe526e950560be9414ac3354f47af51df92ba490450091deac2f254c0b98f86ac2b14942948f3aac2707440e6896aac23205c83088f0ac1f37846ee895f263e11440a48fbaac1b3cf486f808524c738849f892d924c5582e44289f310f958265ab8fdb12a22e1c5c493e516d24a72b03c6ed24894d4e0f79352ac0b33bc678918b19a64bd2834c7bd20d1580e4a886030aae4762b00d1cf296752cc4ad55ff9ec63e1aafec087043557ee6b08fb0abf31fec3e655f7979a09745e755f5888e48ba956c6cd0d494ac695892ad179a2f3c5e28bb9136e2edaaf9c79d0f9957c64ae88ff21c957be3ef87d8abdb0a14af5c1fd050157a68728f2723c1579e4b091bf13fe470a7e6c0b30d4d526e64a877b192d4f1e9e3949a9ecf3d9ca4d52cb9ece4b2a7eecfdd1f993dce7b98b8aa59b4a9c5c6549ba9364b32af2d49b1a893f0e8498ceb1a013f2e7e593cb1f8631f2af1cfcb18f152767e58c76a127424ca4e4fb39a0a3ecaa47d3d312be22cc1f98952a18b256c492845712a94f4e1f68957118a4f4a8b9d03322e54c8e318859f0d6e4c8a7dccfb921893da688a8f68a8933a9ca244fe79bde3f9a994c1032a7a0352a52cea72949530e22894c2aa1f0a9ca8754d1824e5342719ce3326514f2648c8955122a4f24a47545fa8be2582a0ac0af2829520e0c09482a6db20449b6534982da4d22aa3c96111fa203c474532f90224cba8b8c95f08a245c27afcddb1ebd56fe18095bea823012ca08519d89664672894cd5d1abe44a4aa3534786ea4d1aa3ed47d12a5578631384f509fa46eaaefc95f1cc239bc1c655dd8c56153c2cc91eea89f513c5bf4fdba54a3f6aaedcf451e713e6e3138f9aa88f511c4aa55d9922a470aac1c2a72b05575e37c888d0e69575648c91c0aba70dcc1ba8f38aba318bc8df55cd92322454ae655cf92c243d48de55cd9fda257aae5d0f5244d572647e8960ab8f1c2c4af55c58a461b2c31d9370ab870f544ab50a9a152256aae0c91512bd56fe1b993feab7b340c7d955bb809e483a7b4cf3b1ed215a431295b4ab73205c47e91c2ab6f15a4adac55323dd56ce4118960a283257c42f870124754936303924ca0971c049de8f3ea57b3db495e53bf8abe4efaad0c1fd28a54af648192d6a8a70a1410f52d78c523c82a0bd4171e753e6e27c9560ab2b254c02883f3201607840ed896aa82f3a947508625282d4dce37c9372a28703ec4c180fc9f6f445488e51afa78e4b2aad8d1b501ad561eac387cea82302bc0b894109c373f247e090b127ca2da2ac3c41f0806561c70d8951133e388409587e901021f9c06680331fca1f7c4ac4e1b9c361f343fb895a9c37386c20f84030f9a4a1cad887cf01021f349438c8112ae257470d846f111e35b455e8e912b0e51e48d7841f17262e8c9558cab0816367c67d84211b22100c7db87cd0ff6256a7dbcae5009a01447e3895316d24a947db91a116e62e7c5c38baf173a4ac45d58bc723024acc8a1808120522b44aca828501621fa429c85371f3603628a1d29721623f545eb91430fd204ac4cf81a91fca4b5c8bd514397e22d547ef928f1f964a348a18fdd1f9a31e464692b728a632d495e95a1209609d41378e2125b203eaad0d1a124e640a463591af28f22e8c5c98fc7254a2dcc5c38b9d17564a748588fd517ae2fac7ee8fcd18e6322469d8e9119564a3c977915125e232846598ccb25864f1c96595a125324bcc5db8c9722820a1c141872f209156c6ad887fb12b556c6ad8826d04d25332ad8ce2125b203dc13980fca4e749cc4ad918b12b1568669d8cc719c233cc68195a0a5af1f8c4ac5149a292064a7cdc1a9209156be07d898501fd4b6670c8e1d043d386e3e7841f0816167cad386bf0102100c70d87e921f602bc361917b236a4b648858def1bce56bc1968f9b0fbe00ec90e92d71f4156be3ef89589f4341f47d055ad901a22c499554419a76257497e8d67213a419ca209085232e3ec46b08d6321b2353497d55ab99de56a6a4e8cff2125569e6f78de70d521a9c7ba89fd21c256960468954a5b3107cac3859f0102100c4cf81a925b22554ad1917b0fd21f3aad1c6bf24bd4b666f78de721be020410f510b9c4a442aad0cfb32936350ca35949d2126568467f5161ab0a1a929b5cdef1bce255486f808d26d543264348d5eaaeb1f7c3e7558b96fa431c5bf522996fa07845bf508f80a2423a73ad36b12a94fc67128e2b043d38867108e27043d4be66f78de712aa0a8c8704ed58c0e3b52ac0d581217d561631c86371e75442e7158e1f2215386e7138e1b2217087c8859584ab2b2b4471380c9043d3a2e6f78ded1bce437c7f3527399ce0d646744e9195f6043457c546b92ba34ec69f8d5725aa4a8c8339441210a465ca35914cab3b1f343fb895aab0f100c20f8def1bce561c86f90d4ab0f561c4a8859f12aa56749438e91083e100c89092731c42388c110959f04da09a407d87fb12b549ce20f89552b3a4a1c74884032242086c10e8e272b3e09b413480fb0ff6256a747c90923a5567e885925eab3b3a443e6525f8d5227f43534e918806107c86a8403083e388c10d8285083e100c711821b049a389c4aa958712a2) (q (ReplayFast.packedGroup 6 0x5d766a88cc51a7e5d6e66d95aaaeb32fac7ee5757a1622eb45e0575580f24842ba9c951039e381c9335751901a5112949d29322a14e76967953b273a4b22ba7c4b50e6d5d3640688b128893e564a986cb1f295d2e37c88fd1db55d266ae942f1abd5d1ea888f96ae8b180c2ab91dca4c349844a95743851e47eaba0c56d2b695cfe2cf8e50ae7b0a7c07c573ba5c21302b9ccf472a215cdea8887ceae6b1fdc3eb5733ae464bd2b98c0b1050a46c2b97cfef2b5d5cb6b6681fd0d495cae3ef87d8ae530a348f351798da245e44fd86a8ae4f257437c888d121a4392b92cc6b23055c8e97892f2ae431bb498051d38d8a474ab8fcfef212d5b568a892ef179a5b545e7571d8da63d6ab8dc63b2b115c662cf862f0d4d5c5e0468f3cae2b07f435357138ad247bab88c9510b2e223cb01546f92b61ee4a37570f8b3e1a9ab86c80d26555c2eb6682050d4d463e5b4918f12a55c262d385692d39463e94b918ea28f4b3ca9d9146a8973ec4a2557079c523cf2950c88d110d463e85894372d9d51366408c75191251328a3cd551a7e57ee6b28d512bf6512a9e5c60d0c223cfa9ccc12b2c61386ea48845123855af65e696d3179d464e7a58f3ea53300c494c50858fe61e9c9d79252a32f465c84256918a321fec3ea56d7adae5794b489192ad9f5b3cb5e8e1aa8835b5ca20509399565b3cb5e9092a54f32acb5e96cf254e4e649e59147231e4a8467e546badae51aaa31d6cf2d7a518a964d6d725914bce65592f2a5235af4b679290a57f32ac95f5095995642527c8d6bd1f214a6e65596bd2d9e4a9c94d5295ad7a5b3c94a528fad7a5b3c947529f99565b3cb5e92a7253d4a5eb5e9296a5275af4b679292a93f5af4b67949e9f835af4b678fc09f935af47e44fc7ad7a3f1a858d6cf2161454eb6796bd22a54aaeb6792aaa5535b3c9548ba11769419eb6b9066a10b5b5c8425705995632cab81d6cf173d5c06b678b9cadff32ac65a56fd8b56223440b9090adf73e04443523d8e1648f294cc03f241d4e463399390a3075b3c65596bd23064bccac99298a8975b5c84e944aadf342bc5db542fad1a3d2ca1756f797b22e8c7ec53dbade64f6ab7ac88f0b3e21fab79c8fd010e2562b78d6cf2d7a4a5c85894431f815bbe12c896aa51b4a347ee56ed9cd64872b75c89310fd5ba683e921caba3258447f95d0adcf223440b887eadcb470450691c6adc739c47248f3cadc31b343119336adbf38a47059572adbb12dc79f56db902e5112b6cc6f92d69564e63f959319015b5e4ad96d712be367c4918da0adaf367c8628da0a3032f1c8c0551baa36255ab6ac67904aa2552b69c26104ba3cf2b68c5af02ea254ab67cb932d9a2e52a44c95517722f14a4456cd8c7a07dc4aa52179aa233bc90b56cbaa7635528ccc5ab23314d5e0be9356ad934bc4b63d2ef22a15b1697a958cad87382406656c1854605ec14480b108de0a02b5fd6bd15ca508c7e456b38a465acaa58d2451e75448e86f91229fa35af47e894b0ad7b2aec0598abcad772eb45e09692ad735274646512da25a1cf2b5bc95d111a4752a36c62b0c5a3cea7e8cfd11f8e51b457256b592b21f7c85556b38d7e1aa2b58c5b123dd5abe08196a4ad5b3f745eb8beaad57391479e5217ab5234fa712d2471c4a485a849d2a72126463c9e59147254234027eed2a71fb9454695391509fbf4a9c7ef52b3a54e4aca7c6d2a71f19460e9539182a5334a9c94c56a9a236470ab53c439087a584a917c43d245d5a9601a9302ad4708e411a8f869c23384470b913ead4315b47b085692996254ab4fc28326a5405680a8960ad3b206cada569ba316334a779cbdb230246347795699903645b29edd11b11fe086ab46d52122aa3cf2926c95309924932b47d68f14125a32925c955249627649ed569796fa186c5bf5695992a1db464b5693a15e2f5ab48cd3b1a7d3e3e8aa8f8ead1f1e243c391c4ad1b1e243c390e4a46b257c91a8a09247d5a2e3ef87d6ad13188ca6c56879ec2558a7b7cc95192e3dbc9fc568591fa5382b41c7cf0c865442b40d2492cff274c8ec567d8d6a1b044b652618992181c930567b8a623e5ab3cc6050c123ff2b3bcf4f1e7d3e3ea908f8eaceb257ca1a83dd2ce738f4904567187ba0e5ab37d5110f9959b683094e0a217442c745c0811d1550d6a1a895eacd73a8475285910aa215a4b1d56699c4e47aa97cc08d25f1599e4af814b299559963fb87d4acc7093c124896aacc3523c4589016acbf0234ad7565d842647b2b2dc2970d5959664aa824b028647b2b2bc95723a226147bb561192b60cb44ac8f470fbe51643eb853112ba256447e96110df21e7c8555655911622a444356538c6618d479d5651992a43bc64b564f92ae0facb26c051239d592ea09895cac8b59148f756498ada47bab23c52f1f01509e3149426ac87590c4af56459ec215a42b6895312be0fac92b564387d6405ab20c24d01025682b1fc9530542061480e563d8cee494a953cbf9052e2fda966d2cd254e4f4c5b952a7a54e2e2a9e9cb7d16fe2dac4d78b68a91f523c9e989571162257ab1dd30f276158e64ae855b0df258de8e28a0921c958d688d88fd2431393e10d8e4f043958ce3b4832112ad58c60f88375292958be2d5957aac5b021c148821b2c5726c410c56298e724c4c39e5627a65a205c4ae56259cbe) (ReplayFast.packedGroup 6 0x5ddac40d8792fa561fe8b7953cb0df11bc058986eae3f61e4b8f587da34e61ee81497deb0f3397c733831aacbf0404b2f58779cbe399c8f158198c764c3cc0c58759cbe399cb2b58739caa3ce2a84d50901f161c60c08f38b0df061415395ecb0db18bc35b986aadf7223440696fab0d71a9c4ef86ac9f9b09fc7e658698a461a9ac33cbd71fbd619634196772da5618e7ec8fd12f415e267e38fd115ca5e245685811a93a604299ad33512a961869f88f3cb0bf2b44b5f585d99465bfac2dd49f252a4634b635859aaba5b1ac2bc6f90e6961563a1873cb0a7255c63f917f2e4561469ec94792309613e36582970d5961369c18f3eb0973dbc7a59650b0931fe448f86d71eb5611e40f95109fc355247a496bca0cf419c7f05845a39a281485b57c18a5a5f02c21cf7d2f5d610680294f0b07f1ae4291981ab07b49ccac6583b92aa1b2c311937caf574a34bd59290b0733b6ca6290aab06f33bc7d9583583fa5ebe05897aeb067578c6465831806a499abd6d7ad2ca160be3ef9802a4f7082493d582d852e525a917c299245d4df64aa85650ce64df29c2c7b927094ec69ac93b0b01310fcc04508b93b2422ac15c52f222960a699d93391e754e660bc9398b04f59ecb3658258a6214bca88933b30471bc498058218c464e4432a581f8a9a47ba7e2d11b11fa46f291ec95f122a48f27ebcfd71f8960764af856f2ff54e5e31786b9272d606e31186cb0d5d48d63809234b03323f47905817a90a4c54bba537da11627649be5571aae25d62c0ac9c523795ebe144816f2f5d604e7e3929cb0233234c07cca32e05603666892f4b0171104043821eb01310eca5c5807903618dc2a685612d615a56bbf97052d2a4bc4a4396c6b00b34ec97d5803ad0a5a0c38394a4b00331acbfa519581ae0344981808923295ffe3fb968aaffb0d6ca4257fb92be24843859234af3b2e8c5d58fd52f395fe66708cf2a86350c4bbf57f796fa079c5bf57f5a29e5dfcb82917f19024bc2a4fcba3251e5b1cb7c949eafe70824bf65365923e4d92bf8c7df2d6a275c91657ef811a534abf6c95505523fd2b77cbcd179e44e4b775185a30a2df290bd2171ac15e060bb9780afd735747c78d5eafd32464a0952bfaab203e27e5d5e528d542163d287f9210958666f08de32c3148ae7518ea7245559ae754863f2cd54ace9598fca9f1b3e347e552b5a5664ad27e7cf8d2569419e8338fce9faf419c7eb56ffadfe4afabf3d6ff19955c0eb7f8cc89ee73dccb8152cda59a5c0a7efcbf11fbd5c065c49700a4cb49944b0572d8b3e5cb2bc0c1f12f015d16ba28950ae975d2c4ac56c1840a5b02b72d6e512c138ce3fb8957250e0144859568fad1e2572a24cea32891538e29194e29fcf37b47f354a59d465292887d34b221d5d064099740ae131894b8453bf8b224efaa68c37529a138d671a8e32a907520c4a957e58c6e204c2b693429f3f40a47cf4fafa9663eba7d4d0cf1f513e9e8678fa6adef433c4a784d0af635ec4b7b56e39c565b8a932c4411fca49928a8c0350206073c02291f8a5df4bbc8a8573da9725cf44b557c98b565f22bf1c9550c72140c365905e9f47040c7d157e1888258b2befc20300f6086a9bfc4c326fd5f7603d927aafb740a4be257d99eea03e2a92c9550a0a5492bebccf319a2337abeac2db244d5f4e7f780f8afa30a5c14486a6a1f301fc87c575581165d5293ac6db24e95a7e0b7969eaf9f05c40b68f38a93f527c8a857b792aa248436597b6af9b1b2c31186b0af9744fc70e91e4ae3b2474b8e57c98d96188c35256bb97ae4a32bd8d7b12d755f1e6688cdaaf733fdc99897b91e7d3f768309684a5234a447ee57c592ba223437c90e4af871fdcab557c18ff65caabdfc76709921d7a842d08512a94e7666f91af19e656f46a5895f12ba34ec86c939caf7b42c47ea52efa52a42bc97757bb8fbe1f5abdcc7010dee48dabdbc56f288d5ed613a827b227d5e56bca97849fa73f4cb805609ac125c02b82cca12e095e5644685b32f295e2628b86cd2f115ece7ba86acaf635eac5eb56d792a62dac9f29182a26f33cc64495bd193e3d9c89b96d6a803255c3ff9400af5f0a9c14052ad84e21a92b0ad61525595eb67a68f6eaf5746345dc57a3af464542bd4c2a901e944deb8291372b515a4eb498954af4f383c06751778d9a45daba1c1cd2e855e96af28d549f57433c7d557a3aed64bbaba0c6252e815e865ab895112a62dac9f2977aaf3f3224bbf579dadee42bc5eb579b8846101410d5799816609fc3525445a91e205ca22579780663ce2bcad11511095e4e3ef87ceaf230974901578f806a47f2bc6cbef1fbd5e2e6ae968d1abd5e2631186b90d5555ce7069572af0f2e1cb8057859102282c43e5783acc6087abc0c12b292946168c28b7eaeff327cb82577d8fbe54443e7577ba53a42c2bbcc1ff04063ce2bbbd2870fad5dd68da8734aa8b1474aa251e9936247a2bb9c63b2af5484e2b388610ab219cc9095771843a267c10f576f83fa2f8abb6d0b117595dae8588fd8a5e7325464b949b0eee25b2b64d6c925e55da663a8c88aecf336cbb2cc9f2e0a3312bb1cc950642325aa26d44d2e095ade37c96b6aec35af47a79548a7972df45bf94c11e964f2ab7bcbad2ded58beb6681f503fa2554365962eaebf3f745d68beb2def2edcab88bc12ded))))) (q (q (q (ReplayFast.packedGroup 6 0x5bbeb77831d227163e698791beb1fb03e48568feeaf73031cc5d53f986564fe2c66c7df24d138f67f78f3d011656ba9f0d3e11e7142b6856951a9c8f391c71e81c8b1cf0d441a45729a00a59229f0d7792a7a5d527c9cf9327c2402abd9c051211e5ecc07c588ba16642b673091ce9cb36274c385509aef254f4a844ffba792256ac34c6bf30d16156a59874f239d62de7ba98b6b1eb598c4aa58bb815e483ac01ce1d1fe95fb6719895ab14704fcc5156e18a5a5b82c79c961237e470cb6693c8ac633fbca2b5281a0c246fa7f1c1f5176d633e84a92c0ae2b5b34b8a55efaef24dd270dc2ad2371551eaa389612082257447e889f0df20f944ad87df22b2386caf7895a9c37014470d934b319e46fa70dc95d12c223f4aea8955055201443ef910d12be052c37c83e51c3652cc17082df2a5a54448308f3b1fc6530c7a194d32a5e61c4813808d03924a047c78e471f6a3fbcb1898f29c3757544aa895f12c2599c93b8e1b238219149875083a1be0c8cb315547aa8e1f7c23189c708d2257444f86f907ca256cc6097ff00a2420c4aa81f505525fb4c0198bb2a8e256c4ae87df08d2271c23197ff3182420cbf6889f0df245641f280b30a5e4cecc4a98f4b1773f8cc5d98552a36534c7309027011e02347fd840b1cb2438cc388fef1e7a03e470690ad2a793fee0fa895b0fbe257444f86f91ff6622c7a6855710c23fbc79e91c506463834193911b2cc6408c225972912d542b60a281c89ff7256c85b8ffb215a408ac45c7b931155fb64aa82a903ea01441f2895f202e0b8416f814b2fda5234c3890df0392410c0ee903306c2598a841c95b12ba1f7c841989b0f9d420e3ef87cf12ba62fc8414ff582e64dee98e81c8aa3f505479c5139979a2f3c89c96bd04b20c8ca8f4ef59dea422c9bd508392ba227caa387df0df245644ad852f0166257c02883e521064a1cc565083b0aa581ca88958526a215449a190e51ec22424231846f08d20f941e4908322ce1ad4356554792ba227c37c87df22b2551c1f2895d113e3fd41bf83812a7a0dc44af934b0df262544ad98c12ffe639cc7a554792c223f4aa3934b237e1914c70895aaa8f256c4ae889f0fbe1be48ac954712be258447e83e52baa25540a598ccb1c31f7c4ae86f931c21f5ac73c95b00a21f7c44f86f907ca626c7f198552a36639c8778733096e5ee27fac3e512ba1be47fa98fd0fbe227c4ad98f912ba256cc4d9792b1f35e4cc5f9379016663e4c4a8ff6b1eb256c3ef86f926f23fdcc7c4ff592be0f944ad8ff512b62574c7a88fd0c765fa2c7ac95f00a22574bc998bf12b6257444f87df0df245641f298f5315a4a1cc2a9607315256142a893431ee2158492e8ffb31793fd64aa901703ea0aa40a582e105be3fd4a46987121be62b48218e32b1eb02cc3ef889f0df20f9410198ad250e62ecc2b82e1236a63d4bbc58fdb182256aaa3c96112ba1be489795471cf6203c425960720c163ee9f496971e7d63e64ad8955055201440fa87d70e7a4a1c719985529a6425c19090271fde42dc7fd90e2b1ef1adc2ad91d8b1eb61c490758f3aa7a03e2c78c9050f6e5b628d2c2a9234963be2278363237163b67ba86cb29a6520c70a91a6b0472044c1150e78fee473a7e2c95d0df22584c46907f237a3f1422090e6b1d71f7c3eb562b852e58aac74c60723b9531637c88fd30ae5314259930f2ac94926b3e9248a6e71fbc9b958e792b62484a375639921a58e2c72c2df1e793c7e28b8ad0a24f257437c87350e7a449c2dd8f1f2bd225b2c71c56d2bb963864b0895d208223f498794b10f4a470a80ac9610c5e4052b1cc95d113e58e2931d0df24c63cf2a4cc6bf293141064ae889f0aa2208482058df9232430cc6ec2a912a957564b0863b2ba9636e4af814b2a5d6366c388f39009e4072a4cd4990d4d635e0eb8f3c9fe70aa47f958d5822e3cf2c69c3a3073a25aaaf7c52d0ff657bac68d5a92ece33bab15d62b2079633e322906131064c3cc2a9338a21b44344b058cd92c223f43ef931722b2517c40b86430c8a4184a58949122e956e6adc8960b19725acb31828d043d63267218218acb73dd4b2d58c79df6469ac62c1850d59630e154901c9f3714bc7cd5083b1821f7cc56873d2eee38cc3f987f90ef6420cac758c18ff614b43e658bf90365e4c40c9510b17b1f7c4ad873d0fae4a1c719985528de43bac38c18930e162ee8e7831b0ed24ee2c5cce3d1c8e3a1ac5bcf610bd63e1ac5ad34312b962ce35b903cb1635a245b54e79ae7a52e473c9456b15f097c12d8f3cb15b1f7c3eb58ab92aa0aa4c44534983fe4d229f7d3ef28865e1aac7c0512b1e0c94b9e58a9a48a5442c53c6c70d5962960a098a383ae51f2b47c1410391439e4ae889f0fbe3fec85590e730721f5c3d085572d1e47144af8ef51dd61144c50d24f24a627f44aa50c9a1923572c4fce55239d6276101927eb1375f94c1258998102035ac4bc5310a5e60a2c4ac95d0aae21848f05891b1222572b0ad5852c2962462ab98912389624e72f8e671eed498e0409262b0ab52ccc2a91ceb1233bac77a924eb11f3d5c8635355abd24d52c46c1ff0406469ac45d0ef1fee12dc399588992aa11440a5913ea91b2554228948cb10f1adca3686a6aadf2eacab79758a7df3f6cbc393ef2e0162168029300afa744ccbe958838fbe) (ReplayFast.packedGroup 6 0x64c4c69566d92ae23fc31789592cda0cdc7158e291c3e256ca7087cd12be4a1cac083dd052e1ae48e780d301da5734a09566da0c61f3aa7bc95712ba23fc1678e571caa18bc7a394f711fe18bc29895110a5e20842a9895b2cda427cb3a943512aa3cf47b093b129f553de4ab954d12b653844af967507ba53dc79e55538c5e3cec9878553276159364ab954d2c9940be714895b1f2e55b40599484b2771acc36386aaa9bb46d48bd54e3866e257447f8e5520fa18bc7a385312a2260bc987855329c65a347dd966d12b5439eaa690e70f99388ec958959010e388a713cf9712b5388ec958421080a103c211846f08c611a44e397711c465dc44ac8f471caa395c167895d1c4e5dc4a6e993b1bce64dc7cb895ab27764ec79e4e2792ae537471399371e7a55347a48047239e40bca4783e507aa0f744a9908312be25544ad89170ade18ecabc95529c47491c711921b0fd23a2473b993512ba37947a38de312ae469cbea93ff244e256c4af880f122a255cbb8968322e553ee4a9817307ca5be2713c95712b638ac713824d1c3a0984c60906312aa5a0c48c87cf01665444ad796a129f564ee71598f592b6418c81d551b8fce64e6148803522f554fe7b09252a9bb0a44a5e5173b26e55348b996d321be3cf489e94bd1c7639144a9829702e60144a6e517392ae011c8b9953f060a0c9c841896b04b2393489e9939201545ce8b9951b2166254c1ea856f31e964e60b98952b26f148c0598291297a525c79e59358fd240ec4ad545d8a4602cca2e582f92ba14c4a88852f261e154c920593390b621a44af83dd24113eee8688fbb12a63d849d8592b92b664ac72b8e55080a103c211846308d2271cbff8957326660bc4ae593392be50d41ee94e524125164bff895f1cae3954c99964f250e62b2c99ce572ffe255c1ee98751e8e54447408f610fbe5a0c4a985a512ba14bca888531303258ec944895521063daac98c2531fcd64be2b593b0b25b0a4486f9263025a4352c95c95d0842271c4ad8de51bc65ffcc17895712be469c9ff5929913a3a3ac93c7df0f9d640ec818960b24b254c1f280512349560635591ab2b01648e37c9921911a1cd27c5ca0f10fd5086a10876f1f15647e041835b02220332a49d4932b754fbe952895316d62dcc9f7591d975652245e38ef2b2373d842b7913eb03b257c45f981c9c33386470f921ab233255c3fb870b2461388e7158e232435645e14b96cd04d61a9ab5bd6b712b95ec67e892a516e65e1c5d691532f6242c2ba1d74312a14fde4a8859327ed645631691bab227254c8b4956726396446447887eb21f0824bee53b58aa64ed2bd5d28f2f555ea604797a8b21b2b94a119296b21719f4986590998d6614ac83c95723c626f4817567f92a241c42c992492cfa59fa924c9510b2641c49245905864e48027e2c7052671635e1b894caa7eb376c7f2807f242153065be8b7f298225448d0895327ea635a83dd0270a7603d2c48ce371c7e3a1a787c63b238d5596a9e9303052e52a4a38c0512f66425ca38512780a2543caa680f8aaeb258448a91c6adf3073c02490baaccb256c3f385232cc94a4682388f0af3b2b445729423293d3d466a094409d1f1f847474ed79dae3b647a850b19fa24a945b99787253a42c4bce8ba3251e4a44b7c928cafb359547fe5821ad9a07f49ad58eba9165cc2700c95f07ba59d490491d1239e380473792629c97256c4aa8919203242dc7b094b324ad58e6a248f3ab00b3ec4c028d62a02b12dca3f546fa8de49a49a5901506e258e44af589b8b7216dc39a5639ac722572934d2690fbe256c3e7989b12b949a61f2926928b2392cc755421a75e1dc47c5526992c251bcaa383010fbe1f3c05998eb250e49a4c7f89550c4601444af86b707ca25742ad890d0df2227c9bb91c528424ee4c10874709f63cfc4ad8f4d1dd663b4bec8ef4a8df51bcaba58e1913e615aa37d46f0a5e14c4c70895f12ba626c4ad546fa8de449ac70c37131c2256a893d12731d60f94725c95f250e0144298852f0fbe257482088fd0df2227c98793772a22392cab293b92a5a3c3c79f874729663d2c8f193f9028245549025127a8de449aac7d58f23c551be4ae895b3137551cc7592870a5a0144c4d982512aa3d1415491a7011e534ac76c1011fde4fe4c5fc2df23c5449eaa38301016614b42918961060614c4c75928731fe0f94bbc9127317e63b434c869f2b0a257444f87df0df21cf43a383e512c20c041819779250e449c4ad895f28de0504a2494b322ea257c2268449028201448f190e9240a563c721843f21a951be4ae889f0fbe1be439e87471e2a256c3fc928728de1e94a24546f8fbe257444f9857236a1be439e937706020f94a378f4b020202048a180d7204e022c14893fd234e61c479f81473122580c2ab8905121241ec74358edb1d662fc2cf95470a5a2584c75895b12be4a1cc3780510d5a63b41e38fc4b1ff257c02883e50296425c7d182a922e21144ab3810129a663fc79e507ba18e4762a37c05127f2478ca5982df28de3cf47f7914323f2409c98e81df27fa41ec8ec512792be01444aa814b212e3e8c22895670202596479e58bf8d6a1b044ae889f0fbe1be439e8f1512b61fe4c5f9126b2071144811590185be4822c7fc08f317b61c472358f992c223f4c7c573f9eda5cfa7b8d0292c55)) (q (ReplayFast.packedGroup 6 0x1a9c7e6951123de59247b0895523ca51f4b2f912a9e67021c923550ba6b614c4297951126a264bc8f796490d5a254c7b08955052e1adc0438051055252f4b06950b28f944c689886a70f9a436c35a8f3322f641348da8738a25744ac72095731c66472a85fc95300a20f947ba82970d6e1a44a5e93f1043e1f4c79e8fef1d1242fc7199027064e38344b598cb28fa0964a9f5165a2ca255a82ad71329d21b2caad5165884210148b28087248d4c6ec7f895124223d1c210840524fe23c44ad891512be56fc4ab87f7296a4c6aae0cde51bc6469cae051658fd240ec4ad55c1a7fe57044ad527f810e491c3f49682a42341f4872889f12b948ae14b821eb1ff63fc4ae58df92a63cf498e94a59c763a1a95ed8752a5639b47319656acc70c74b31590f811252f2c95c08729e6547ac7fd8ff325610842028423321e63fcc958421080a103c21189c7010e4af4a5298ff29fe021c14880b3292e108c20294f3301664ac210840f138e38acb71993712b639b4731962120765ddc4ab99072a3e0144b0c808f12a6409c4aa86cb31bd5296831977712b6021c831852f016614c4a79903b12ae547cb0c808f2eaa2554c9b863b303254ac72f8e6b1cce641c02889532976406295ec423080a63fca7f8291010e52f4c0584210f9e54ccb108e2b2579643e4ac90ed28b20224298852f29e6256c3ef903b3032255c4aa990f2a3d637ea5d9024b06360c479e5145852257f2c7fd8ff12b5458e4a9931d1e7a050474353b18a6214bc94155f18ab657c2941d00525063ceac7fd8ff12ae4ec483e992b084659ec8b1895302e64514bff895931be2572944c1cb263a3fbcaedc0832909637e29789530c5e560498598df29c6544402595daa28b1fdc3e65163a2c611bcc7f89572cf61fdc9d8907d0c5e40ec3e687e50fba432c8a285a50d5a1acc4ae9581261e154c82388952be145164ab907d2a224c2c4ae5163b1fe255c3fb93b120fa40ec3e687e50fba458c36986c913ea18bc8a2928912b9458ea88930b12b945162f38ee5228a411c8b158ff88de64ac210842331fe254c4ad94a512b248ac908992b00fa020c93f521192ba3d8431788ff205e257c908891929c625540a4951ea42323c440f92110c5e40bc4af8f6122ca052482a95632b014846a8f8f4324f64844aa9522ba94a25644e3846f276263fc4a9895b20fa18bcc958421081e108c91593572a3e487c4ae88ff205e4f8c9cb80b323561aec35987cd28ca22347da5397881e271c237862f12b664ac234846308461084c7f8953276252944ac922b26ae547c4ae902f12be4f8c47f921f20523bec0418101272e41f4a42835b2482504a80cd61924f6409c4aa86cb20314846a748954a57b3fbcc958efb1e7a54f4b52522b8c5e3d0c03e94e324f62554a74958112b952964e393b112b641f4c958421081e108c48194a512be0f74a2c8531016614bc91594590a5e14c4211992b276263fc4a9895b294a257c83e8421257a3d840598903242249ec044807d260d48464aa89190d96511c81396192422022498352bdaa3e052495e8954a457481c92b94b324564ea43ef938512ba54b47c7982ea457547c7a2922b1e75529648a915d105a20aca889554a4ff3beca8f58ff92b663fc1f293b10c5e103c21189c724fe257ca5289c708d2118c211992b276263fc20798c724fe257c1f2907d0c5e555cb3a8efb028e4d1c4ae9207205223fcbf783612482504abf7c0512fde23fc3179412aceb01444af83e52cea54f4a8f94a91c4959d6a9e951f29c6586481391cb296659d4a1a920920b24afaa52c9591206529448c927712aa397c0a5891912aa0f9402882a9227e600c9e454a591e220bc41895110f9949064708919248225548f6825331a55fbe48c97eea4ff18bc817895c9c4b01f4b0c80e3290963fe317895b31fe40bc4ae566dac32547e8d3951eb1ff256c94387fb00a264ac4e398ff11c22374317941312b963fec7f953d1df6257447f92d72fdd63fe31798ff12aa3c8447f895cafdf255415497eeb18f1f9c29187cea7634ec4c6393b12cda255c712927eb18f1f7c4ac4e258fd2108420287df248e389403e98c6a4ff59b44ab93b10fd264ac21084050fbe491c712807d1df6547a9d8d3b10f9d4ea604593a8a7632574b36895727625054c95927f1e723d14a88852f0a6218bcac094a512b61e943eb527f8a5e02cc298862f0842108c4ae95811fd649fa9d8c0b32cda255c21084230fae256c9d8895b2cda255c181852f0a6264ac21084052b9a3ce477d8e19011a2554c0c895ca7634ec429785310c5e3d14a88895d294a1e94ac053b1a34e586490889590112240c9a0895cab9b14bc298862f1fd62574ac0c8ff261e23c2c98cee9217a3cfc85b87011c953eeeb3d9818a9c73facb0c54f7ad122552711c70312b559b6b3687df2076256ab36c95b08421014b36592b884210144e3992b1c4653dca71895b2cdb256481d87e9010e491aa71c62f1bca378c4ab91a727fe256c4af895d205f23fca705163a2c623c2a7bc46f1c4618bcc9589591e8e1084202840f0846118c23489c720fa395472b82cf12ba23fca7b992b010e2562a7bd4f731ea0cdc81794e30a5e3e5c4ad54e3a9c63e5c4ad54f7a9ee37b4b3685310a4602cca88852f305e20842a98fef290a0cdc1ad895b29c2427c4af8fbb12aa) (q (ReplayFast.packedGroup 6 0x5464211842112aa5f7404398ff12a21014207846f2a2a164cc3f954d31e952ee4ab87f72cf652d49238e69297618ec48c93a72a7a37cc7a196192752409c79e91cd23963d2438190bd1e764d449e054bb9fde255c4ad87f7296a021cc7f89510842103c211895520aa5f74a9e8f3901aa034c8da8031052e3cf49b5895311224122a75c0872a514e9e4ad89192cf61fdc7a28efb06b242a48e68703274d37ce7f7895b0fee52d4a9e8f3901aa034c6f98031052e3cf43e68e1f06b214bc07f90a91eea1c0ca755055881e108c77d8e2d1c5647b2c3fd5a7052e4fc2c98d3ff1e4e108c21089552fba021c4ad8405326237bcb108efb207661fac98d31b274a3c9c059842308422554bee808731fe103cc988fef12a2035406991b5052e084c8f68e2d1e7200c479e889126d64152c3fd1a7257964c6211840f26363c9c21089552fba02cc7f795c33262570ca548fa2b263437c8f68e2d1e720134a549096aa2b25544a9992526d661c479c91a725323cf282ad04912a53c9e04393ff0842101479392470fd21f3c4ad93ff08424e9404384051e4e491c3f4903b08de63fc4a8909b2a56570c98d8e4b250e1f5a84dc9190c76523c1f283dd12a6257c2c9856f21364152725c087084210142078423138e392c6f78e6d1ce2398c95e8efb2412478c8d3805124f65864a8a89529c9702cc4ad891908de18ec04398ff12a210142078423138e3fbc72589532e365a24365829727e2602c79e98f51e923e8cb0c9579204e64c2725c0b312b6246431d80512286409c70f8f3d1e9203e484b90591eea45f477490bd216e392c8ba856d2a21624e7a490bc9e4f11bc31d952b274a021c4ad95c3263663fc4a8840f08c611a44e3907d1cd20cdc7938fef312661fc29880b30a5e1f2c06990fb051a5c6c4a9805129763dd4356859926a252c4a8191752a0e257c82c80fd12ba39cc44f98d323c152ee4a980511cd23fbc19b80b301aa41f44ad89190c7656bc8138e1f23963cf4a5993331c0e41cc1e285a12cae59144ae930b2a21624e23798ff12a2256c83e8f272636103c4e39893297654f2c49d3a52a5639a47f7846f31fe25444ad907d1e4e0cdc04395c327fe4c6c06982972e36254cbbb87d72286387cc49587f8c764d6c7ba86cb12a60144c3f9126aa57021c4ad95c327fe4c6cc7f895108421014237952b243241f43f4903b12ae5c7c79387d712b6246431d8421010e101490c87e92076255ca95907d31fe254420789c7250e624c7a581011d16620418187cf27c214c42978f451c5a53e2c40d4bb2a7a4f840269881216603f47ba90271dd243bc9dc571f92ae1fa4210842312aa3a2cbee8efb234e3ce4a9e804d0fae4a1cb8f909707765ee2a5dd07d12a23d14716889122b21f3c29794f9aa2245d4a585893a50e256c48c863b2076255c83e98ff12a21084202840f0846271c77d953d3126469c9dc927b2c324fe481393fd29f218ec02880470616254c79e94bb203153e6c3b99071e7a3fbca598f4901f23dd482d589392ae624c95e94f8b1274a1c4ab907d312642cc79e832b277152ee73594ba9e4f18ec1f283dd12a6257c2c990552e2653a47539502a20f441c4ad550d8fee641a799cf3930e250ca9d2c5230fce1f3ac7acfef31fe25442378efb1e7a3ce4018803f01ae425c14b98f4aa53164c71b8e412a520a5c35b821eaa173fbc87d565d8a46461a700ce371c7e51f2c66c95700a2534aae1d8c112b544c6c60895aa1c3379c70f90e0a7ff4c6c9ff91310c5e021c75195c312ae18ec4aa86430c8a1084202840f0846271cc998ddd015e0c0c02687df319a620c37696070fae425ca5998551c020eec06298baa2634ffc321951128b164ce31d89550842103c21197dd1e723bec716824d23d9570eae190612cf6256a9ffd3ff0fbe581c3eb895b0f4a23c447e895ca7ff4ffca2c58f5ae362552ae1d165248a1e3481d895aa2cb1c0c4ad4e0192ae49ec4ad91a72a0638029ffd51131fe41044a85109a3de3d84b8996492d42254c732952ea63763fc4a8846f1e8e4c6c88493ff1e8e190ca889458a7ff4d6c8209510a21363fc4a8931b221237947a38de30842271c9ff931b2ffe256a9ffc95724d2469c9ff895312be5554298852f2a221a64c975109a212484298dcf4731fe25442108405081e108c237846308d2271c98d88df22ca41f41678e551cae257444f88f911e6570cc7a907d12a2257444f91e11cae3954c9991310d36164c4a983e512a60144873895aa263257447988f912a2227c72a82cf1e8e5bcc89886b50d221f347fe895aa2631a9c8eb85310a5e54448da963b2c8a3d844aa91ed21be084ca7e58f592ae5bccc7a833722621a6c7cb895aa26344c429880b30a5e5444348963b23ae3d84b50965d27d9570e47f935b0a4602cc297951126a247bcb7986ad2d420a5c4aa94bd21fa583470194fd06b60cdc70398cb31ea570cb2b5165a636237c6f28f471bc663fc4a88421080a108c23789c722ca469c9ff97d512be542c4e38de31bca45948d3842127fe257c4ad97d5274a4c6c46f88db1e8e63fc4a88405081e108c237846308d23ccc4af88df11b6164ca868ff10d921b2c793951112aa46aca8c8297010e1b04c0590fd248e09243f4835b12d654e43e94f338b3e54ac79987e912a60f947ba895b06720d6caab8051217e) (ReplayFast.packedGroup 6 0x14b429890291ce663fc4a88421080a103c211846308d2271c2a8855b261e52aca8880871e8e54b4c3891651e4939cec7f8951250e39ccb4589591d1220c47394e89a07215444ae4e73a50e1f34a88882f250e1f34a888f4730e2620c4ac94a931fe25442108405081e108c2318469138e40e4043895d304e40a490c855b2a5a255c739821d1c9e52cc8d383e51d1253944ad896b1d02541a718ce3101fd609e20290392052021c21198ff12a225742ad8e4f043a1544210840f08c611a44e394ff304e4a1ca5487cd2d16432c90c92470a6202cca88911f20fa4a0c7a3952d29463ce4a59956521a203a4b9c96e2b04f40e4c7f895112ba1544c13804b1e723d1ca888f9712b5609e4ae846f31fe254404390390aa2156c8148423080a08747278e272efa10842318469304e0934154932f318623f441c895f2762536ac13c955304e101481c9029010e108cc7f89510ab61544210840f08c611a44e388fd1e4a543c7119510b04f427c4ad57398062515aa55d03931fe25442a8950f2a22388e711952c9e4b0874a69912129b614c42978f252a21389e2108405081e108c231846911be18ec4aa936b1c4e0aa48d383e500a23e1cab282271f7252aca694e2792ae4cbc0258e272e723ce2997d8c312be256c9979826b19b255c0288fb922426332836c7f720761c0c8369244a08b1fdc8225309aa7a3ce402597d2a30f33c4ad458dd852e021c10d5039810e40e2a51d16529454b5e3ef87cea073108c20298ff12a24c6cc59895d31fe254481c895326361084202840f084611bc96b810131ba38ac70e906326d618ecbbe87cf01665ddc8a152d7a072254c98d840508464b5c77d98ff12a248ac2cc859d0b42227c81c895308421014211918711fe4c24a7192111be6543c297941e9be74c24861895aa30f11bc2028421230e48acc7f89510b3a3bec6f985a12072254c2318469221214bca8787cd26b6649c29e94db00a2255c7cb895aa213101498d84231c9e3becc7f8951245616742d0889f2072254c8c38421081e118c23489c726a23d1ca96953d22ca442429695f912b544268848e2301e203a4a5497773106586490c80d52c423ce47448e73236a00c44b591db1e7a0f5c0f094a4a213559479252d7843a23fc984909b25ae256abbec52d0f9a14f49ad52118b32012c79c8f4724225444bbe916b248d536e3e6928712a61f3c8af90632c42491ca6d9109201644cca9e95731cae5fb2711d165081e108c4e38e232966255c1f291cf234e58644ad905922e955964a9928729525ddc3e690632c423a24739896b07ae402c89995011e793c96a9694b31e8e54f44a980f9221237c4792895f2ab24342884c0f90206254cbe998af07ae52e28b2c05122ca255a6f9c63b20c21a7c4aa8f472aaa457c859522bb1fe254444f91d7096648ac46f86450c86507a915d18731fe254444f91d7236a4c6c202840f084611bcc3586ad1f9a3dd4915810101aa637470e8df301f548ae23786ad1eea1a9c7e6986b31fe40e44a9918726361084202840f0846118c23489c71df648ac7ba852f12a2227c8eb84b3236a476488489532a5a52ccab28e491c8a38ec868947d1f8a3d72884cf750a5e254ca88963b1ec244247b08f7512a649ec125895b260a551c81d94b52c4258c2884c9552fca4424b50895f2a5e0e0c7248f3d008a44d2915c21d26124f244ad58dd843a23fcc6e9308aacb54b4a598f471e4a257c868955901aa1fa4ab287d712ae1fdc4ad4f258dde3aa4a81895aa26b077c8ff554792a6255c8d3954707ca014495e913523fd4c1694387f712ae469c1f2805131f940e68c3931b31fe25442108405084611bc2c9923d3122255493d824d12ba227c81c8951113e164c31786b71eb24c14a8c88ff2612537c7e691d90da614bc2e8963b0dde211c7929071042a1f74b148f150fad40e681e824b2072476482484b32c66418435386ad0a5e1744b1d56339df663fc4a88421080a3d1c377952d31ea3ce4a598f3d2c425ddc3eb93b90e7e58cc4ab804d320d63d66f58efb1e8e54f479c98f5006252a49945891ad1240f4b8d5523a0764af291ed31b080a108c10e923d08de63fc4a8931b0846101410e840f0c5e537ca918f612a3214bcaee88db12ba227ca0f523da612257284dc95505523feac6ed5a512a6256c84f98dd279142ce12594eaa61318bc9845657acae42cc023804d1e7a0b6c79c51878a46461aa75d27b2432491c79c8e691e7a00c49944df3a50e52d29d3c2a92cbd569635b971b2b4a570a73ac0831bde11bc31798ff12a21084202840f084652d490c8e1f1c56570c4a98e75274e37caae1c6b70c5e5c6c9828f7523d5571e4ab83df2b8d4c6e98d98ff12a21014207842308de271c4ad95c31c6e390471f91ed12ba18ec79088ff29d6254c84d8e371c8247b44ae8e4329d6254ca9797e50c763c8471f8129247a59ec4ae8e371c8247b47218f4300fe54a44a9952f0e165f94c14523d9e72012cc388e01241a543ca4783df276220d491e509b92ae426c028989123fe61c42d08f7500fe48ac35655c392b6570c9ff931b31fe25442108405084611bc9d280872a5652eca9593a512b6570c98d842108463c9c4aa97dd20aa0ef4c985055a0aa3ce402695150f9a55347368e632a19545682a953d084610844aa97dd31fe2544207846f2a2a)))) (q (q (ReplayFast.packedGroup 6 0x55347d1953d2f3250144af5157a3d6455ca9e8f39009a439c02683bb07aa62ecaa69097020e030cbc150e79be2255caa690e71cc2595a8abc9572faa61d416783dd12ba2564b42895ea80b22cc4119404af33255c1ee989185c2473aad2c46f31fe2544a7189530b2661a4a628957084210142078423138e3d0429894df29d2436c4aa965b2fba3bec79c91a72e3647acab4c957008e5164aa6895922be021caa192471caa641ab8dd7d5059e51644ac529192b611bcc7f895129c6254c2c99869080a103c21192911bce37b46f7810101025c6cb4495692b495c6eb2d971b0d962464c4882972f3240a493180d7043e46d413092551eda50142e99156a523256c23798ff29c625444a9929112aa5c6c36586c126b662b423798ff29c625444a9929112aa5a24b8d8405084663748148f6d207162b6c568958acb737bc6f68de712aa3a2c931965b21c148ae94d958d254e58ce8c58cbca523256c23798ff12a2538c4a9859330d249f4210840508465f744ae930f2522021c81c90290aa2156c10e8f3b049658ca948c95d261e256447e88f120825b6479d87a32a5962b6c5685930a6214bc7b696550fe61ad4349929111ea2374bec51eb92aa437c79e90d51c6e47b2a62d4c51f2e256ac7ac24b31ea437a7f8c6431fe153164ad94c512b247ac043922aa3d753144ac846f0a461fdca5a91eb1df602cca71895331fe25442108405081e108c0439247243239a491e8ee521662554a94903aa47b2564043852f0a62538c4a9840508463dac91e930f12b948aec7f895129c6254c35b89590a5e14c42c9895d261e156c9154ee5b1fe25447a3951112ba3b9485151eb92b211bc29180b331fe2544a7189530b261084202840f0846040404192ff24320a5c7158e1f2e3647acae18f6b247a3dd447286aca98b5ffc4ad5269af625d62a71d8ff12a2271ca71895924d2255cbff895aae9725643ef895d11fa227cb6c974b298939ce8da91f8a5af256c3fb90a8a9c7538c3e6928708de63fc4a892d72a1e39cc6f18de11bb61084202807d2a7a49ec4aa895b0c7643043fb935b12ae1b2c1f280512fa64bb4c7f895108de43042108405078a168495e959f2a115f4ebe996210f9d538e7398f430842103c21189c70a6202cc7af807d29c649ec813895512b618ec8359121250e4734a658421080a108c82c90391dde418c3eb54cba4a63d8477294cb1e754166987895cb1270a3412c821e9ddf3de47b58eef31265b4a890d06b1ce6108403e927b12aa18ec211895b01663d7c81394e31bc663fc4a891211ec2416481290190d221a6c72587f723961c0ca8890a312b9392e291852d016663fc4a88421080a108c4ab946f07ca0144a388e4b1c0247d2725cfef1c963b7a890d12131fe254477290a312b944862118e7301663d7c81394e30a623d0c20789c71e76532c739895b0fee255c1f285311e86103c4e38f3b22ea54b44ae4edfb0ee486a772cee51dbe40e2835ce73084201f493d89550c76108ca7185311e8656044ae54cba022472ca5994ca9ce763fc4a88421080a39cc77d810120d614c429180b30a5a14bc89093b10c5e3bec6f681811bca108c4e39285268e487c4aa895f1ec238d4802984120724574326925524a63dd481395af2286255c9438e74a2433bec0418421080a108c890506b81061f34a87928712b6555c3fb895700a2534c70f90630f9d39ce0438e7320d611bcc7f8951080a108c31d86cb312253a49ad9029263614bc7b6506b92b611bcaab8405084241ac4ab83e531fe254473994ab234e4af4028840f0846118c23489c712aa0aa4a758fef2c9a41ac4ab98ff12a239ccb2e955701664e9c29882a9080a10841f294ab234e4af4028840f138e4c147f78f3d31ea4184a888f332cce52cc72a95c11c61599eb33900d0aa22572b26d1270f9a5464aa6964d2a7a615471994d31caa4dac81395c12436491c79e90b71cee0c9c1ab98caa2434ec4890911f2286418cbbb53b1a0524c6c987895ca9d7255415490e2a0d739cc835895b0fee59ec865930f12b941ae23798ff12a2597483594ab084210142078423138e40e4814989112b6255415487f720763e5ca5a9063248e41f4a7587f7117e1c2c48a93b12f7e441c32193bf217953ae4af966722e25234c448e551c923874a755529ae366244a94950aa0d763fc4a88405081e108c23783df037206ec4af906b105620b4a888f9712b541ae81c9029312244fc4ad90270fee41aaa55d8ff12a2271c934968b12ae1fdc4ad4e73b1fe25444e38e7324d25a2c4ab87f712b539ce2378405084263fc73994ab207223944ae89512efa208440f880f2a22257ca8783df26120f14c3891650f9a1fdc4ad516592ae0b84b2653098f9a4c243fb895aa6130f7c4ab91a72c9a4af41709308a957021cc7f895112ba52ac2378423080a40a42ad98dd13ca459421098271e8e389c1e289ab0b421a9c830927f269e12cc83e8e550e721d14b264e27a2ca2574a558405205263fc4a8855b0846393c10e950f0aa239cc2378e272efa63343fb895ab04f101481498ff12a2156c2118e4f043a543c2a88e7308de61c4713977d304e61c4c5990acb04f609cc66c957234e6332c59c7f712b542b679c804b2efa255c8d383e5215a40a4c5993091dc23dd4a8786ad0f96544477e989aa2cb1f344ae94ab8a5e) (q (ReplayFast.packedGroup 6 0x5a7c298852f2dca4c244b086a131f24c3c8e38959010e25844af814b07be43144ad93c9237e437c88d95672c420efca9154ab81664c62b72d6e512b95a7e0e78045020600d482191f8adcb4c244b0900512be052c1ef86a101665b94862969f04de14bc2988523261e63e4ae891bf12b241bc88d8e4b2d5e498ca5583bf1cba504479c808f1fd25ed2b4fc0b32d3d4c26059846f26314016802846f016605ec15395eaaefb469c8ad50058d4214bc4b08531200a55d44ad550b9a9621246a653bf8fbe615ab7cd6d1291e27dcb7c52c98112033abcdccc519c24b1c8d792cf2f364b228f4d1e9227d57c6af8895cad2b5dfcb4a876b19295efead48e77b01a33c29b5c6c720d138c6043821b27b611048e155c18b3a4d3ac0ac961302a4462b33c7cd2ad61f5c05987e92bb5592e88d964a9e673d840a5917ca60b25449a891d6abd70a0caf551e784ae479ab26c2a900a20722a75c4512921576e7f795db1e7952ae4af814b2ace1144a48895cad9f3aa475290292c762572a05c1732815463e7e8918ea8ab07bc1429454a8c7518cb678950a63746ac35386ab12a63dd40288f870b4205d44a850c5a18a257c491895a9ceb42bc9ec89549ee73dcc5be92cd29422d5c5aa89ad16fd5ec64a885a103213e968da8fa4acaf595c4ab58edb1da255aa48d49112c15eaebd590b0b25f3a84c9758d9b1b2254a7e0cfc12f61524e6ef9492a2bb257c4aa814323da39249f157299d425ca2934cfc124d14e069c08950b10b3a9cc42590b9e6e642ac61d8c312a55be6b7c8952b1af635c4af53f584064fd277ac8111df5637635b98dc9dd73bac77a51a5a34a254ac51d8a312a548be1ae922eae3b22f4b8e56d9adb2256292dd48f118d52561bd8207292942364b0908d24b555deabb8954b08323bc4b0527b865e49ea7f8c5a51fe14ea605693a8a11725548459254a0f73dd483d58f1b1e22562c2ad28730a961963439864afbb07ccbee5415860650529cdd39b19cd495e92b93eeabb357644b04e359bd6379ca6053b19be237b4a605363914a4d8a76fd1b5019d47d645892a09c97446c47f96f329e5406645896faafe35fc44ac5063902e55a29cad3951fdd416640b95d0a35346a44a854cb9f6633bc678918b197a4bd2890c80f2bb13c3e7878960b10f167cc4354c39e9a46b2bbdc905121225b2835d06b12b1463e8c7977aa9235244a618a0d238d4a069408960ad5745a46ff96aaa0d711040fa8959010e491c90c94bd1cd2498ab62ccd12d89512e6b08d8f289554264af9209134e4812afac3d12be95f4e4ac8087248e43064ae881726215b0ea8996c2abf7257469d95faa73733a4939939aadab49cc96091af259e33ccade953b1aaa359484e8fd7232e3ec46b08d511a7e56a46778cdb198a5b54a2655fb9a7e57eaae1ced523b954a60b98950abf7257c6a590d92bf53b96024900aa47b254c153913a9dff3bfc7808738a1c3066c0cc80ceb15b06940d080ce9cc3040497f5625ac465894902561f859e587aa67c959088a0d54a6751e7853e042c8f35131a262257abc1ce2b1c3e091a6ffd1691bfe3e1a873c6a913f61a927c5cf8b1101455ec5b965b935247fa86dcf611f0d5806b008960aa335b3431d862f21fe2552aadc8172de94fbe9f796089ebb3e5c7ae5123a2462552948c9612c0357545069472b1074c3c4b055cbab963ce293dc07d24f563d64af931f22630b7cb2153d78b3e4f5a859cce1258e46bc96792a320ce465c8a6979b9aca3554a9d95bd20735f1c67a500d8aa24032988d11b08824722837c1ef05064412ab4c88d2239495ebc391a12c115dee5b4895312a22d548d0977aace759cc92b571b87a60f6ca5c55038dde540c4ad510b8b3e2542aaac0d32c4a3fbaa71ce010432391471d947cabfb0a1422081fd2bf963fe0fe8441297949ae899900b24d63cf288fc7bf0f8e25b2a93c95f08a2549ac99cd4d2bca35547a84efb8dde4c02c80cfef2ab26402a62c80f12b9569620284232b4a18bc31d8955298a37746f28efb3266447aa62c46f2b4a18ec4aa862f298a255cc7f895129c6254c2c98421080a103c21189c72fba469caaa80b32a7a442c7a390612e3647aca7f84b32ad24d7414b86a912ba227c837511fa23e3a2aaaad555262253144ab83dd12be0eec21195a50c5e108431d89552fba469c32188e5080a148ca888f471e720134c5d90392e42256a81cc959010e40e48148f6b2f36093406590b2a62311bc211840f080a63fc4a894e312a6164cad2862f0c76255488594c512ae1084aa687cf262258848988fa323d55556a62895708465694210863b12aa5f748d3864311ca1014aaa85230a5a54447a38f39009a63d44ab8f471e7201348d39883257963d621195a50c5e108431d89552fba2394a6294e312a61014c418959010e40e47b5824d31e95556a628957084611bcad2862f084218ec4aa97dd234e63fc4a894e312a6164c202840f22165554ad2863b12aa53144ab954d22623e8aaaad1eb2aaa4af2c41d8832c02581aad2d4c512ae11bcc7f895129c6254c2c98421080a103c211846308d2271c93e895b2b4a4a447528f431d4e14bcaad951921b61b2c4aa965b1df6469c8ab94c508de63fca71895112a6164c93e95a5252214bca8c8ea51d4e556c365895512ae3d0c211840f080a596c77d91a7008e) (ReplayFast.packedGroup 6 0xd8c22a919e9c1b523c1ef9784a257596c7c350bf86e2536aa9cd2b718d65272afdcd4b259e57eabdcc12d2401524e79c91a70066524a877c31f2cc553e601a80d8b103254c5b491a12a195c7ec8e978ca78322343778734ae9f431420791c6aebf25544af837122e1446688c89c7204554de0b99536aa2b00cc7f256b18c6e5ac2801cde71bde5832765cecb0e71463e8c78fd8ad575aac4a953d9a69643142089840a61b16ac732c8b3110d405e2d5961aa987530c9cd517192a6257c8b890171cca6222770cee119cd53d64ad870b29e9396e72d8e572a094ae694394a92ad65212992c959065e4c929a4c37b26915e460e5812d2f214ade95b92b92b2632327f1cbdb1fc62f1291ac95f124248d488450b980a20f948e7529d9fa24a72711c14b1c45642e3b28763321642e4986568fa5125a3caed53f38fce4fcc9ec9002ac13523c45988bb2ace255c98e964cac5f2564041834d06b64852bd0cb572f4258bc56894231fa25824a8a975eac5f58bcbd0587f8a461fdca5f57a19fa65d7cbd08fc71fa22b94568987f12b5400e801974f27f561fe28b87fb297d53b64a9814b29d949f62d5927ca3ab257437a885f23a95a4eb499758aa1b2dccbc3551583fa5b342d5927d2c5e2b945689462b1a75e340fe8be2a3ab47544ae5475a69621fc443837128e95d7e0fe81f517c65d7a78bcf2d1e2e3ca44b656a9810e087cc0596a8aaeb203caba535f8d964d7a733c6cf275d41be297853120dd5b7eb6f8fef1cce4872815c96b2056218cc69895ea36740a40d491b2aa630224a98519990464662c98c29d054a25aab1bd63712b941560f6860b12a13c9ea888f96a477257c91d8a0f247d52ee3fb8703239554ae37e86eb29614e9645d9784a7ff2f145ed513590ce21b44b656a192ae31fc8bf979eac63258410294daa7ab23f49ea5547b00e3cfa7e2cb7d16fe183c309896cafdb1b1c3585193ad2e464a856cb6b12a625445ab90aca94b446cb799246ad6f257447e96b6a3e72234443541fa83e257ab55c13f0396577ac44c955029637fca4698891c3a5aaa720ce411c8a47ca97cd2f912a9593e4ab82e12c9d388e7118952a4ff49fc4a852259d8a4892c93c5050ff63c0a884cf3f27221404337541f8ace257c430880d247537ce4a980512423254c0a38e2387d63e1aa6dc96108a24232beac2cf2fa9607e2b1981ea65f074c30b8950aacb3bd479d54a399ce0d3c67456eba6960eb4b755583a5b23884ac157db843e088c88d97daa5070fc48dc4e8192ae32047b792ba9d13258432195749e4b433ca4785f71f0d47568ea89e723c1626e2ad85ce9dfb22347c5528da52a42bc94657418b625d0286dd5b520ee436aaf5d5eb12c157fea4795fe9dc3447c67450ada7ca42c2c59c7f70f996336448963a9dcb254c0e78ee4a4ff12e48eb4e27a18a246492e582792c2208caec540392a21adca01516592ae3cf49fc82df21e15ed6ade95a91fd33d9c7e55559aab20e6c1d094b8a87b0c0ca1e54118fca4eba925d22f07a225744468f8110fd4e3e9c79712b02f156c9825695aefe5a5464b5503af125e829e8c9f123b557ee6aa95fab09b254c0c4804b318556de66297ad2efd57d61ae95f4b20337bcaed539f81661f328b0c6cb22c13b4e92a8ed322f9638625998e0adbb2544b6e939eae432094b9055df92a645a44c3904ea40307d486a563b8b3e3e2ab8dc59f22ed464e9f49193298141168228956a0df3cec38194b0ad3f44549955491a722422aaf5c8172bd56116c22895aa73f25442cb8ed5273d46c68d68f4927355aaeb5581411e795b963fb97ba9cbb256c7fb86ff25ad417e298895b20be258472e895512321a842978f6d238d397682f89611cba257c4ad96e52956254c35080b30d4605ec8d889570a5e148c3fb94b505122574a48969f261e41bc8df80872e6207bc80390dd2bb64f6caa7846708da41b4b8d9559205243840d394b92c7648047b095dead3f5a7c4b055d1a61e57428d8c52d051246c41e0905f12c20a248d8852f04f611b423380b3054639744af83dd2dca1a844ae930f2ba252448df906f22365bccb0699012ee2559c11395aea36302cc0bd91b0a0bf5b04298852f0a4625744aa905f12b652ac4a986a10d4656dcc2686a30d4252ac4a9905f12aa2574adb846f02f652ac72e895d111a1a8c34e80b30d42254c4ad905f282a0a24b7295111e8e1bbc92293d10dfa0a04a81807d1ebe0384c0b9302aa07540ca8f584d9e76255c38186ef248956deb8995b7205257f2a81d50312be53441b883dd307652ccb2a888d110e22e4c268955262a1f943ee95db275e37bc8458f61240a487cb46924ab09b1f5c76487a53099540e220992aa1a7431448c908ca49740a48f0505f92ba14bc29891149cbb39744b0895b2956254c350869d0d4614bc29896c1216a2574459895512a6417c28089210ade492c8698f3f26621c0442c4e5d92ba203c72e895b0d421a8c2978531205e57f4b60902912aa5924a8195109cbb256c35088232ae94f2645d92a0a613021cc7f56e58a4602cc14481032d495a7e98795eb91fe46fa950d11525414016a1c8fe4a957256ca5580b302f6401415395eaa00b40144aa896128e620c44179510a95714c4297846f12c240144aa8f6d28e6256aaf8c89f2be140160f7895d02f640144af82a12956))) (q (ReplayFast.packedGroup 6 0x2eba946cf7317614aa67b992a8a59b4b345d7538fa59a2ec27ead2cd2551518ea318fd49fb3518c7ec4fdba8c62eb27e8cfd11fb54a967e892a49f8f3f1c7ed506da0da255ab29d653271d54aea958f3aa2e345c44aa5889b112254a7e0cfc1251963160c598c4ad9f3a84b6757ab9f825eaac97cea9325d53862c986c90d6a1ac2affc8b32bfd5dce2d59772a6af4d5c4aa521f8302487aca0d94112b549869308952aa6f54dc4a95465a8ca254a890d12112c1400e6f69002aaeb55d44b05927b24e256aa52c8fd294952fe29194beaa6b242ca9a4e5d9d663972af8d5f112b947d640691f4abeb0a54afa5059a0b225829cbd39712a5446688c8960b03f204cc0f4eeb9dd6255292bcbe31fa24a949668ae5310a508c92b94e12e523e34311978d201a5bc4a3194d916ad5e26572942322a55ca6a7097289e3f3c7c572581792a21adcc0b56f196d6254c57294232de140de5f18b6b1ee625545db90372f123e349f78ef2b15f2dac7b98fd329c22f8c7c6978d315e540c806571fa5625c7ab94cf8d315e5e3283dd78d1f195c7eb8f8f8ca573224443f4ef39de65e32c57cbb129114e962d593a4a60f25545dc90af255d4a0e7e392a4a01b2ec45d69180a497205c8b64f2986e2502ac9bc955177242bc9ff594992aa2edc8c693fea9c34aa45d892b09de72ec45e28ef2b10b2b94a118f90a71f3db49c756859ee62e8c9548baf256140de5db895525524abc958918d17462eba9e8d3d112a154a6a3795289c2338446fd8f38a02322c4ba8569598fe32244ab8c6b2d293f763f385230f9d5c6635b9718ad035a044a853f5a62a034a6f0cde127e957fe7b1948f12a647fc4d495fea2af254c7ba8f6122ad5dce36597729d7b257475e89571fba40444ad9037234e3d14c4b50379fba569481b895d12b65a144ac8ebd12ae14b4c4294e12de6446c29885230a5e203c80899490166625c7548f45326e203c4ab8ddf282a22347948950b26f3f9479c97d5326e105c0fa89550ada5f944a88291292e492c80682911d525bcc028915b25060f3c7c096cf260e5b4cc579253211652e495c907aa01b405c4a9593792b62574c4b8f45310a40dcb42895929c25bcc88d902f0a5a148c75e89571fba569480880b3326e256c4ae9897206e5384b79911b0a5a5a14817852f101e3af44ab8fdd202202cc44f85992fca40342a890a312aa254cb948f6100a20f94154961723ba47648da8297297a53f4931593792a20a44a4b91452ee264dc81498af0202387412b8e611fe256bc1ad8953055a43ccbbe5885a06e25744ad968512b2538488d852d205e14bc4078ebd12ae3f7480880b3084e0e041bf90f53256469c4a8889f312e3ca62cc900d0aa2254cb9491dd30e246d4add5897aa221c1cc4b50378c8654444ad87072a5a2572980d3012a216276b0895beae53255c7a291a712a60f94028972923de25547b082a9274e4f347c398a31e7a61c4b0892bca7471cc43eb50b9a172255a912d22527453af675e895cac97021c22094f29d7b203c4ad870b116222344438ebd0b6214bcc144fdd9fba2572941c2ad06c64a0a7eec95b1fba3bd4a8854f383fe53ca7eec5b12dce2572808d01112b2256c298895d30463f72bd4c0512f514046411807d1bb637847f28f431bc6256cca480b324f614b44aa863b20224a1c29887f90fe653c4b2587f70f9662744ad927b12aa18ec817895cb13b6274bbc9755204e40dc4a98f291f02167c383988512a242dc83e8791326e0d4c90d4f2992ae65244ad89550c76592c41194f10a6202cc79489550c76208c2b6972920524514c5a89509e5354443839885216e41f43c88f291e12486c3e48f79326e558c4a888912cfa4e049ca9470a023376c6f08fe501664044813989ca02349ec7a1994920223e044aa863b104601f46ed8de11fca378c4ad951129e2592c807856d2e521e2c929864d0fae1fa4bbc8eef243153e68a28291025a3cf47f794f8b29f3fe47fe87d69db3392486a4ed19da23b64928594d8e721cdc83e9504ac0b4bdcb02594b91fa2572ca4c91512b5651e7ba82a126b5651605882a32cbd501e0588fa2acc35984a0353cd92a6077c9e6535792a60a84102818526ad61b62cf986cacb7254c1f5814b318e0aa4028965aa79b254c15493cca43f04a409c8381243d650e3fd87d6aa8337bc6f68fef2a8142fe85f8960b28314143fd91ca9cef32f497b8e76b27f1a843e757ed8c461accbf65225a44a48c280ec5a10b264072c9ecd5d1abe21c4a908b7d16fe38d48c9974912a218448b9d3e512a5489e7789838b26b255c18f91d0ab9b254cb0981731d0d4e3e79d854f271d600e22092bfa23256941b88436a5e311bcc755705aefe5c14ac992f09c4b021ca5e51b986c60fa48dc57efad8e59d671a96972ec1631e4a9805107d653b2c17c95f05c2590a983d11b11fe5bcc10c52419d4e3a7c75285ab2a2245826fec59f2b454f469e891dca17b42f44ad4e059c0a37f4a3e4fb586a20d2cb09546580a241ca9cbc1731be237b46f483df22c5568e29195a2a49b0a4487f50fd810e43f2930d26113d24932982c9511d463a7c44f84b326094d5e4a9895512be0f7c8b850f9817643e2aa9c0b301621a92ab1c8a51116221a81bd027011e40dab9bc831105e5cdaa9fc68304a22552abfc95300a255fa8cfc2a307ba) (q (ReplayFast.packedGroup 6 0x4a843a9979f198a336c67795a933ee3d42cfec95906e2255ca0a99fd267d68064108f26b3ef5634c8492f4a1cb14bc7bc50918d6e167cc4d58b1a54a3f44bc38b5731622dca937c95924de1fdc84890bf2cf6477c865930ea12349bc4ac90910fee206440d95110f9942463fb837121a60f7c31197af2cde42448f988a7116e44d435986bb21ca241ccff536fa3aa4dbc9c899f6b3ff25b43ee87d6a26b47cc3a890cf0d5a1a9c8ab8eb90a5e5a7499c8f3aacdf1fdc2d893932cdd477e31188ff1e4149be1b8895712b2188cbf49415267f4d249ba50e58c46433c87285590aa6191c92885010a063cfc99f952b1d6a49ba872c6bb0d66188c87291df1e161bbc9c892510a023cfcc038eeb2a221b3c3e787dd226967f631197e8b3f72b447e894231fb655c4c378be2b31b3b14cc659f9a696205c846513798e64aec84a96b9334e4b0466f9136b3ef140492859f5a9be621ab9dd3770e6a3eacb9d8fa4b3e7433ca4785f722554deebe5937ab3e3673ccf08950b3df433c7b085ef24195786af08f3ab3db5ef4cd159eba19e3d842f79536b2d356f46628f6732d167a6b828cc4b3cf2dcccb5536792aa24849b3539d9a7633444ad9487235a5ab49609833334e4e72cf2d3af2115678e8678f610bde51f2cefc80d33be3bf2cf0c16f02ea439acefcebb33214c6610280b12631677686785dd03a642eacedd27b2a3d67663178960b34b2ee4cd28954b3af18ac2d886acaf3f1d243a9979eb3ab0a84ce9c0b105016746317902eb39f167c8735503aa064634c3354e792a21774a735503aeda540a7a6cf4d03ae187ace6ccbd301d672ebbf97e6a8b7148ca2d50a792aa24847b2941f0a06429ace4c0b301621a9ace3c88d222a21fa798cf8b11023cc4ce259b18e921d4ccd85969aeb665a2bcfcc972f3d38461bd8e10afd323fcbf459c59e3a496ace1d833334d6706673835719d166fe6399976b37b0e1c1c48f86b34b5db4cd259bbaeda5ef2cdcc353298166de32d865d239566d65d58ef2b3673b0c75f91daaf3f31fcbcf5733ae665632cbbd00d32ed5e6e65e979ab363325c63f9810a8431b3ca1055b5902656d2cd7c17320e566b60588be2b16762cc4ad59ab8fd21f5abc1d7831d1566a62d593c89ff7255486f8ffa9eb720047ad54c9a91e0f74a6457a392aa2ee485797a2b2df65bc69f55b799e640e493995b6b34f5144b81556fa15e55bacd2cbc1334742bcb5659a1974665caa7bd6052b514e8625b93a0b25f25448d08be316aa64bca7b979c9fd31fdca5a5015889a11244b54ed592a2227cb018ed5202a3cfa7d9ccf519de3f0c7d98fe8b1330404c4c51798a5a45e2a56c08729593fce7f98954afeb31ac8a797f52e065e6ab15c6b72c555746ae88960b23322c4c8c599f81ae4fd48da9856b33b37bc6f68de7052e1adc931599b8b6221facccd2870f9953261f594c910f9665e3f487ceb32b073c02491f8b32765245d1991ca11f02c48474f8d98e63e32cc8cf3b0e0e4ce2c97d42315a22b945f1895123422d54bce92ef2d122ee2750cea51d424cecc97582d92a23b5479f84b727a1592679d8f812c9159a67ba86cb2cd256baabdc6ad2af660b29fbd3f712a13e562c98f94a7ef1adc9fb545b8fce516acc7cc75229d663675f8738a44b255c912895aac0b581473b5205998a1f7c65e520b92be482c4e29204b317052c0a389551fca4a444ad5989889210ec95f58c99c926322cc3c3eb32d9474e44f890b0fca474acc2d7230f925eb2985c6ef26155c5e4aa97172245660e4328f3ea4a34944abb915724a56606a118f9132d65e34c3398d317c62f04bd78b551fb5565e6ae886f1abd3dbe7b79596b2ff61748aa96feb2fb3f44c408b56b2f74684c09976aade32da4b785979a3265daacbbd80f2e064556ac98c889f972574322869f0a623db4446887eb22364444ae53d385224f5c4a85099811e01447f780ad213157e629695f8ad231f9cb4858a1a4a262dcc5057018b261684a7652adad9a3dd49564fd19fa25e1cb8093d3253942ce69d8cdf258e46bc4ae8d4d19b640e485995bd1aba357c9f38fcb22aa65ba895d12b12a548963fb9224b2eb5b1ca60976ab2e75ef4b56975932e342bcc5a596fab5246c4677596d92a601441539132b2d75e1ca218fc6b2d35794a3559678fba1f62cb2d76b28863f62cb1d31d1e7a075cb40596186e60b84a1a595f92be0f74a84557f92a60a9cabf595dacb62542cadd2872a3e256c3fb9798a01f254444f900e9e1b3c247868738b2b31fa4c9c59579fca3bbacaac6b726b6497c2d09166b1ef63dc4a85663acc60c9c86f5083af1a54e2b31d6632105654e9c79488a223255c8d391111e7158c64b0846f2c61654691c87c50f823cfa777c45103ea600a807c4b3302d51c63fb895aa72b1be43ef873c9ef31fdc3e658b5976e5daa8bec9550d9645f27fac3df1fe93fc675e8e1d8c761a92a81c955177242bc779cbc130cd4fbe2d586a4af4f385cbd34fc79f8e5e1cb8093d330255bc69418b732e0262045ab9812a2e73f6cbb68b57234245cc5aa571fa5565c7a83dcfd5271e4ac4ca4907aa1b7204c86d4f91a5063e42b81cca52e055f9e65297e6adff3294b7f52b799465f9aaf1d5e3256d4036af18c8ea93b527495b4f8da93a323a7efcbd91fbd5d665ec9758ae532f145ee4f739ee6) (ReplayFast.packedGroup 6 0x630493d901705520f940b990bb234a54dc0e6977d046e43cc1b094d2b12f256cc4b83e512ae4b84a12895eb1371adc44f989ab12f625c970895b12be509640688b12cde47cac4bc95b12aa188c4ac92e112be433cce88921312e255c4ac942506fe0e04bdb832f2a3d5edea128d3b25c2257c9a58efb07020dfc0b993e512aa248464089570c4646345db8cbd12b22b4495290cf2f6e50941c0837f25c2257c4aa892112ae188c4ac952533d603ccb3657b795ca6214a1197af2a3e4ea4b0c978717c63d0c6689027271e41ecbdb92511eca65245b586752ca26604c8692bb2eda4254ab89833334e45049c88ec31d7e4d4467d8cdf258e46bcb288be312be67446c88c8112ae2edc4aa8cbd21b22b445ab985b18ea51346448cc52b6e56f491a8c6b2e45625e4a886b7113e156cbf299b3260a625ccc8832f065a61c4af0895f12aa5f94c4b855b113e24843119331214e3cfc37a87013052558476698a10c9e203442355e192aa188c28086753141429e4af89552fca188c853599192aa248422091bd26963bec8ea99912bc23cfcab08ecd1ec94d4635b889f26a2626a8a0cf4f22824c74cf75425a7ca4b844af99d11b2232044ab8955231a2edc67d8cbd12b2436456892a5111a31ac77a98c115ca6214a1194152f5e5e1c5f1938f20f66524cc095392d724254a128fe519a23d14a88937d1d5a3aac7618ebf2ca2603c66f92c7212259445f193e512be25544908c8112ae188c5db8cbd15a22d5c7ed957118e63224bbf95b7198a56f47b392352e46616c5b585e33036192c89e537d92be3bd4a8889550c464df491b86b72e1d48de4af8ef52a22255431190cf246e3a7c75d895f1dea25544908623101a5becab187cd32761f3c35288af0fe61f948ab9081210a48ea91bcef512aa24848678fa91e76578426c95611d9a4cc47df92511f4a4e4437a870127fa3c3491b52359cee56a4af295faa6fb25542f985ef0bee4df491a542592b211048de54f59242140ca7a5081a67a54d4840585789ea46ea970d2e112aa615ca12942929da5ffc4ad54ed8296433c4ab83eb0fbe22343e7852f0552671c7db85b51f0d5096c2b888d25c2255422890cf12b267e4ab496f510fe50944a8817529d9615e970985712aa42fcc558955217e256c317837107be25540a58451219e40bcab3982f1fe60aa4c388e2326f622342ee85e331ed62ae4ab895b0c5e0dc41ef895502961144867903b1f2e40bc9858f270fd2636cab398ab23da0aa40468e491e7a3fd44a8808721465404cf15857b0ae2562970d2e124de3e9c4ad54299d7251627d3c88d0fbe1be47cd87cf31825e5475c85f7338e167cb9d52e1a4de615ec2b97ff12b5615e44687df0df2255ca37998d30ae3ad47d284c125c23ea4ca1895aa4df256c93789510d6e156c9828fa723be256493794291f4d477e2cf90e5338d68069859a0123bd638ec719990a9773e4c8668f32a8530dc486983df0fee25442ad86b7260a227ca7399b30c46433cbf4859f2dc24394c7b99c91f564a8426c88a70ea24b74a1486ad1eea1b1ca418f4d29763dd47c990cd239552ee0c49374a8534454a1482a71f263e1c89990cd1ec252ecb4e8f3a9f4f49bc4a8855b0d6e4c1444f94e73366256431190cf12ae3e9c97588cd1e62505c0a590bf2c7e477c410984732a9505e4ac837121a6255c1f589510ab61adc982889f0c465fa42cf908d31ee505c8e986b70c46206440d91152a22140c97687cf28f61f34c5087dd054e1fe433b90c720e5505e9958f1d282e254435b86233392255c1f59429330e0a9cabf8f93337a433479986cf3389505eb8786ad0a5e1b3c92d8ef5282d3cc64a8855b0d6e4c1444f859f31ee671c798946b8a5e4cda937c9590c4649bcbf4946b12ae4dbca6d8f7f2cb54dbe65e946b26de3aac756965119022b449f297af31624a945f1907b271e6524bc6926f111a3b0c75f909116ae255c1f586232fd236446b68cfb219e33447c1946b33f93e0eab4887f16d605d494e94a72eda46c4ab88c6b226d51ae937966f21ca671c75c959ca6df49bc31197e912b2255c9b794db1efe596a9b7cad1254a3f548c68bb7255e3204311926f2fd236446b693e5197a256467d8d3b26de4d2c1bc837b1efe5bd45b58fd316ae4a749c7976d329263045e08ae530ce508cbd7953d256654e494a8be3212a5aecb639833289a669c6628ce120724b1cade92cb2a7651acad482912d5e3e0a9b7cbb712ae0fac640862324de5fa46c8888d1ada4f9465e8959231a33ec56892a5219e434c8468cd133fa55a4ccd96f510fe63045b58fd316ae3aec572990d271e508cbd7976d32924a545f190372ae26604b6395e33066513484a99a7198a42cc1c4936f3322625c8fa931a9f073344a618f82a3eb1944ab059fd8c4649bcbf48cd1176e32046c88d6d27ca32f48c68cfb15a24a94406881910365444a1197af17c662c4c6099f52f924e3c83d8ae516ae2dacca4985b24d2660463a944d2bc660cccbf9977198a42ca937d3e5197a463456892a5219e0f7c0b9888d1a7649bc7568ec11d863afc57d97af17c662c49c799fd099213142638b6b294e630c572990d23622edc83d994933025db4ab895e3212a32f43118cfb15a25fa4848966f1b222d5c8fa8cd130b635349608c75235e65dc66f8cf32b7a54ec6aa92d521ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb43e7961f0fd25a3a972c9571902256c6358ad1254a6214572996b271e46347f198d3197a4f945b5895f2cb62edc97299bf18e65b34bf48d91255a0fac89581412fda3f5495892b5293a4254a11895919f61f3c3f290a504ee05cc0b899f117c6497c6b6998b0d9e1adc5ab985b300233146709039258e5ed473b9723192e526c979984b2842241c488886d247226cc88f9532a14b1f3c3f48cfb231a2b444af92a5310a2b94cb592e52d9a5fa46c892ad07d644ac0a38141322e3f549c792b118d63f8c95a98d312b2429489d939b251244dc6b68371282a662cbd3895f06e2068cbbe8e171c1e5552bd3d7a72a3e469cb0f5137997a5d8c6689136a513257c95690a507d644ac0a3965b322e22344ac9289263a385c0578083263e45ec0d1977d1ada21fc40c8ad1254a6214572996b27ca2dacc86976d176e32f47ea938f256231ac8c68fe3256a634ca4e9095284625644af96cd1f522f8ccfa957116ae31cccdf985b258660046628ce120725ed46778cd119b538364aa8bb932a608140a582a931a64ad4a4e90951c1a08145f182a912be052ca118ae518d64f9456890cf0bc6167c0ba8b6b2cb6630c8d1904f22562d5cbd092ef1ada51140e78c73337e6004c298d91198a256c97b8ce127364b1cc068fb29c1b67cc8678e0d110e44ac40d88190be654443524f0781665abc44695db22c63fbc3f48f4b260646d49e087371e0e54447629546a5cb5e8435b97149d77257cb958957111a4754b668ebb0bc6167c2d896f72cb6136426e8fbf25ca4b9c9db852f2c8e1a6c88a86ef331a3e9499c8eff1f5e4e448458fad0ab23bac8f053b7a19e4754b66895f2f825cac4ab85e302ea256cbf483eb294e167cbd08ad1254a3f54c428ae532d64e3c9588c6b231a3f8c95a98d319f61f3c3f487e50f9a4a1c9db8d6d2c2e433c8ea97c115a24a94c428ae532d64e3c8c68fe331a63f549588c6b256a5cac2f1859f02ea5e84b66895f12ae256cbf48cfb0f9e1fa43f287cd276e35b49438d91197a66fc639965b176e0faca538b5716d6527484a94231a9a4f947ba827126422f8cc9d985b28ce60046628ce120724b1cade8f67259e5b546f5988b27363344b1156d598d62b44952988515ca65ac9c7918d1fc6634cbd099bf18e64f945b58b5712ae257cb2d8bb7284609c45f1985b30023314670929507d63f5495892b5293a42546a68cd12daa0fac0e78035241a47ecbd38147076e656ab6ad1631a765b52b0bd4832c2e44eca698e131c3e469cc4553b7a50e36446408c6b18e632f44ab895f2cb62edc1f594a716d65ae4a4e9095276e36445ab942315ca35349f296cd15a209c45f1993b30b6519c69d97f4a76f44ac89d8df329a64e6c70f976319a244da70fc95707d62564aed9163015e54f470f808333164edcb27572ba3aa2b44952988515ca65ac9c7918d1fc6634c63597c1197a5cac75c966f0a5e4a84cd88fd525624ad4a4e909527ca508cb6699c7295653649e4895f219e05ccc618be32ae231ccbcf8cc519c24b1c81c8753176e22dc4538b6b222a38346a68cfb2b7a3d9c4ad97e9226a364435b86b30d762d5c770985b30a65814ad495e51aaa4b54c99958d19a24bd2c36c1411fe95cae4ad87f70f99588e5b5985b3002331466d8cef2b5264ccac692f5311a6422b37d66f12b55556a428107020a25644af81d10396068c9449555245e4054b1190d09f5309c413c928921495f068ea973b2f82256ab9dc88d277e3ad43ef93772e76255c7d484d91f7e3e9435b859f28de671c2979714ae77223437c87df0e7a1d243a2973b10362064a88972aae7722349df8eb50df21f7c99591f30bc65cea925c95f249661b41b89356a9b35db47ed929716ae53645b552e187be05cc0e451d5a3aa4b84bdb895b111a257c406999b304a5e4a8eacad1254a5edc8ea8ec3111a3afc8488b571fa24e3c5bf92e112be405c5b5929d2eda46044a88ec115f63aac7569651197a5d346408d4b1a76521c57297892f5e540c5f198af2a7249a484a9833301e256c67d8ae5202e2dac56892691dfa05d475d9751115e20349b1888d33365d344ab943f1ada436486799d11df6677c6c8946d2c8e1f3c3e6979b0fca1f74943944d33664bbc1548bb92d46534aa43d8c112b54756970895f2f6e4754c668950a3ab256c56892a52f6e4b844af9017319a3f4c9c793e516ae2dac94e976d23023bf40ba880d111a5d344ab943f197a35b4ce898c115ca5e24a1197af2a062f8c92b9539212a33ec6408cbd27ca49a4c1999a71b22257c86c8d4b1a764754bcd9487289a5b1c94a8bb9176e4e74cee9212b36725544908503275e4942bdbc95b2f6e5ffc4ad89572f6e4b844af901733655bee45896faa3b71f7c855589792aa4d9c9098f7503a666bacd9c7df28de1be444693bf32863ad4b9d57b7af6e2544970895f2b5a256c4ab83e52f6e254435b889f0ab666cca739305312e2564970895f219e630493d82a9324a469c8ed934b06fe43d477d91d52a7a61c4a3693a72b7642ec7dc91b5250e605cc4a852f1e7e13fcc2b51dbb24a67448ed818926e9476e4a8855b113e1adcc92927b234e167c8eb91b533a262ec9ba589592a21adc99798952746476abdbc95b25c2257ca12989712ae2564bdb837f0702676abdbc95725c2257cce8989712b2433c846844b089e) (ReplayFast.packedGroup 6 0x1b3cc528f9312a22554b7093cd00a2257c7ba94830d6e156c2cf9681314a51bc4ac895b2bd60dc499391b531760fac31199c92fd240841e483cb300e66ac9254f93a0e63e4cc5b861d219a58f4cfd58c58d5a6314153996d27161fcc3ee87d6aac31adc2cf86233392671c7f1852f2ac2457c044828527d967ee4b68ffd1f0f1f743eb5807a50e1fdcc7e53cd92a225544ad86b70b3e188cce4855b2bd64c144ab91df279a25442cf89550c46256c35b855b260a255c87290db2d3a3d84c038f452bd6477cad6895f06e20f7cb4f97ff12b21fdc44f8ec72d023dd47c3895512a2167c311895b0d6e156c982895721ca436cb4e865b0cba1b1c7ba8f61300e3d14bff8cbd16aa52848108ad11fa24e3cca48fd525625b8457294231fb63bcc959917f18fe4aec84a95eb113e3b1c8ef99fb2c3a54d4b4f88b72d023c7495092c32b5a257c1b883df1a9a25643fb97e91b222edc67d8189030a0f241e58fe517c6475480f8cd11e9641a466f90b719e652ccade98d7278e1134224969503ae07840ed81df1e7a50acb12961f00fa61c2b4ad42315ca2dac5be947d252a5fcc0228c752d2a5d246628d3b32d53e1e7c391691bfe3c9402581e103b6407c7f28f4b32c6559c22684492856021cb1253cd8d5a631423782a72bd9436e9c98f3aab6b0144c5199c907ca56d486d8f61030a4f34c3593a71e794e2e4aa895120e63e1c9c5861d0c2e3d84866908b288e247c9d7563d92aa2444b1e58bb80a2062418198bab39f257cc2699cea717254425b938ab39f649493d982ea497021c8bd821126e94dee4889382afe7508c572985b30de2f8ac7ac05112aa0aa44af98f512aa052cbf958f5b1ea25544af982f029611441f5816d040e4deac17c95f263e60bc79c594792aa651cb87827d22e141169ac85e30bca4112991ccc519a242caa00c95f06e214b4a00932324964d5c85f99cf07923dd4baf584388de610a706c52d0ff61f32a5dce7719de5c8c7a6cead298548c64ab887924621c0c7c04ef392aa2edc8c68ef2a447255c910922329665982983d2a9260d6046635895718fe45fcc084f3795a26432964d42315ca6434cb25979b2f25b1ac8bc7690ece4544a1759c592ba4d144ac86f9121a1f7c4469115244d48be1e8922eb2d75d6c8a35677a7d25a5cb3b51798b5645e28aac7f50fba1f4286bc81921ad4ade95b91552fcd50c6ba697ad28613cc6a5398ecb36f22349ca52dda192565c4b652eb8b5622ecbc2582b8d6e5c3ca6f982b22d9587663f895730665872c53c6b3314d3eae5e7953f17993ace6f88def1edd3ab67558ead2ca13ac67588eb32ca1539e6f38de91edd62167ba9884a517257c4b091c125164314ab3561da2fe603a8ead1d52bd7258431795eab307490c4339982b10b0a9ca3b57c198d631cab3bd677298147568ea97c1310a2544b70988512a2223c2cf86b70ab63b1cb0e8eb529ce3eac97588cd09b24b74cdb8f31236a47648ea90cf32d65cec4ad99c52d9a14bcab0915f322e4b22ce2d11531c65a7c4af83e512a21adcb668f1d338a3cdc367891f1e9a1ab4c628271297655fabe0c1f512a95ceeb6680b304f25c3a798d1d503ea3cc4c4289512dc22552798d88512a2167cb0e8eb50d6e4754b668f31040a3f8a798c955310a2544447859f0d6e156c763961d1d6a539c7d592eb119a4754b66996b1e6166de8ea81f5336d3f8e2cf970f0a5e671acdbc95732d62552950d1ad0c2a3b82cb5d88512a2167cb0e8eb523aa5b34cb5895b21ca4a843a8986f12a2167c35b86ad2e1e1fdc9c999b72d3a5442cb5d88512a2167cb0e8eb523be256ab53c9592c265a9c98e808306aa4862c42d1d503ea6214c60895aaa6b1f94a9a588595a24a948ea8955231a4f94c42978732d63f545db92af271e3f8c9598c6b293a5cec65e90952f82405c4ac8e0d26c650541f2817315ca5d0486c96cd219e33ec4ad902f1242509477a98971b22578464095112ca25ae43e7980f0fd2334466f92c7229e1adc2cf99f53392645c106820b1efa48f4cb68e6121ea3f94cef514faca232045b58cbd28464f945688b572f425044639944d229e5c8c90295b71cee4bd4ade95a91ece48d4af2939725a246c4ac68d411aae5102cefd1a72faa3cf29b1d1d512aa5f04ba08e0d101a5b34ba8943f26c622bc4aa90cf12b62484cef852f24a1504694a976f2d8d494628187cd0f9e49443f994109c1b5f044ab942512b565ae9c78fe331a55f06be098c112b55f064468c6b2f8232f44af91d52d9a2b449528fd515ca6214cb5938f25623834be08cbd12b24754b66972b1d764b9475c852f338e4454a5591f30bee5bdc26c92eb1f7e23347838eb90a5e44548f985f7338e05cc059895f12ae0fac44696cd219e3dd436791572abe66bc92d969d1e3654447a386ef2a3e663439e87391c1e1fa4c568fa49e0f1ab467d96cd12b65fa46c88c6b15a24a94c428ae532d64e3c8c68fe331a64f94a1194ab29b22f8c4ab895f2cb655c4cdf8c73176e4e5c5b5817301660fac6408fd525624ad4a4e90951a9a0a5c35b96af16ae4e6cc2d92c33002331467090392b7a3d9c7838def2ec65e2cb9192cf2c0a56a4c99958d19a24bd2972cebb12be5cac4ab83eb111a5f044ac91d52d9a433c956991725ca17cc2fb97c928ea6784aa99785041a082ca4996af234e)) (q (ReplayFast.packedGroup 6 0x4c9c9f28b6b16e65e1c9c7994912aa68046c897ff197a2564872982b00a2508c8c692a9176e4abc311929119f6257c1f591d51ada5e548ef888d0ea61d2c5ab98c1253a2b94bb692951de62f04b5d92b32bc64254cbb8c6b337e42cc4ad997721ca5ffc4ac987f0c464c9cb6899c70a623ef4be891b5010e45ea859d4a721662f8ccd68289054e48f4aed900b282211942358fb5010e1104b749628a8234f949528b732f0e2d5c94e976d1782508c57292952d7631ac6398d912f5e5044c009322a1674f9456892a516e65e1c5ab929d2eda2f04a1192952d7631ac6398cbd30b660046628cd1216565de3fb99aa9f9b113415691b8a3ab256cbff8959264e475482f959ca3ab257c993939712b62554948837102e660ac1f5987f15a24a949f28b6b16e65e1c9c7994934023644bff8cbd12b24394a118623176e33ec5f190372f1a475423183b31c1a3f345728b5730b649a463a95e3201a65dccbf9801198a338481c92c72b7a4f1ca908ee5039e00d47ba94d533ae577435555218fee4e6c6688d3b1a9a33ec66d8cef2b52451c6ae8d5f2a42599a8eac95b30fe2b44952932727ca2dac5b99787271e65245f1978d206e60aca0a895f272e2554948837102e60facbff8cbd12b2680487280510c462edc67d922f18d6527484a91d516ae4a74bb6946b337e5f0470697f3300233146709039258e56f49e396a11dca073c8a88323055a0a7c743832712d64054cc59386ad434a444af837102e62234a0a8d4d1b2225649cd96a12b524d2414894b71fca57bc7a395bf1f0241f469d91471aba357c1c2991722ce554cb1456a199de334466d51d592aa188c35b94df222a167c86d90a122ae1ab2c15c95b12ae4394c158ef5203160aea11895b12ae61fc56892a5264e4f945b58b732f0e4e3cca4895534023644bff8cbd21ca45fc63f918d25522edc957862319f660ac6a6895f23aa256c4ab987f15a24a9499393e516d62dccbc3938f32922554d008d912ffe32f4872917f18fe188c9488bb719f605cc23189c708de0f7c9cb8be3206e5e3495d909507663f345ab929d2eda55c4b0e97c12d4233146709039258e56f49e38e0d2fe6642473b95a92bca355496a8f51269e44ec0e780351eea5354c8991faa69f32f49cd958d19a24bd2c15cd6d2f2a523c8ef8b57253a5db47798bc125664aec84a98c115ca4a54b5d961d18d631ccb508cc519a242ca8efc95b0b3e477cc15934f096605bc15390cf3136074c8055913a642675caeec53121b53f364af895b2ffe2564872987f0c464a4499386b70b3e537c7e686ad222a436c7ba95dd1ec23a1c0e881cd034206949818101020e4054c8951d592b6255cc3f91d53232256c9938955252248c45f1816f01620a9caf65231a64e4f945b5895b12ae61fc56892a516e65e1c8ea9231269e2d5c94e976d1ada508c9c7994912aa68046c897ff197a45fc63f8bb719f641ecbc692bb212a31acc08957118e65a846628ce120724b1cbda8e7730a6616cc608ae4a69f167c8ef8531269d48c64ad8955252248c4c378be2a46334ec4ad89572ffe32f463f917f264e4f945b5987f15a24a945b9978720f64aec84a938f32925e348ea90e50fee48c46a68955340236443119291176e33ec63598112dc22d5c94e976d2ae231ccb508cc519c240e496395bd259655844ad895730fe2b44952932727ca2dac5b99787271e6524bc697ff197a604463f917f20f64aec84a8c6b2dc22d5c94e976d2ae231ccb508cc519c24b1c81c92cb19f656f4a9d8d4d1aaa4b548ea90e50fee48c44af939712aa68049488bb72a6a35746af93e72192565cc8b91b1244264cc45b852d22aa5fb44b65561a28e56a473b98532fe661bc8bb56e192b6255cc3f8ad1254a4c9c9f28b6b16e65e1c9c799492f1a5ffc65e981118d631fc8bf907b257642548ea90e50fee48c44af939712aa3534d008d9112b2188c67d86b72dc26724c86976d2ae231ccb508cc519c240e496395bd259655844ad89572ffe2564c3f932712aa475487287f724624a444af888d272e54d46ae8d5f2b2e5484c8b8fef244222dc31186b7339260d40438291314e4fd49e69302aac3451cad480870522525c9cd8cef19a2336a9e6d1b520a164ce6c88cbd2fe6642473b95a93266563466892f4a8d755c4bd097af17c5650e3ef9942a64f254435b855b260a167cb4093270bbe1764b4f862d28d54c9e4a886b70ab6167c993895b2bd64c1444f93cd2ac2254435b93cd0ab64c144ad99cf1dea51b4154859f33925a04ad6946f12b20f9499391b52bd649ec0289925317643d48d398a31e723f94bea95b531825444c0387ccaac3633444099c72ab65bd4ab0895f291e18b4297934526961144b8599472119673e4a886b70ab64c142cf9681279a56b4a378959339e57aaad6c59f12b657ac44f86b712ae5ffcad690e521b625644af969f0c565a74a168371116e5984a5993571dce255cad6865f1dee47c4a0092e8a6af1ab49ab97e92c614ba69749274a79b254435b855b0b3e4c9c982953512b6255431193cd00a255841f298c5101a5d0477a892131c6558ca8885030f9a4bb435887f31cce6282c62d3cd12be0fac4a8895500a2256c35b859f0c4667242ad9681113e54d4c6293cd12be0fac4a8895500a2256c35b859f0c46672444f855b1d8e5a04a9a8f750d8e) (q (ReplayFast.packedGroup 6 0x4f9c6a883a732dd65d665e89592b56461c6738ce924e64bd41a9997532114d963679364b1eb3dd415386aca64f4c9c4ae531987d6529ac80cded320141966f68def2ccd5b76872967b1ed9594eb298f6d2dba1bf483253c3a78659da945d4432a194c86b318fd69f233f1ca218f90ac1346d477652b19a7e4ac2968cc7f12ae45fc95d5093a53e33c48494fc399de3f0a97dd2fb1ac55796af292d09cc357946ab553baa764b42958d53b1aad4abe6708cf4a58b337c96252a9a5524aba955d2ab255d3f567ea92b0b3c34aa495852a39b1e4a8a84ecd8f2139465e6c79196b3e736449514e5d9b224272b31cd91232d3c4e3e68f130f9d59a63689668ac9342d4b2455efabde2582bf4c6292fd152b6a568958a01f3a7c80750efa1de598a917c463245d3e567ca8952a3d347a44aa5961b2c2257a90fc1ff243d518e7ed94629d5f3abc72e55c18a6257027edcfd11fb55e1e02580fe9f233e44bc3540f916616ac44159678fe6659a778cef1281d60ae84a92c2a64f256ca9a9327305667ccab495eb1fba405c2d5934b1032206c4af97852a2217d42f888a911721f3ccf090e70fbe1f743f4828901622564cf2814b08a23984b0459e592aa188ccf259f3b3e6405cc1559f392b6630499399f32642257c0a5982b282a0144154928b06e24c6489898f51fea597cbe4528ba6420aa4cf98051264e257c0a583df12c218bc47f91bf251649c44108ff52a220234aa694d2a64360ac2d593210a5e14c4c1589550d96188ca9a895b111a44547b496552672221c2f888b9211642147c393aea64367cc0289327282a257c4ad895525220dc4c1586cb0c460f7c0b99321208a02c415398431fba4d043e78301065a5abc3f4961f1cc261b4aed504592aa5f24c1559f3b056256c4ab99f30a6214bc82293c8b3e7256c4ab87f70f994c662379318b05760ac5b592a9264e4f9467d895b28460aa4cf9982b05524c9c4ad81732f524c9c0b9982b0552256ca7799d112c249ecba694fb2d565054c929465234e547c87a8fe52faa3cf47f780832c5e3bd48729018ac5f597c7ee87cf07ca05cc3ef87e929b20f3423484632c5e5a9aba6c95b29de3bd44ab90e520315ea64ac87df2ffe63044ab80512d566494bd459f39ada2234af58fdd15a24a945b99787271e4ac4cf9965b00a2257cba699d12ea23bf4b1d8ef519023644a4795ff02ea5be45ab8f812c8e04fcc6087cd253a5e4c9cd8ae5250e5db465e915319a2534c8c09503204e5a8c04692b32a7264545dc909509ea3f0496099c318d6337c6398cf3286265a2cf9c2a912ae1fdcbff90e52e9a2564bca895f24f6523c0a5912b33e6012c98f9223300e16c42d990dab00f671c2988fbd0e5e1f4abd4c3e50f9e1f5c05992872f52469cc03565f8a5a02ccb2f562f86c258bc72a90b8a9b3068c0cf80cca9df4c9c0b9982b12b6257c0a5965b07be4e5ca7789570fee57ac22883712ace599ac15d82b264e256c02894d93366257c963895b29b23f744469a01305601444aa932712be0fac81b86f90fbe5eec7cd97752f264a1c0598531338e05d48ef5037b056257c1f5895b29b23f74993895500a24a4481b816f01620a9c91e996d242240e43e787e9200a576a81bccbd12b653647ee8ad1254a4c9c9f28b6b16e65e1c9c7994912aa188cbf48d913402508c5db8be3206e5e34a9c909529be2d5c94e976d2ae26304572985b18d632f46b68c81338633eca2652c787d625649a293412da25e4c29899c6b367255431195352ea23bf477a948f114a22bcb238f8133661fcc3e650398a6214bc35199c6a00b1fa40438441200a5882a26ccbd190251346628ce120724b1cbda8e772e46539ca5d8cd119b5537e35b94df1fc55366d00982b00a22554311895b25224c9c0b983e5282a536486c99d11dea2484af092132ca23f74ba093412a221f3c3ef87e91c1a02c491e996d3086576c1bf8301065a5f52706cad1254a4f945b58b732f0e4e3cca48cbd1902508c4aa8623176e33ec4ad8be3206e3834cfa978d25762b945ab909530b649a4a2699c3240a338481c92c72b7a4f1c6358cbd1b223204b918e772b52579496895fb1b224e5c8d88cd125ea56346a08d572881484e0b9895524264d9c0e98f7528c95366993982b282a0f940b9805112b62554948895f06e23f749a094d908de52acabf98432f5e1f3ccc583012c3e1fa47d454d992b63f7456892a5264e4f945b58b732f0e4e3cca48be32f1a6804640942312aa188c7068ae529b255c4c1990372a725fa46c8888d12be60ac1f2817300a24a445db8cfb2f8265fcbf986230d6e537c2cf970f0d5a67242978f7522ae557c88a9465202606840d29511232a3d1c377951f00fa62b498a94a91e624ee2bf9cb572fe6513495b92d50df21f7cbdd97752f264a1c05991dea5ab32f46628ce120724b1cade93c718d632f46a683e502e632044aa92d51e92539c77281cf2e463dd47438e771ec256a4845867528d234ec8a352d592be4e5c640939b19a2353466d8cef2b5257946aa92d51ea2563497a97231d5a5d2469d9146a68322344aa86232a6a256c4ac9345121a1be4bdd93412d6a5e4c3f987f90f3a1e7c3d085312892628488a8f81276a4ebc4438f19108d477e14896291e624c0a8eac52d0d9a4d6ad00c95b21ca680477a9018b403256cc3f8ad1254a) (ReplayFast.packedGroup 6 0x3e34cdf937b2dfe46bc9678cd1051202c47ee96af20be1f3c3ef8cbd12c211bc4a985ab111a51d45688cfb16d240e4a118957190250546a6895f12c231ac822896118d661b4bb2976f29a2612a822d7c719b656f4b6594df20ce598c8228d61242e4f7c75695ab2c6646c4b91976f29a14ebe990888121ae5444bf687cf0fba4ebccf2896d0bda2444abb850326264da29bdd3eb2b3a32028c2c955230a4dec7e254d1a9a24dd29d0d32712b6254c4a88891274225744aa86cb0c46254499b852f0a6216acc7b969f340252462e99490a8331feca0c5437b2fa2da44a99297286d586e2d5961aa6cf1fdc3ef87d6a88325841b89630aebb523c440575795ca5bc45b48953321a50de91194372ead64f6cdf8fd6a29b258422081fd30293f5e9d695bd2d964b4ccf98fd72cc65f9c8a6993d27be56acbb5975c9de31f7c37c8ef0b1d312dcc745385921a1f7c37c9384ad2365f4b4896f0a7434e844a855fb845e08a4a1a569195a25a445725975a2ea54b2bb3c95722fe32f4bb39974ab53075479e53c78fbe40ea902c2e12a3d46b68d6996eaebb5b1cbae59799d663ac4a659978b3eb5d94706d4cb2d8d5d0696292d3213a5d04833583d9a965e944ae8d3b21b260f2ba0d1971f6234ec97d5675ad5a59d4c5a59e1aeb26782909d28d33c15d66945928ca10b11049a49084b16b66eccd1d9a3316a5d62a65ceb329ce5af273bd3ad2f8e462c73b54efa9de5f1c66d94caabc348ac97a8e352d2e530cac65443ab7a3e1ab8ec7f92e394a8e9d692a29f0f3d9c7c3576da54a3e449c7976d28863f6a7f1d2cf2b7a3f8a951d1af2b7a4a8a7f1d6cb33e65f9ccd2d66320cd66e684a98cf337e339c674927333726692c36d98f33d14a8eb65953b25465f9cc3654bba732655abaed98f33d2336abbfd3eb2efe5d7273bccbd2ec95ed68db920aad67167cb5950a1a22a4282a26cd611f615bfe66896feaae366eccb850a1ab0a4282c28d86730a265c27c3d7a525a667cc83396631f0e45328b9cba322e665ca8cdd2870fee466a6f9c95302fe37ca945d2a5251665f2cf3d6f12506679a84ecd67213939766b38e5ca29b359c8a64fb19ace3ec2a6fcd651cb95f9e6b2914ca58b35046a852fd9a7e4bf2806cc75201967ce6b699f2a54735b4951585db0ba4b12b7fd6ff2589425684a92c4a58361749605181adfe4b02961d85d25853f6e7ed9180aedb5db48c05705ae0a5f9aa31d705198d53bebbf8cc6adaf0a5c14286a6a7974f2cb6b4f9b9f36254a8b9d17329dd44263119108a0cb379c83259a1a2e66682cd9c80d33654c06abe9300ac935614b245319a632254ac80cde7320164461b89910b2cb65948c754f5a9ea256a807cea3201d45ce7c89172af7b3e445b5929722e6254cbde944328c54016479890f11e1612645c9848b05f257cc268953324a60ba81cc7f70f995efe44697bea8c31f9c3e756b1903615a4b5850f9865e43e2bb0c44103ea640c77799109f1346247c49760aa8b5514a308fb6a143428479d512596fa2dfcbfb9124a47b2584479890f2385477e44491dea12733448494f9b92aa07bc150814b1f35477e45488869f373d3c8918ffb204e3c0a81bc961103e61029e5d3cb23054be66f392f89f233e44cbe536590024d92bb7d76f30b56806b8491152a554b1e40b9568b34366849f29972a14315a485051c192c247048e356ab92c2205c8e356c9ae925e2c75694792d913aaebf58eab2d5566ce446930ca38328348e0519192b223f48c853cba7965c8ac03cf092771488e7ed8bc0a5ef4f944a85633ab5658cc97b4ef19d923bc2cb4cead235950c64aa85010cea55da95fc43908924afaccdc81b33354426490856f0d9644229e5ceb327955efe3f397bf0f9d503e406940ea55f55243b7955caf7f14747db52f7a5ee5efabe3d7c7255d4eee1178bb6aa7f54fc9dd549fa8de2d5ab3bd4792ced4fa65aa895118d65c94b9193b127d2612abf7cba316aa2edc7ec895512a25fbca4f51e7839a0a2c8f34fc192aa052c15084512f9564564aa8f3b2b0a15a4845597397462d547e88bab12a2518c7e496ad28f22e8ccb996ad2cef39d4b3b4f4da9ce3d32a81c7712a91454e2cf925eadf3398c8f1519b9c66622c8cd55ffab8a2ee2b99cf2b1ff9669ec0799a71d66539cb5e96aca5f3255415181ef1bda37bc97c89a72e2d4c862d5888b11522202cb7d5ab32de34fc9908d51242e4beca739732ac7753049495971b0ce65c47ef526192a622ec2cb9260ad4f4c3c47858059a826012b17c5932b45512e6b2944ab00b35349698d511ace42748339805232d5aae5d1993d28d25dac73a96c69cc33504730596f9aca4364cb759eda02a600ace8c8bb102e414e4479052a9df53bcce899ed286e518aba6d53b25a643646a659d1b34653be5db8bc112aa5ab4c289972b2fb4a94cbe5489a51a5222c1ecd651a7e3544a25d53b2895461e8c38d3f1aa2359c84e9067232e3ec46b092fb307a5e2a828c7dd20a15ea6572942328c537ce1538df2b0db465c8335341a7ea1cdac21ced11e7d4a2e9458fd0a29b35b48a650459aca3ec281ad03519014c867d89320a83350643e65217ae92530c90b4f879a764f7a990ce5d264164469a59910a10b3f94c0a4f69b1c2671a938c34b06a225aa7fac14b2ace5302cb7cd4d12be35946b38d5d1abe)))) (q (q (ReplayFast.packedGroup 6 0x11041f299612a5e390c72483a107365564c5c90d52856515c6fa97789c8363249e493e2afd3110404383e512a20a440968173279258b410c97e91c81391671f8e4521a941ee743947d0b4263d2899c95d2522256aa71c63b2a1e538c365935aa9c7538c89985a12dad5fa66f88ded1bd20a4409681730432097489e98dea2170a4488596d6a98b531498853c98802105ca5e583f9c7e60fac7bd0c13191613e142903eb0b724644ad51399232256a705ce071c164c0ab77d6ef063e44e2cb8d58912a14bdeb3b92f732e140fe14b8291207e2542a48c7e727e9680636593eeb36b3f1ccda5179aad666ac0674e419c8238ec72483ad0756481ac1fce4504315a26083835b01b1489e4ac87df244d57d623395f49ca7257c1ef83751ca5660e4568897330559de5d198672cee65c2913c95d0df2489aab8cba325064b34b78991d16d2254c4a88b552342604cab851098d5614e43e7575392a25d4c8a85051852e1ad4360967d1dbe4142825d46f16d14ef63609588a863020408080d2a4d3508cb5f8ae522e649a49938b68b38b5b44b734ed99c863b62c1dc087052a111c10f55a983ba56a2a6fd6cb29bd495e92b895aa7975c8c75893caa4af4e84993895324ae25543658623307667142b789212fc6422ca1889530d96188c2d593bd20961ab4a7491090c8e42d4b2486e92489671699389530b56495c4aa99c512ba4e84993895324ae2554b448b57307e2b448bc942315ca2f8c5db8b690c461b2c92094e9340244548f9949130b6254435686b30d76613caa996af31ee6124b2a8ee127923204bf4888d294265f483d975932925e348c694372d5a578c67d8d3b289a32f448693851de151366a699c3305646bc9678eb72f8e56f4b65963b27be56ac6688cdaa92325545bf93dd292163dea3390652f1567169d08623264e254ca7499c4a4af257492b98f7264e254c2d5956921ae206ca88944ca4af256c9d0932712a663dc8bc8fdd15a2495c5b4969d197a2b94b7894230b564c845f1895d1a763bf4ab492eb2f0a54d486b8d4d1036320445c95112f92439c3e78bb929121b242eb87dd286e5e347708cd116fe4b74b499539206a670c7f18b5725de3adab4ed32712a663dc963895cb1ef256c4ae932712a616acc7b895927425a749a286f92fe2439c29886f92f764454b93879d0aa662a2c7bd32712a616acc7b5077a6163c9ac7bd69d27424c9c4a990e70a5e14c4c7b907712b963dec7b900f282a52ec4af58f7ad3a4e844ab90e5264e254c87385312792257283bd0772ac94606bb49180a01f4e84993895312a2164cb4e86b70d5a18ac31689510b262574a9a900f113e156c79d98f70dde1824302969f222a22e4af499fead3b5a744ae5593b386564cc07569dad3a4c9c80b8952a30331acb825451a8a24602a26c7df0f9d63be23483e331dd65ee5b4997b12a54676298919cad3b256c4ae932712a61b4c36489f52a6a2234b4e895f289a4e849938953310e5054a5d569d92b263c49a29793329e5a7440c96549f0f14bc2989511222a1bbc922569d93ea14c434c9511222a5a742f48886b10f22344fa8951201e63dc2eb91f32d3e2064c4359ff9ffa67faa26c95d12ae4c9c4a988bb13ea47cc40d88192a2240e2a6fd4df27be51328dcc2ab23713f0e7e18f86ac77537ca26d44d2c7566964ae8d3b21b266929c1d83719a2336ab19d63312b54a8ec6792a2ac77598c83354858166148ca4258878a5e621a75bcc6b30d941769e2905cb2d34eb4cb48e76aafb5a34c72c95f27c6657c0a198e49cff020c97f80d5052e39fa6f2c96124f643d4102846f25e237949ba597b92a22d54cbd5517aa2e55f4bc959a5a7be537ca2699a49fc733ecc1597f91fc540d667d95e3319e46bc96799f320ce598cbf396cb2b7a4eb481a99c29fc746bc7f153a1a7423adacf4d76533d23accb1d4eb792ba25643ef9793338a3adcc915059b02662d29d0d3a120b225729d0c95b27424c9c4a99383122a46642d597cd2d8250144a857cd9d7a18bc4aa913d2f9a1924a135383a7064c9c4ad93a112a6257496396c12fd225529c1c95f2706114410293a112a23d6435b932712a6164c317895b2aae2574963855b113e403ca01837123b24d7cac08f59121e2384b3c93a32be15606ac0852f0f9a1fdcb3c8957264e254c4a885930d6e156c80d889f11fe4fdc4af994522ba5534a038f3d1e9e0b7cc16995f0d1a5a34ca8535f8d6e18bc48c935f0a5e56029c1d32712a6256c9d093f712aa18bc48c86cb2706254435b935f0a6214bc4a888912ca551b68149048a8835abcb3358e9b1d225429d0d3a1264e254c80b895ca7434c9c4a993a112be51042d58fdd12ba55a4bc290d71efe223440d95110f9e1fa4a36896108a2021cbc0943924c951b64a8900f31ee1adca3685d70d614e86993895312b64e844aa89210c4644f42b7971d2fc61b2cc1d895d1dea54d483b93592aca5444be687cf26fe192432387dd2212679437a88952c6d4e869d08289264e25544ad8953309216ac36586230162257444697092a6a4ebc4ad98c112b625549938953309216ac9d0905f2fda2574a9a87cf0fba4b743f486230d964d845ab8d3b18d62da48c68bb725523f74568975932fa664c95a983b01622b94a1199012446619ca4e9185252a5aec82f87cf0fbe32f46a68c6b19f6) (ReplayFast.packedGroup 6 0x2df482a906302f64494a15846d2e614496997895316fe2df482a91a112a225644ae9277289e4e8414190fd20c6257c9cc95f502f6530404397f72e6211b48929271242a0b3c87b97dd2f2e5a22b72c961229a07f4220846f08ca5b941ad90151efe408ab72c9590882021cce9d4ad243239a49f894c0b26346844a8828316fe2df482a9125326211b4ce95063a65e418c4a9544f92aa58044ae5277ad9a07bc93b91c0abab39a4a56532fa7ca25444ae895b2d2e2dfc5be932f2baa022404389591fee1f7c87555d5a64e57544b081fd12ba256c14293b1289e1104b72964327ca254485c895d111e3f042cf8f8a9f833f04a27564392ae442c3fb80b12f860cbccd5953fa90252b2b72d3e512a242e4a2796e5319a3f02b72c95b2dca255a7e0cfc112be0b7c1f593271e9e4f944a896972baa25840fe8285301654fcafe8def23422dfc5be81db276238d42cf8df332223e7cb2181332296099474a8e991d36112471c544fa7ca256c4ac895116fe2df44ae861d289e3c1448489051ffa5eea782d3e512a2256c4ac969716fe2df49978ff72db225727e0d3272baa25849f2895112ba223c4ad828516fa2dfc30e9697265e513ca6091931f823c144b081fd12b60a1488d95832f764c9c142895b03fa560c710895933561f34ab580b3200d3c1678290292bfa25647fb96d89e0b07f44ae888f12b63c148e284412b063c4485451c59e0a25744ad89591fee1bdc85491c521561fe44358ff89e233c4478491c4ab074c9c94387fb0fee560c4ab4fc1a64e07f44ae89551f825154b20895f2052446c4068f0aabab4f944a890b912ba205c9eb556da07655b49fa5277b0b625528e1c9612386448493b82df12bd51ce4b091c1237e23e482359d5b1163fba9a9c285054e0a0285cd86f21722df45bf93e512a21874b4b932f289e4ec49a98957050a67540c2973112c244e41f2895b030a02c4a39863b2baa20c44179737054e0144a888f2d219a6284b9987ccb3ab25540f799d4a6a742e44b0895b030a0a14058935312aa5b74a3950b988de0f041de896121720a14058895b20765f0c7cb87e92e9e25844ad8f9722721a848e0895cae9f2554350967b21ca445c7b6943112be5d3c7fa50b9a1724a1c4ab846f12c211b4233818527ca25448d09697264e2dfc5be932f03b648a49d8828501620a9c028957f06c2256c8618f6112d651bc4ac80872a9e25548668f03239a63ec76e92530d421f3285cc3c712ae42e4237896112ba205ca598b7d16fe4f944a8861d289e256c91e828527860a144ad896127ca25448d08e3505be53048c995b930b62554c6a8f9aa787257c48a95d92b7223e46f78ffd278563563fd9944ab734f944a8919329824c9c9d88e352b725aaca2f89592d9a446cb069583324e2552c6fcba331bd647e1ad991f31aa0332912c5672449442e916986f12a6442c4ab895b2656255c916986f22165e444ac8eaf1f2a4984916895712b661bc4a9910b2f2225643fb87b921521c0cba35261a4c23cfa995c95525e23d1cba3c8bb2e8e206c9955791a45a4e84c378953221657f4bc881a9236a40a44ab889f20921a5cace5791af22255c7f4895aa57340ec4ad5791810e0a1405889572cca033a885d22d12a2442c82f89571f2e256a885c95912ae5ffc4ad59d5830a6752bf4d1b5277d520690c8e0327e25202916c957245a256c3fb888d333621fc40c95110f9948b6351903912b5504e31d94129c6f66fc71b980ea5ef2e8c97b58438df222344ad93790e7a3fdc9fe9843245938dea6596bab1bf5d94cbc8eb69f87257c6a590d91d7a537aa9fc2512a7e2552732c593111e39929ead3d512b9643e3f793f4af5b2564bd68f6f0f723b6c916911b321d59decdd9676a49f1e9c927538399b64e0c7e14e9392aa1144b2c4f5b9186247c7ad4e4d9c9a3a14749896a9e1f2584c2d8f0ea0a7203c4599052b1ff3f1c9c696bb1fb253fc56859b592aa42bc5dc8ba325064b34c9b99b4a39345fcc075971852e0a44cb850c1a266254c365863b30b616ac86093a124ae4722860d0c1102e2572860c63b2266254c365984f010e44cc4a985ab30b618ec86086cb297a632471d91c731fe3fc4c6f4e3b9c7638dc10c51c9a9d249043568f6d0ca64722899c63b30b64c9c89997e9291e0fac4af882322163c3abf4c63b264e44ccbf4859f2f224ae4b6b579180a24c9c89997e92f22167cc2d863b2182021ca5e983f298a47fc7ba931129c5442e4118ebd221621f4442960b112625440ba9100b1bf109c20b93e2a573167c29785311eda4ae2a71c59f2571531671b94c4af23167cc2d863b264e430404386cb309e52f4c1f92b92623208c417883112be54440a092ad0d4a09dc0e457e9a64e44cc04380510c76616c4a88291025a072ca6297e90d9616ac988895105220a9c0db94e9248244047b6889310fd4c460e4816f29d249047b6931110fa6324b1685f12f224952bf4d85b0c764c9c899808712a20a4409694c503960144743912b02de05d47ba86a50a5e14c47b6940910fd531699381411c76257ca628218a2670f94028863b30b6021c89984412b4a61bcbf4986f07ca014431d8df11bda37a405994e312a20a44096817304326804c6f57e9afd2538c2918ebd12be05041b88fcd1c820a5c14a828d2b12390c20b8e4520f5390e4af83710282)) (q (ReplayFast.packedGroup 6 0x405c4af57b983ea5ee48f5999d12a165ee5aa8fc717462da4c0999bb12a62544b5d90b132f657fc5684e1dab4a38744ac8eef065e5844c75895b2aae3fc470e89591dde0cbc0fa908907ba11441b88e932372469c0a4965d01663af4ab394351fde0c2c1849096acbb38747f881f512b23bbc19790892cba46e422891a7029247b44ad87cd332e1f3c78987f90fca492410983cb2929492692b84511fe207d40a491ed04a2422470e89591dde0cbcb0898d9088264ac4a88593010e0dc44ad821b22f640a48da91b312ba4924446974511e6243cc74995110ba21bca9351b99c3a495c7f881f512b23bbcb088441065e4224c9583712b4a63644a8965d0b263a4c22891b9010e0f74a5795a506e242241ee925703ea38744ac8eef2c221104197992b12a222447f88e9331b211448dc808712b602cc75e8e7f2b4e3fa41ae835b29523e8cc728f3d073e0b7cc9a98caab4f495c0fa8e1d12b23bbc2209089065e5844c6c992b016639fc75e8ff11d261144043837112b60f74ad3810328ae00c479c8f4502925444cba895ca95f6674aa6959d22be595c0a494af21e243bc14a9543280a569a878d0f120660b7c02391eaacaf54f4b2b9111060e675273fce8b020209341988f6b1cfd569ec728f3d2ddb39c4b76599db33a569a7f8c95b2aae422492b8e1d12b23bbc197961131b211040fa83dd08a20dc4ad2992b31d62544860863b24ae07d42c986cb28363fc4aa9980b0452089411695672e5d63664a999250552636270ece1d21125f744a8946f12a6256c228925703ea3a2c3dd979301660234b34824d010214c42978f6d2fb65d2cc27833311be418437691da9c3b42243ef8e1d08a20dc4bc98ebd0a6214bc0598f6d2f764a1c7d1895d2afa5ada70ec52d0f9d652e31d97df8d961a92beed25705224e6484494152fba58442048f392fbe257481488fd102e5f12beed089282a52ec9cc97dd3296257479c989d20fa38743f490ab1db64f5270ec7df2f2654c4446977528b96756cea9096a95f52bc70e91eca11342244ad50cba5ea5634af094e7273542264ae908912ae1fdc865967b3352254a844c95708a20dc499383df029607d44ad87f712ba5ffc84487cd20ee40ec4ac80b31d7a3d143f4844105525e0cc6d956732ae3b647f797391e7943864ad895d0fbe1be4a2c85310fae14bc87098190f4a4c3c4aa94b12d8241044a850e18d4214bcb0ec5312d4d4c6e99396cd03ea07bc4d881f103e62584948957517c6257c8e0814b29d6243c4899423055247a4668931b016614bc291852d0a624c3cc7c98f312b2446cb7988f92e02255c7f4961d264e148c05982a9029658b4a4290e101be4b82b0ec95720761f748bf8c7f215e4a445dc8ba315ca2b447c8938d2d5a33ec6a6895116aa562cc2f97a32ed232f495292cd1f226474bc6971f271a5ab4af1961d212a39dcade8f6718fe255c4b08c6b2ece5e94ba099d116d648aa98dc1f512c25b34aba895f29d6052c94882a923d202341ef81f303e207bc7cb8957234e014498d9961283a61c479c953d2a3e0724a06920f12a2182c8da935b2a62227caa693d10da240a4c7e962b1c8e443cc7257018552257c0a583df264e469c0289961283a61c479c951f0392483c4a8860b236a5c0444f947f1ee24f42a0ec95f32c26362912d02927a149fe4a886bf24fd5feebfd892124494f3e8308960aad3495ccec541b850a65c2bd5c95112a646845b48b550a5a148c5728ad128465eaaaa2d3eb31bd5a9e47e96a6ae973bbcba55263852204b4a8c932d2c595ee686f82912f72498ac18c10520295966b66863b2cb1531e2e087349ccb203473253d592ba4f54a635103852205cc8819830b073379c6f68def24c54ec64b088171e1d4f76142959ea82723f4c2d9412b07b60f44af532f95ca508c7c85855b0aa507abfbd50b23c1571e1f295c6a94b5294bfb932f12a646844a8828316fe2df430993dd276260e44ab87df12ba575c37c888d236a1cf4aa2941b2fee1f7ca52895d0df24cbc4a9956910362064aeb8b7f16fa183c30993cf27ba22e44ad8ff72f761f3c3f9941d2ef5506ebc285ad1f4a5eeca0d84c131323c5496f94c127f23d3c3bf577baef61e6ac1cd7f726ce256aa52d7f7265e254c8d08951279e2574a52888d0df21f7cbc9905f30715296997895312ba5fdc5bf8b7d0c1e184c3ef890512121f5c7fe895aac6b58d473494a4afef5fdc4ae932f2c36254abfbc95b12ba2564bfb97bf287a4cbc4a991a112a25e4493b808727420a0c5bf8b7d0c1e184c40b923d2272205c997895323422544afa817b2f2249dc04393a105062dfc5be860f0c2643f4c988f5328e602c4b44819b1c62411c3f2993ea273255489c95e71c6223e40cd80b11ffa45e2a1ed7bf265e4b1c4a95791a742257c8d0895116fa592cafe8fe5033a06544ae9791287a4b1abdfd7f727422564043895f265e254c8d0895116fa2584b2595fd1fca06740ca895d1e825e44a1e97bf12a655a488a852f22bd5efebdf9438a87b11bc1b8943cafef4e844af932f12a646844a8828312b25fdc5bf8b7d20aa2574b72895d12b2021c9d0895f265e254c8d0895105065fdc5bf8b7d20aa513c0fe8441258e57d4cf6835b33a5513e4af944f2c022572a27d2f912ba49dc9d0932f12a646844a8828312b2513c87e97f716fe) (q (ReplayFast.packedGroup 6 0x3c496c9537052e3b8ac7ac0ff053e63d4a15829725fd3e3e7c78501278a4734367936aa86738744aa90532d16256ca3798792a9a22442cf852f0a62148c059836106c64a1ca1995bb01163782addc1011122021c31d805130e2547c79c95bb1eda66ac8da88870fae3c8497f87dd1e5a43ec14a941b309e621488990730d9e623caca5433a0a65a2caa68ebd12be0dc40599287010e38744aa9133088250cc829968b2a9a02cc943895b010e38744aa913308820f94c2d832f1bc2409c07191cd2a46021c22094a91e92148c0599219290a034c99490bd052e5822a91cf3d2c42548aa19d8711e7250cccd58f3d0fae0b7cb1084152dda434282ec95530b6417290dd621207661dc90d8e6d1cc6641ac3cd0532d1638744aa913307ca01444ad8441010e51bcc3c8fef0c7661bc8ea956d1bc658442cf98692f6602cca8787cd29a61fdc719964f239e395490d8e192ae63e7404a907532963e14a3e57b3a24e5ecc75e829712be4fd481d964eaadb414cb458e1d12aa44cc1f2805112b61104043946f30f23fbc31d986f23aa54f489380f92286148c7ba859f0d5a55b414b987127ea022c81d90871e7955b6829968b1c3a255431d986f23aa54f489983e500a2256c220808728de61e47f791271d7a257c07c8f7530b6450c8138ee90a462244ab6953d00a23d2ca1d808b010e3ce4add91b5309e4d02ab6d84f1e7a55b4843ce0b210d61e6c4598791fd248747368e63063557fe7f78f3d00620352b9ad6c925e95a2eb45895712b61fdc3e6568bad16021cb9a95ff0a5e148c05987e912ae256cb3d8e1d12aa18ecc2d844126ca3db484f8f2d0f1e3a5cbe9921920fa41bc2d8903f1c3a255431d97350fd2414c993985b12b614bc4ab967b1eda427c3c78e972fa6110490c8e6932e2257c1b894b91fde0a540a098f7279254ba81fd4852ada515c4a8903f236a1b1c7288891114e653488f874125ad5a2e4ab895b0fee5a2c4ac4e97a0a61104aff852301665cd43f4895712b659eccb8895f07be0dc470e8429082a3a5c78b8fef2ace3d840a38fe5269a1f744ad89550a5e3db484f93650a4602cc3f4863b30b62544b9f8891114e51dc34890511e564952a3bc9511e5a256c9b294770d8e25b4479895c9e2f256c70e89552bfe255c05997350fd218eca42956d21f640fc36390531c3a25544a898850b3e02ccb9a87e90a46515c8da842912b614bc4ab967b1eda427c9b2852d32e2257cc2d973f1122229c8eb8f17205261149a390272f0e3f9274bc95f264e050476c952ea97365c44af973520a61104a828107020a0f7c1b895a529723a5c22682ad33da386c10180e71f76257c1ef81412ce654bc72a98bc9f7758847f754b992ae256ccb8895f2e6a14bc829932708820404a8280b30fd20f7c1b887f71c3a255431d985b2ab252e44ae8fbb243239a47f795a9028254bc90593c929663954a0d91cb1d0e409c72c54b992be55640838105088252e480a9207241205047f78e5f31cd5cd64ab973512b565c64ab895b0fee3af43e655ffb0de414e4ae8e1d12aa254c82986cb0c7657fc4a8985b2b4a495ccb8913d06e246aca988ecf1c3a2554829863b12a61b2c804985b21da414c70e95ff12a25b3c83b895a9d9f255c1ee8ecf245e592c22090c12ee60c0c18091a7311a3f9421b895b089a3f749f0953d2c325ff4a4b90271e7a4094abb82df1ec2624cbda577392ae38744aa863b0d96402476790c124ae1104b2583dd2a6265c4c2d85ab2ee6223492095532d4e55eca0a8fe5257a3fbc79e93f526064f84bba907d31393b3ea098958a1db256487694591d9e5a9ab67d2570882255431d89530d9654c4cb8985b0b4a15a4b67994b24aa451410c80b3085255ecb699621257146ae8298e1d12aa254c365863b1d7a4fba89ece1d12aa414c31d895330b6257c4078ebd227a46ac77c94f111f223cc3e687cf12aa257c4a9856f0fba40c442d8ffd12b540c68189232a0a7414caff895112b6021c1419257261207f4220964b0162417c3e687f712ae50547f290e11fba1f3cccb94812a09414e8708958affb041cbfe55ff92b657fc4ac89531c3a2554b35985b24ae021c82993bd2bfe256492b95fd205207f42208087050a52f4ad089531c3a2554c2d80b10b2618ecae29579102e23c480288f9111e401ccd5967922be1a5c82f9680a77b18ec36585932b8a4ef4356994b32e2402435a80b32a22207c4788e311c3a255431d881f200a02cc4af8371010e1fdc3e58ffd12ae3d5444b952d0dde52cc3d38735204a46d49f68f6126065a241ae9831286938c6cd580d31c6225640438e1d12aa5714b3599ab22f602cc76f863b2a2214bc2c986cb205206a440f8e1d12aa59acc2d889f31d25d14a9593c51e7d38c671884292c6a3fbc860906ca00f40a414280871dbe401c8bd8fef03523d3cae1510ba4ae07f44ac8441010e0a14a5e895722161fdca5a832f29024c92829d05312a53fc631d86cb1d7a4d6aaffc8171c3a255431d88fd30b623c2c75d4bd2901387670e895f31d6255c75e895b0fee1f32c75c95b2aae63ac4ac927b2bfe254c02882a91fe2021c22083e51c3a257c75e87cd2a9a1fdc8e794d3011a3ee4c3896111caa54143e74ff1b1d62564aff895307ca38744af8ebd12b63d748d2927b234d63ae70e895f1d7a5e4aaffc95d1c3a) (ReplayFast.packedGroup 6 0x4e84b8c8960abfb4e84afe5285a64e04a49428f9922364f62a18d2570fd20a44a188441010e592c9a696af1fca655cb1089552bb653e409693972ef208643658f4704ba6452b3bcba32ced420ec8e971f210545ce5b48953252e45cacf9d6cb259e67ccbf39197a32e419ab42cb6b12a64c9cb42566396d6254c9938ba31ee5465e8cb90ed2cc55016a028960b2f765ec4b05659acb225829c1d0ed2705537e87694deb0b7616c4b059c5b38a258283bd07712c1669687699a4ac7743b4b1d593da1da64f27ebd0ed1fad37968768de4a10b43b48425443a1da510a72ed0ed1cb95d868769760b3e743b4cf952c7a58e25828c8d19112c165be876996eaab7556c4b055efa1da57ba7fdcffb12c14c2e98589609f973f2c4b050bfa1da42fa88cd0ed223154c6a988960a7b34f644b056e7adce2582a6dd0ed29b5605687698149c97392c4b05519aa322582c81d0ed32055bceb798960a7b74f6c4b056fdadfa2582b41d68312c14dd68769374ab9f43b4ae74e7b9cf62582a96d52d12c1543ea878960a6bb4d744b0507fa1da41fa92ed0ed24b949668769258a8e320bc4b05263903e2582808c91312c15b6e3228960a2d7203c4b053d3902e2582be2c8f912c1504e4108960a37b43b48de5023a1da408a70ec82d12c14f1e4188960b2fb190c4b05953a54a654cc9b997d259a4c9c5d1575baeb6256aa02d8cd280a254ca378957278e256a876c95d102e43b44ac88fd244f25744469226aeb733448c5975aa1db43b44a88e1d2ab62572876d25712ba43b447e881728262554bf090292f8943b670e844121da021c9e995d512ba205c8b5916d12a20a449d296db338a4044931948f12be00d48b1947120c945ae92b8e1d088243b404393d32baa52b44ae881712ae45ac14894f3258e5b6c4a9948f00a243047f794852a9a498c01980351e7a4f8472b989ea4c753fc8bd50c1810e43049318954a2d738744ae955b12a16186a5e9860a7a73874043895d258e4f4c4ae8e1d2dce5b6c8b599ab2c8e1d34a9653d392a6255c0288e1d12ba5b6ca47881727a62234b7387e927ae2544a7f87cf338a52a40598ebd2c8e257c9e086ef263246d439e8f33b1da035a876c95b24ae3874043844112ba205c7ee90ed1fba38744ae8f330522556c4a84f339e66021c8bd9257010e1104b4594f32a295a2e4ae8e1d2ab62542876c9571fd23e5c8b680b312a24d34a798fe49e67256c20a84251c3a257440b99ab258e254cb73888d287e666c8af869f0d36591c7c38ebd0f4a1e9c8ba8f3312bd54fe4ac80872a7d414e01991fc9c3b38744aa985b0c76414c4ac94590a6243b44ae5053a0a64c9cc378e1d12aa18ecb45805107ca1104c3c81ff2c962544ad28ebd1fe2543c8b798dd2e1d569670e895520a64c9cad2863b30de5a2cc3c964b12a24754a3781ff03020e047a2895b00a20f944af8fcd2abe051c9a3935b12ba40a405985310a5e5444447930f1bc2414c993987912be07fc9a390292c9625440c095a52d1625744478e1d12aa18ecc37955f26b614c4297930f20fa47847a295110a4602cc0a38fcd23aa51bc1c0895b010e44cc220805107ca4914a59917524161054224839d2e7a39ac7f78951264e520406a8297283646d4a89907b27a2186ca174de192ba257ca9686ef296645d48f0920b082a11241ce94ad2e7b0d741ad94a92e795756aea9218b0f3256cb459053264e021c2208e1d12aa18ecc3c8951282a3f946f0967b1fd243d47a18203015a5d54a7c895d2c6a4c3c79050f5ad16256c6f087f730f22544a0a8fe520a60a4470e89552266547c8d390f52faa5f0c9cf94409bc35a2cc3c8951282a3f94829829102e6256c0438e1d12aa44ccc37805107ca378471e837f06025f54afc9a012cce4a1c70c94d29c7b3784b45987912a250547f290530522021c70e8955226611044ad805107ca54f4a8f895d1e8657e4a7f94971c7a58843e787d70a624a1cc0c921ab40318ec772803529fa68026f0d68b30f22544a0a8fe520a6021c70e89552266110431d895b00a20f94c2d8de122b603c470c951f27c23d0c79e895d2c42486cb0e87cea2b737847ba968b30f22544a0a8fe520a605cc4ad80872b4a38744aa913330de0f947af8f4706fe0c04bea915b1fde599c94391092bf202cc8a1510992aa18ec35285ab22123e048af94d92d0e3a1a70cd0532d1638744aa9133088201441f2837f06025f544ae91cf1e7a504c72a8e189ebf5054a9e951f2ef23d7a6f0d87912a20a44043803529fa3f748af9938b0f3256cb459053010e38744aa9133088218ecc37805107ca616ca3791d530f20c0cc468301234e3f94a9e8de129fe5d5481391271c3a2554b45905330de53fc6f0988d0c7647540439133088201441f2928706c26664a5480e301e21f5c75e80d501a658844af8295051a506c71e980333da5404702838520ae0ed4c825127a4363fbc79e80f9224e3d247ba82ad1d7a257ccc4905d1c16381c19382951cf1417682e87f70f96641ca5990b720b64ff4c0358799c3a2554829863b30de5a2c8ea895b226611041f2985b30f24a1caa680b31d7a148c298852f12be0dc42cf889128663d1cb0897d5313a0b8479d8fef20fa2574b35930f0aa2428c790964523c23d8447c84170892482c434839d1f1e0d8c02893271bce50bc25b98f51ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec2b55c95d2d56255444692c7338a256c88b895f333641dcc638956ad57616cb554e65aa223ec2c95ce71317d596e96599f29ce339c4c88895aa3c75ab4b5d8be3294a5daa738ce712f262562738d7932255398e43f888d12b9397ea4785ab12a60f941f5895f2ea22572895d12b250e1f32895cfb12256495c04384411cbe48747318e711cda5754197832d23c63ec48958087088257544ad832f065a1f343fd948f1f62495c220895703ea596c4a985ab1cd664ac1ee895112be39944ae51e3a3c647446fc8f3929e6583c4a88f632e1a2572735d4091101397e7d8895712b6397c735895d0f9a630444692872cb6254c2d5901728ea657cbae9508acb73ec4c5f89572256021c22080512cb616aca299877b0ee487473696f8a8a7523c1f2978512b944ae3f487ceb2231fdc3e6565b92b60144c5f8fb12cb664441f2946f22561fdc3e65911acb6167cc5f8fb1319a6442895d92512b249ec8d3988b250e1f32c88c95f322244c2b2dc9512f263ec492b965b12be0a4402882a903ea2564c05895d101a44ac11394d3250e1f32895d43f225562fec5f895f12ba2034a29895325f63ec477e888d23e661bc45787cf24ae437c0fa87df0fca1f744ac844130163dacc9682972d02254435491d71dee1cc49aa545392ba62fc80b895ea5f762fc4af8fb124ae437c0fa859f25f62544c05992d12ba446c4069226b17f62fca2985ab0b3e6572a29cfb124ae1144a2989590fbe1f3aa29d0df03ea1104043980b28a64f74bdc58bf92ae62fc4ad51dfa59e56f49e9ccdb2b56537ac5fc7f70f9949f693e8b6aa98f2244a6356df92ae3fbcb6f98bea20b437cc1d98ca9f63256c4ae87cd0ff23c4c3e78fb112a644144a8859f27a648f48ef967d1ffa02c414293130fca59e2989c951111e167c98991129ffb25442cf86a90d921f947fe53699d3e4da4aa594dc9f633ec4882895112ba167cb734fb19f62255c88289510b3e256caa8902d0f9a255494387fb1eba543ca69808f2e32446cc13895d12be4f4c8f9945f1f221e94c6c952d0bee4d72b8cd10512a25c645d18b5529424b34aa8902d326e3f544ad87cd0ff62b94cda92b31f6254e4668895728de32f464095f92d9a3d744ac915f2a1e31acb5c8bb92846255485798ff2b2642549f58fdd15a21f3c3f28891250e534c04787f30ff2021c2cf8cfb2b16021c12594bd28a608744ae82971c024f4c8f985f50d51562e7b78e772eca56f466d8f6712ba4f4c91e91f32b163c747b7942315ca255c1f28c81052e0a143548be30bea2dacc929093234e595cc48983c9e3b254410d917b205246d48eb91dd1e3a59f2aa8c95b220a2544aa887cd1eba1f3c94387e52a1e534c78793d312b93c3e88b895f0b3e3ec44ab8f0f238e46fc4aa90c51e4653847f58960a9c3052ccb098d929c25f627c8c9570602593aafcd10512a2256cafc8f5d0f9a4a1c080950f01ee02344aa929112b94416882945912b23ec47c893b1264e0a44b66902d12aa257412693d321365aa29d8d3b1264e2564b13829112ae400c4ae91c112b6400498d895f258e6714c6353b192aa4ec44ae4f9192b653fc56892a5220a4c9c5d192cd1faa1f34943945912b2457c3e78087197a0a446358cfb1f62255cafc8f5d15ca508c8bd99391f2200ccc8e92b52ad24c9c0438291174632044ab96cd205a54644aa8bb912ba34ec7b7939b1e7a3a0485782a9271a4f4ca1f978b31163344a699867011e5ae4c078e4b2242470c4af8d4d2ba64a8aab4d627222e257c1f58e5b12aa4ec44ae4e5ba64e0aa4b16814b032e066c0e44e4ba236392c72d8f38a20b44144a985ab2dce2572882c953220a51644ac94ff0f9a3c4c3e787e90fca55a414892870b5625749e999b323e659544af88b9273265143fd895ab28b4f4c0418def1bda379c2d58fb112ae65148bd95db12b646d4056953d247a469c7a3979912da433c3648fbd279e4fbaab4c95527622572882d10528b22562882c95b220a55a44a985ab12b6445cbe88d4d16d23ec4b48915f2846484caf5895ca4275544909928d1fba2b446408ba32c4e021cc8e962d22f631ac4ae8d3b025a06a495a96011d022d5c5dc97a9258544164aa929112b955a64ad8b6912a63ec46409569205a1f345d1895517724c1c3fd90af1ee61f3c57293ff0fd25bc49c69867256654e488295b3261a22344ae5105a05a2ee44aa8ba32d9a3534a11829112ba34ec88292c39ede021c8578f7327fe619c5728cfb28b23f7465e8ad132726434cb28c6b27365e2cb5d96b92b264fac9619765235e5fe4ade96cb28964f7cad58cd119b53ec67cb895aa5f7167c1488950a75356f4a6f53f1a64e083c88c8e8512ba267c0b9907d23ce4fc49d495cf111a11a487996132a665dd4933578f8522073cbc755cd87be0e2422695cca9f3080c9d480ad00fe1104aea94f8a32f34eca6f52c5a58a465c69d92fb1f61491e9c69674a393672c8e493eb197a51bc63f50078162401ac75d8eb248d57fe05795fea7430a149d09308a32f465c72e909ca1430a5c29c80d2a7d34fa4c844f7b9ef64282881d10312a13feec2d8ffaac6b5bccb1a8960b34366848b956278882589c4b058ef855663ba8a6d0ed229939de73b895aac630dc487696309c3b3874744509bb0b6426c4b05453a742514aad0d3a12b414bde99392f6ae33) (ReplayFast.packedGroup 6 0x5e34b8f8b6b253a2564c058441010e086ca5e8cd112b60cb42cf888f197a4e6cc8890df1e7a5af44aa8bb72b0e47fc9c68ae52cea34ecbf795e3201a633cac991af18d63e2c6a68fd6ae77254c99381f512aa5b34cd680b101662e8cb318b6b2d5625442cf8b55197a5cecc3497a12e365cb435a86c115a22b94bd4985f0d9e33ec7e894231fb65fbc97b971f201a578c63595931dfa35343e787dd25ba596a716d53d22f638b47179512b223254c1f580b312b2021cc888051242203bcc3b51ff8ff61f32908c9532a7a01447179210a00725644a993273016021c22094bd2d5625442cf86a924be3dd44aa900323fd567ecd680b10166254cb5589510b3e0a5c06080bf2b3e1aa45688af912aa3dd4228814b291a438cbe591ffa3fe37ac73851ff92a64c9cb3199372f1a5a149598955215e2e8cb558b551fa22ee49c696ad2bc63dbc0a58b6b253a33444ad83eb12a2167c4478cbd21be530402497a323fe40340ef980f23b242542ab91b1275a254c9938ba31fa24e34b568b6b18d6567477e98c130da32046a68ae525364e0a6fdc95307d602c405989590882021cb5589510b3e57546fd82972b3e1aa44aa8f75320611440a5988906f238426fdc953264e52b44ac808708824864aea83eb01625aaca5e821b30c240a40248dfb2042550c7d080b305c2395c18d92870f993e867d082d925b63e7c71696c3241937ee7178dfb1f3e4524bd8565b9a76596acacd4bf32b21f42b55c9592d560a4401a808729fa3a329e3d34b101a4f1ab55d6ab12b2495c2208291010e2e8c67d8cbd204625545dc97e103ea42bc926960d2006257469d902925565e2c4468e713336148c29685310a5e54445688ae518d6671cbca8fb7222a1bbcca99423256a167c351895316d64784bde9297215a2f8c9f2950b30ce5e8caf199bf1f1a596a811d02312b95f7e2d597dea047408c4ab888d33364e4abd0c1fd17c65b3492b97a123aa167cc348ae515a2508cc8699a0a72756744ad93932a21408eb55895924ae110414880872c962e8c67d8cbd20463ccc9018fe512b63f749cd8ad1254a4b347ea8cd12a0a5aac4ac895d111a14bc298999b2aca3edca88895f12a63d1cbbc9084aa0b1f3c3f496212a0a54cc83596bd1e7a41f4c308bb727fe38a4715895d1a765b340fe80cd043231ac4468be3035240a495a978d16ae5e84a4e98cf235e49f4c9e8d4d101a5fdcba8527da53a49f4b5f52039e662564148803324063a347538ea900663d04b5589590522021c059852328ba035c026895b12ba1bbc86d94a92601480e7a09203338a14bcce3895cb38b00cc4ac82911d19480e01989590522591c746c08729fe457c8bd4f33ad5625647998e8d1e8200cc92b82910882021c71d983f025a6324901825d297a080c0fa93a1338a39aca47940923fa47dc44996eb1f1643a44af82e112b65f3c4a9924132293a364ac96ab1e66495c0438441052252f41018e3b319260fcb258f391d1a16acb688f8112a6577c7ba90532d56495c14889590882021c71d983f025a6324901825d297a07d4b6693350a06256a829c95f07d6414a746ce6b291e414c77e895ca0a7257c170920ab22b1b2cc8a5409a4ae11040438291307e04b4ce294bd2d9a4e849eb986922f61fa43e7895d10365442799d257010e110414894bd025a60fc7a397790066671486b895cb38b5b442cf91fca0475aac4ac925708820a440439023338a3d1c799983f297a04b4a0497792da2167c8294f33a04667147a396ab1e66408cce296ab12b2495c2208087081a102c74697711d0a256cb55925712b22574753888d1f6e254cce38e5f0dde44547a38ea908820a44043964b1fba4914c6090db296654f4028962931d60d74a54958e9e673cccbbc895b00663d1cb55895924ae0a44043964b1fba54f4026917b01ae457ca548fe926021bbc4ae4f339e8e3a9cb55895924ae110414880872c96086c4ae9029111a671c88a86ef1cbe47847998fe50832256c019924529fe541caa0968c9e675aac92b895912ba3a9c4468fb712a6671c72f86ef1e8e3aa42208291010e592c4ad8fdd1dea436c4af953d00a258a4c7587e929525dd479953019e8e495cb25953d1d4e3aa4148930112be257444697952c52523cc765023ad56256492b84410522021cb258f410a6216cc7f29409204610343e7962130c254ca811d6ab12b2495cb258f411fca16cc22090232d56256492b964b1e823f942d9853117465b340fe81f52e2a53a4352917717c62edc6358b6b2cc65a1436786c715ca679c7e7991d271a634ca4e8f2f0fd21f3a797d6ab12b211040438cfb197a5754b5e8f3d12ba34ecb56927319a23bf4cdf87cf319e35349d68f2f0fba46bccf95023a0464d2c73159f3ab7a4b74cf95409a97a106c2069408b38b67143f487cf2c8e14bcce3895ca813632471d94091f164f8ace2d6ab24ae0a444ac80872c966714058895d111a666ca88946128716716ce296ab12b24b1c19694ad1cae39544ae888d33365444732943f1ef2256aa1fc0512c9e473c4af880d287d67164a985ab2482671c4ae543983fa256422094391fca63aa963d6ab24ae2564043964b2a7a3f2c019934d28ba51827e5c9592c963f94a7c8f389ccb4a1c3e6565b997a61b4cc797c72dfe56f4b2d53c7b206257aa38d471278e3992b55d6ab1f96)) (q (ReplayFast.packedGroup 6 0x4a1c73e5207872e481ca5990b5248a592282ccb6b33ce25445ab9058afaf5f5c4ad59a197466594cd093eb33ea3ada82cc95316d64f9482c563ba5a64b1297ece6112ba34ec86c974d25fa58eaa79d4f32a3d5c86ade98d129bd66de8da84b901a93e065d198b52a893b26a659292b3371f7c37c889f2fca4564ab24dfb92ba37ec3ef87cf111a666c6fd86f90fbe3b249df8f8112be66dcb9085230a6214bca889115338e5e547db960727ae523c78d89530e823c044a88fa512ae5b442608051294e4b7c97193f924b63cd43bf4e2588823892c5fd1b509726262b90c95d2e4225442cf8dfb317e1f7c7b4590f843226cc1115721852204040408dfb2e42643c7ee989912ba46d4aeb57219bf602ccbc9583983ea60e27c0cdfb1f025c844ad4f81b17e3e02b0acbe3174655bcb3a95852c2a5264c2f57d7a3165f5ac15d9bf30553e2e4ad8cd125813e067c08f8b111a2572957d189255e44b2cc4c52d1f6145162209144ad373acca73992ca12b4254b4d982a9ed33da46fd59b7b36e37eac5fcdfb0a5e5e4ac8ad91512a961465d198513369515e059852328ad39c673898beac3f25449a4961f3312257444683eb12a24d2499382912c425e4c0598051282a256c9b38f912a3e5de403d94bd333e63b49ca598992b250547f2561f92ba22344a893492c3e5fa4cc4820300a24814b10988d07d6473c9b3895ab3131f7c4a8817307d64464cc491bd089a0f1c23183b312b6499cc6097bb0f9e07449438e330166014473c561f92a205cc1f59349264e0a444ae8959245e021cb0f953d1ebe547ca0a97fd292e3d0c101808b2bde600ca5e9989301654cc1e3846907663cf4b098531257a49b4cd48e4d28c9588694397baaa674c9c043895105221f3c98a95332c4238aab0fc95912a2377c18095bf2c3e5e3c84289512f1e04b481495bf20fa0c044ac961f05c23d1c043922f12ba2234148820f2eea4c548d48f3d2e0e533c066948512b646d40d3994d1e5211a402891e72b223de483c5775810e254414897750e7a647cba989512eea021c917817312ba41fc1488449089a1034a0587cf21e602cc08780d6a0ff41fc23483b324ce5d0c0e8961306aa40ac8f0881b2a221f3aba9cf3d27f24542842d085331211a41d98959264e2544148980b025a021c91781732ea63cf4c30825727e2486474e942a9c5761848d4c08732722542bc7d5bf20fa0c044ac961f05c24c9c0438951245e2574446817305225e3c10c91a907d625744a88e2b2dc63cf498e814121d20e5c1c49017070e3a1a8d4d2192a660d6cbba91a923fa0ecc1e781cd202a41fac0fd81f2ca15fee4af895b2ff6255aaadccd1275964be4a98b69325d673666d9632b0bb672c73b52c1a58261748c599ccad5732f46689094aadf25545dc956e9e3f4a7478f9812a48f4e348f14dfb9bf625727e8cb5512a23f4494e9246ad335a648bc4dfb9bf65aacaad8950b1a3612c8d898d0a8db07bc34b946d27b537ee6fd96ab12a262cc365931f2e5a2564b55895124ae435c7ee8dfb31661b2ca078441010e4e94447859f27ba3a8ca5e821b3016034c7018edf200e40a47f793d10d0e41244ad912b0d2a422c2e98880a63f223c298852f1f6d62ce6fd93a52d5625444aa940f12ae223c2cf98b2a81f25642208dfb1fba5aac4a8888f281e257c05980b1015a02bc98f9903015e37ecb558951111e256405880b324ae1104043859f065a3f94bbc8f4521ae4474bc288191e26458492f93dd26d23ad481e85db24493c4e6fd96ab12a2167c4ac8cd12f0a22e445480b31e26223c92b9021015e0cb4bbc87cf274a2d547ee8ad11fa252849c78ba3335a420c640991d2f1a32f48d09269338642544ad985f19f6503c6a6895f2f463a4c75b97c719b6510cad58ce719d246c43f287c70aae59fac81cea312aa07d4c814ea3a4ae110404389510b3e223c92086cb24be4f747db972d2f0a666c81e8ea321ae40a48bd9369236a176c9e85021b182256a6fdd6ab12a225646fd95fd2052435c8108dfb12b257f481493a1050a07f4b9d8953264e110404396ab12a2167c447953f01a63b7c06791d7245a1a5c7108f8b1be6257a86bc59f111e1fa486b999b2a221f3a710c95b03fa4c9c22082851c424e847f2804f1bee1f34a29919a9bf75aac4a88dfb0b3e5cec4478f8b2f0a21fcccd934b103254444ad96ab12a2167c4a993dd291e257cad189590882021c3e787e927ea033cc1f87cd250e1fdc4ab80512dbd5c1e4ac8441010e4864aea9706b07f25644a993270882021cc1f98c91c7652f49059207040607fc956841322d252b46fa9872b167435cccd951131661f34b4c895a9bf75aac4a88dfb2d562544c6696ab12a25bd44aa89530296114499389592d562544b9d916d12ae07d4220934b1032206c9e399f927c644c4a88895b1db2561c79e96990f9937eec66895eb16739c4c5f5699a50e1fec7d1516da2da5a6440c951131655cee4ad80b32e76255c3fb87ccae775aac4a8973b319a257ab9dd73b016637ec3f487ce9bf725644a993270882021cb558dfb065a256cacf94bd0436400c05889512d663dd4908500395a2400cc8893b2a00725644a993272b3e1104043821b1bf60cb41f599ad016202ccb55895120061afc71696ab12a202cccd68dfb19f6567cb318953264e2e8c5aa8fd1323a) (q (ReplayFast.packedGroup 6 0x5274b558f67284607d4bf1895d12a2227c2c991a12c5e2b4480b8e7112be3534a3a853108a242fcbf491151ef60ef4947933916d2052c8ba4e939bf6495cbdd8cd118d64fac8ac8cbd2b325d9466d8cfb12b62e8c5aa94a1259a2b947e3991d24f64bc45f1978d337e39dcade8fd5256a5274b558f6703ea3a4c9cd95ab24ae07d46fd8451300611044ae8951113e3f7480b8e711a9a02ccbd28e7f25a65e2c8cb5599af7637ec92b8087088207d4bf1895d12a2227c2c98c972b32566c75994e71d6245fc86f8957301660ec7b598ef052e632cb01930520923b54a4f844930961cb47a5837107ba47ac0a18ed9240d39de73b8f4d2759545ebf29564a2b3256cbff895712a2257444f87df0df2456492b97bb088207d4bf185931bf63f74a8b97932c4244544af80b328ea4e54a64976108a242fc7d18e7f078e459476c98e4af775f8c4ae8951113e164c4ad895931e21f7c37c91592f7644549bc87f90fe65954b3e97111d1e3fdcca790712cfe43ac3648ed70aa254ac76a57e392ba5f8c80b895ea5e34bc46ef8de4a20b021cacc959b1d66539c88259cda8c66732bf1c52f2fc6405c4ae57e39a9a5f8c3f387ceafc7256c29787cd0fee255c6fd83dd06e25f8c2288c8118d6254492b8ba316aa52849668ea71d4a50645728fc7323a4684c2f96772d723f5495a949d15a25ea40fa90af28463a7c2c98cfb26e21104b1894db333a33445f191612c2a5e8c5dc8e9327d646047b796ff30ba5c8cade8f6728c6336cb1997a525a64b1473883c7079248ac73e8b690552410a9b8c52f2f262562bf1c95b0a5e25442c98dfb12aa5f8c36585030c7245844af937123763ffc1b8846f304225544ae889f12b657f49d090d31da2457c8034fffaf262562826c95d113e41347ff9982a54b619429180b3216a2564043844112aa37ec4ad895d12be0dc49528be303fa11bc14295fd2742568435186a10d2e417c71390292af23b544a88f4f113e3fbcad89048a54b37ec4af83711a9a495c291852f0a6202cc85a8959010e11044aa895b12ba4a94148964b2d5e50c444699a912ae50547f293ab1fca37ec4ae852f0a6266a44ab83dd06e2495c7bd8f470dde5de49f095ef1f124ee29d5d61f27561cf483e86ef2b7e5444a79987b2d614a96297853112ba4a94cd48c80b0cb405c4ae53ab8b5614bc2989257010e2554365895b12ba64bca8899152d6215a481493ab30ca643ac97cfe51bf6255c1ee837124ae3d1cbbc93e12bde3e2671283c722c94a9667d92571746148c56892a5259a14b4997991d2f1a31ac572942332e666fcbe395bd1faa4ad4a4e90b52d563d9c5db8b551fb22554bf4ccfb24ae2e8c2918ad1254a4b34296932f323a5e346358ae5284665cccdf97c72b7a25442c9852f0a62256c4ae9849222a3decb2a8ea90dde54acbf4895d12a2227c2c98bcd179e39d4aa486891daa3d2425b86c11f121ce2bf4d6c72e4653dc97a97a525a64b14ac68ce719d21f1c3e487bf2cfa3b5285acc6b1bf6256c92b8ba319f6462cbff8957190242d46a697e912a22d54a3794a1259a3f54c40991d256a4aecc9797931bf611bc4ad97ff1902495c5d197e916aa52849668fd518d625444ab946f3102647495a92bb16d2468485a8d4d231633ec291852d0d2e5eac78f8ad115ca59dca11957130565f1cade8f671a765b2c9699380b25f2f8cbc696b9301e5f1c84a95bd1ece5e4c291852d325e5c8ca7b97a525a65b14962538199f6495c4a891a112b65ffc4ab8dfb28de3204ab897c72b7a257444f85932c062da45aa87df176e31ac9c096cb12ba495c5d18cfb19a25d6c66d90ed29be4a4c73a9468a1db43b48d657e99bf642d46a6895b2ffe32044ab8c6b24ae2e8c67d97e917c65294ca18ae530de4a0cb788b69259a3f54c8e92b525766144b5c980f2f8e4254ade8f6732de256c6fd87df0fae257444693bf12aa1b2c2de98e12f265ac429786a120be58e43d287a71dd2610acb7cb571a765b2c96997930a462b44b658dfb12b611bcca1986f16d2508c3ef87d70fe61fe4572895d2ffe22349bb94a51902462c5db895518d6495c5d18cfb0d2e3a3c668975b19b6537ccb790c92aba4a4abf4d79319f6256cbff8c8118d6495c5d1852315a24a94966852d265e6474bc696b9301e5f1cade9083212a3d9c297853101660a4485a8d4d12ae462c5db895512ba3344bad97a525a64b14ac685ab30925eec44697e9222a4bd43f9965531325c8c755852d28462b942918ad112ba1be43ef8bb712aa37ec92b8ba328de531c8c7992930b13aae5ab985f1a763aaca6f5851a4ae2e8c4ad994315ca4a0c9668dfb2ffe255cb78991d12ba6144b3b93731e6d42d680b895ca16331fc4ab8c6b22fe4facc2e557196d22d54ab890b13385458674f8ea70a5e4582881c951263a440ac28d25717462d5ca5092cd12a237ec57296f1323a5e345f1986f2d822da45db981330a138365d198b527d64604706985cb0a34e34c28549f92ba405c4af56f1ade2527c7e353bba7762ee2ac9d3e929ed4ea696793a8b31f31accc7986d28c632f4a379908ae0b31ac7c69705197a564cb5557059bf651bc4ab97ff12b55c8656893e9976e5fbc9f4554597464e34b3a9544a7d331ac5d1972329964fa2cb4ccfb32d25c82cbccba3339665e4b8250338646011c1b090329cfb) (ReplayFast.packedGroup 6 0x2572b78cbe330de2da27eac95d1faa405c4af4fd59976495c5d1895b31822b9494192cd1faa31ac6fd97ff12ae5bc4c8e92b5284632048c58f5b19f65e4c2918ad11f925b046fd895b31825ffc4ab97930a6202cc1ee837124ae3d6ca0a895d0df20a449bb81f531de11449cc983921fe01eca6b91a71e72481488d94e51e8e4974a88958508c643bca1a8f6b1d4143fe92b8f5b1bf64e64228895b2ffe255cc6098ef03ea14bc298852301660f741b8829112ba525c87f8f3d05be16acb898225045a08a4afd95af323659c477a880d2aca39bc1cc958523de5394c04987cae2711446fd98ef24ae07d41b8895b12ba643c10f9029087e50d477a880d2aca5614b895377af26256c65d98c128463d6c5728bb726ee34ec6fd895b2ffe255cb78925717462edc9c6852315a24a0c9668fd518d6647495a8c8119f642d4a659867293a669c84a97c7235e56f4a73895d1d5a5d24365852f0a62256ca9d85ab2d36353477a856f12425594ac28ed3303d5a6e67d975b29bd5b064aa8bb9215e5b04b4d938d32ca2f8c95d986723c6669cb6399a13056556cb9195bd29ee3d9c730958d19a24bd2730ce6124123534b1d5209a02e2572a1ac3dd286a482411982392ab256bac1cc95d24ae020412698391fce446cb6c569ba4ae07d44ae86f90fbe0a4475994e72d365eb486f911b01023f9cb6cc7bb2db14dde92b8ba30a462b44c60942315ca37ecbff89571f926594b78938d016632ec64087df18d62574cd08be30d2e4ddc4ae86f90fbe495c14881fd2f5a22340408101333d4ddebb2888d27d64ddc3eb93951d1e5aec3fc87f32a0655727e4d42315ca3f24c86904b16ad669eb5c8ba3334e38dc5f194ab231d3d6e7ad979312b63d6c3e687f92f762554365895124ae60842c993dd2fc6257444f89590882021cc05821b2052545c92b8ba316aa52849668fd518d62544bdd959915ca3f1cc8e92b52342164c4ae889f12aa3d6c9ee895908821b2cc108087043640a493f985f2cee52745db942315a23f6465e938d12b61f343fb8c812d7238dcb558e2512ae1fcc3fc8cfb19a262d43e687f712ae37ec1ee8959010e110494380b108de4534196832f291657b43e7915f27ea0394b6f58b597c662d492f954527d61ad436097c722be519cade8f6722f646d48d997451dc25574c2598d12d8e5794b9192f52b1a398496290171a99545e4af856f1242545cae084b3260a1f3c8ee86b50d824cf4b3c85db0d12493c91f4f5b92a25eecacc942315ca2edc4ae889f0b2646845aa8c6b1bf6495c5d1852315a23d6c4ab8c81254a2f8cc37869716d25eacb0193eb27424a945f18697050a37ec237895b12a25f8cbdd89550a62545c4af80b312ba227cc7880872bfa4534814833527da4122c78c95b12ba63c465d8951113e4a945f186971d1e1be43ef8f5b190231ac92b8ba32f7656646fd986f2f564fac5b4828503fa255c2918ad10a6202cca118ae5176e2554bf1859316aa648c88a984926f262fcb2a92af2f5a67a485a53a192b232f49d08ec93096642a764cba330da3b24bb252a5af7656647ad8c8112ae5f8c9528cfb24ae25445aa852330be2edc6358ba329424b345728fc7323a4684b3b96b928462b44cb993eb32f237eca378b692fde4fa4a3197c72b7a3f5495a949d2dfe3d9c4ad895512ba666c6a687df0a62227c9bb8cd12eb65e9488a8f7b25a64b14754952b2a9248aca7397491a76537a952ccbd19f6495c4a897bb2b322d54291985f176e31ac5d194a1259a2b947e3991d234259dc7ad8c812d72508c568997327d665e44aa95452f8e56f47ea92b5293a5bfc7b3895d12b633449528cdb30ca539c7568d4d2e92530c96795ab1a76537aa8bd51712b93d6e4a897bb2b322d54291985f176e495c5d18ae51f8e4e344aa86cb12ba227c2c9895b2ffe1fdc7ad981d12b21f5ccd587e50fba462480391e317c625442c997bb12aa1b2c4ad8f5b0fee1f5c3f287dd23125ffc65e917f16aa2edcacc942315ca495c5d1852315a23f6463596c730da642a803cdfb06e2148c4aa86cb0b26256c0fe846f2bfa4e84350900721a64f12c85ccd1254946264ae8951113e2f345e78e7523125574344990b0c1222b48269983248620dcc745599b182256abddc95b318237ecbdd927b25e262d4acc8e93190225444ae97e3233a66a2c5acbe316aa2b947e389512342495c5d198b52ade58bcc2f5599ab32040c6f58de91bce5eec93d808703ea37ec4ad895f08a20dc4c01832d2532320463f87f730fe3fa4023939f2bfe425c79c830d029250d294cd7e312ba254494c919d33514a66bdd895f2532255c023895f1bf60f7492b97bb17462d54a5092cd1faa31ac5728fc7323a4ad493d92f117c65e34a4e94e72d723e2c0fa90bf08c611a422883711a9a040c668808712ba254444f8593234233ec7a281492a4e3f74a1a8ad1296649a48ac93eb197a6174bb295bd1ece336c7c38de924ae021c22081f512b62574a5199c12362632cba283271d0639ca7c3d5ab078e3e1cbd290330f9a457c9698d3b1cfa537c703951d22514a666fd895703ea1144c01832d217e49ec8d399572a7a0f2494c5599a02e2572749d49f1d2631ac9f59159197a5664bb28cfb12b65eec6fd925719a22e8c5aa94a1259a2b947e3991d24f64bc45f1978d337e39dcade8fd5256a)))) (q (q (ReplayFast.packedGroup 6 0x25445db938d20322d54c0996752bc6254cb8291af259e462c65e8c6b337e37ec9d694bf2b7a2b44a6f97ef2b56663c66d50839bf63d6c4a9986f2846495c5d1966316d62b94cf3918b12b211044ab8c8121060f94aa294152c963f9495e988d07860f1c9ba554592ba37bc6f5978b1a7633ec8c58eb3197a495c5d18f5b2cc62daccf3991d2f1a31acb5c980f2d5646bc9678bb7203225445aa98132a8a5f1cade8dfd2b26537a95fd27b231625640438df11bd64e6c2208dfb1eb6254c6a58d4d07be4afc6a6895d1dea40644ae94f52df54afe4ab805105be4afc6ed8ddd1bbe0c0c88898751eee4a1c73699ab24394afe69d8cfb23163d6c5b58ae533ce598c92b8ba321063acc65e991d2f1a32046fd8c6b2d72603cb5591af12ae254c1ef986f28462564043844119a24eb4ade97212c9648bc7f295d5257a0d6cc469119257e5732b90cc6b176e3d6c5b599e72032462c65e925719f625445aa98132a8a336cad592fd2b1a4bd46fe9720a4f7462c4ac8087203211046fd8f5b12ba49ec8b88d4b1a9a3bbcc268921065a655cc6c8f4512ae3fa4883903906a654449b6921ca2e3462c4ac8dfb24f63d6c4ae901922e2320463f982f1dea53d4b7d5171a31637ec92b8cd1215e3d6c4a9986f28462e8cb318b6b15ca679cc8e978d2e3e37c46f5939b12ba37bcbc58eb3203232f469d8cfb2576633c8d792cf22e25ab482c97bd1bfa2b428b8d18b19a237c46f5939b12ba37bcbc58eb3197a34ec67d99c3275a56f4a6f95ab19b65d9463593eaa033462c65e89591bf634ec7ad96852cc62dac4a9895d24ae2e8c67d8955177264dc4ad8cd1203232048b8895f1a964364bff8deb1be23acc895939b0a4614b45688f3715ca4a2c9649247284643e49c68fdf3066670c6358be3256654e47c593ad334246bc8ef57ff92b65ffc3fd852d0f995ffe7ad968524ae598cc9b8955215e2ee45d18b6b2ffe530480c89571bf6602ca7d8b55294254349c69867256654e44a894e712ba45c44af90d91a9632048c5895919a2256c65e8d3b19f62b9487c981318d62f8c923976b2f463e0470699b92e464ea2c05d7ff2032255c92b895503ea462c4ac84411bf63d6c4a9895d325a437c79e8951301648042cf829724f20aa402898a2afff40644ab89551eb6254c6f3992b016614b49d35171a032255c8c589591bf625547ad8eef065e0cb4c6c5019a31625646fd895503ea3d6c4a9901912be0dc41ef8eef065e0cb4c3882a922e140664ad895d1dea439480c518ba316255cbff895aa317256cbff8d3b19f63d6c4a98dfb28de3f4cb319257174661bc5f190831902256c8c58cd118d66474bc696b932862b9482c9451235e1f7c4a893e516ae2dac4ae8fdd0f9e5e74298852f23025f5cade8fc319f632044ad994315ca3d6c4a98dfb28de495c5d1986f17c6416463596631fa66474bc696b916ae25449f28b6b1fba5e748c097d72b7a1f7c3e7852f0a6234ec841918b19a251448d787d7250e0a444ae86f900a20f9486c9823267654ecc909647244e46d4b7583c33132622c8814fc392be35341b896cb2e9a44549134e0da7d65ae46688e0d25e1489e67d8c6b24ae2e8c7ad966312a637eca378fd3323a61bc5f1978d2d724604beb95bd27d62544148895d0df21f7c668952907ca34ecc9091b53132489c22080872c3e3f0cce68eb31ede4c7471d8e86a44f31ac7ad89531bf651bc69d895d19f632ec913986d22365d6cb0f8fc2b39b5c8cce653a9a9ee46bc9d4559395a2564aa47cf5b12a62574a4783df2b8e5feac4cc0b30a466262756cf5b16d6495c5d18cfb1d5a5a5c91552f199a239da923cba312aa2ee48579246a1f343e4978510b92ba02c488556f1a4ae2e8c7ec92932de25b1a9e8c95127a251fc81498dca937325464b8eb329ce526c882877721be3d5c7b5967e9eb737ec4ad92571eb63f544ac84412c96527c0fe846f20be1f343fb8957282a3f94ae7915f29f1527e4ad949f1eb63f544ac92572c960a446fd895d2482602cb66820329d2547c7ea895924ae3d6c04382912482643c814949f12ba5ac47a38f5b24ae3f544ac82912482527cc0596cd2a225f7aa8fd51f12ae4394cd45241a93e49047ea89591eb6495cb258dfb30fe256ca4f94151fca52ec14893150166148c29896af22f664544ac92572c9637eca0a8fe508820a444ae8f471dea5de49f0895f1fd238941ee98151e7a0f1c95e5915b22a3cecac296d30ad23d7c1bf83012fa93d7e92b964b1bf650547f284411ebe5de48139119218a45f298ac95b293e3d6c7ea895929763f743e7931522f561fe4ad8f5b1faa2564a4f94bb12ae61fc872917b1fd2255a8bdd25712b2592c04384410522256c8bd993900663f947e592192baa3d1cc3096d32d9a53a4c8a54bba4ae592c0438441052237ec0fa980b045a08bc88c832d1fca3d7ca9e803312ae1fdc8bc549f9faa25647ad8dfb12b62554a4f94bb282a00cc05789571fd261fc86e4fd59faa3d6c6fd895b2ffe255ca0a92572c963f9404387df05222574bc9895f1fba4514101988d240a572c19d917b236a648a8a2c95b1eb63f54bc9895f1fba451492b8dfb2ffe255ca0a964b052225747a3953d2d5e2234c979394a28b495cbc9895f1faa37ec7ad895b2ffe255ca0a9145205252ec4aa895d28b25ac4a885793a02e) (q (ReplayFast.packedGroup 6 0x257c6f690191bf63d6c4a9895d284661bc9a98de9243e4e5cbc58b55309a2edca868dfd15a154366a68d3b19f65af492b8ba31eb6598c5b594a12a1a6474c338be32d5a254c6f6968518d63f3ca4e9705235e4b3c8c58cbd337e256c6fd929d2ed65b1ccc797c72b7a537ca7b918331822b929a9cf5b1bf6254cc378ded203237f44ad98c11eb637ec4a9895f2e3e3cf49a9918b12b2021c1ef895b1ede2d540b99349327244ecb57953d0fd203bc7c887f70fa13dbe5728d3b19f65af492b8ba31eb6598c5b58ad125166474c338dfb12a661bc5f196ad1bda5a146358fcf293a5c148d7918b197a66fc4af971f1e7a01148d28bb71ede508c9a994c11a9a256c80c895d2f3a663cbe395bd2d965d348c194f729be58ecacb90c927ce454c8d887cf2b1a1f7494f967d26ca3202c26d18b12b237ec7ad984caedb37ec7ad895330de37f480c51a59bf63d6c4a983df231646944ac5353ae3e53046358dfb1eb6254c4af83df1a9a37b4b5e918b197a256469d968516d6495c67d80b30a4614b49a98ad115ca3cdc5f194232eda4bdcb568fcf293a5c14cdf91af32ae34ec67d852315a214b45728f5b12a6508c5b58f372eda4bdcb428c6b01664d4c5f18fcf293a37b4b5e96ad2e0a46bc8c58cbd337e5c7ca608d4d12be25646fd895d24ae2e8c6f4921f272e5e2c5aa92cf2f3a663cbe395bd29be53dc8c1984d176d655e79e80452d5e2d54bce998f2f8e56f4cab91a5176d655e4ae8d3b2d965d347ad8ae515a2256c92b918b197a2dac5d18cfb230653dca6f963b27ce46c4ac68cd125e946968d2984cad5f462c4ac82912d5d6136c2699569fcb462c4ac8fe527c137b66fd971f1eb6254c6f691032316256492b80872d0a2e8cb318fd3323a5af4c3392b318d65274917917f12b61fdc4a88cbd1a7633ec7ee83ab29fa66fc7c696ab235e587c4ad90e512ba3bd4b7d561f92be3534b0f8c7f22163344c2e8dfb1eb6254c0b9971f15ca14b4cac9162b0bb4fac5f1985d2eca56f469d96cb24ae2e8c7ad895b2032462c4ac895129762edc7ee8ad130c65b1c4a98c6b27ca2d5c65e8b6b19f6587c63f985319a253dcb1d9423254d37b64a8922f12b61fdcb8f918b12b2379c6f69666a45f2574446895118d648bcb78961f12ad5bc6b78971f24ae462c4ac844103ea64b2b78cd3b19f6462c7ad968524ae2e8cb318fd3323a5af4c3392b32a7232f45ab8bb729fa66fcb5591af19024fac4a88dfb12a64f945b596f119025af492b8ba31eb6598c7e9991d30ce5ae46fd89532e063b949f55703a316256c65e970325e15bc6ade92b11fba2b44b7898c112b55bc6572942330de5bc47648be3279653daa7ed6bd1bf63d6c4a98ee5ad5a61bc5f1561f9bf60dc48c5895908823d6cb0f8952a45f254492b8291231625646fd922f2c96021c64096bd17463d6cb318fd3323a619c63596b912a6255c1f29685256654e40b9971f197a34ec67d8de729ce00d40e780491dca040c881980f29fa47e47ba83cf2d560cac19191af30de505414f8be31fca5ab49f5996930aa67b4b668203311a1aac90291cf2b9603bc83e80d729226692c2ad18b12b2021c148803529fa3d6c4a980491bf60f944ad901912ba257c4909959076e6152cb4d18b197a256492b964b1bf6255ca0a8fe51eb6254c0b983e51dca0a7c0e7895b020600d402491f906460f3c6f4922f1a762574cb4927b231625642208dfb202a0ecc92c596992be352c86c92cf19a265a2cd2c5350e65587e7ee961ea563257469d92b12e9a257c6a599a4ad7b5c7c8c589591bf63d6c4a996bd2106040c95f895102e648bc1488035332a4064b8f96bd0206462c4ac80871e9239d47d5895d27e603343f493fab32b255c1f299951dca0ab4b775153a2a6406295fcdfb24ae5c7cb5e8f5b12a63eac8c58959257e5a14b3190af176e5ca495990831e1a61bc5f18cd11a9a021ca3c94c112ba39d4bf595f712b646c4a659019197a34ec5b58ba319f631aca4e98cf235e4b3ccd1895d2e3e40647f086f52d7a040c8c58959010e4fcc3b093b90e721fa48da9457019a167c9ee59a392ae3204b5c980f32d24faccd18fdd15a23cdc7e8852d0ff66562786cf0d12b64064b8f8fe10e022484afb93b328f23eac8d896bd299642bc8c58cbd12b237ec69d8f5b12a633ec668994129ea2b94c37895719023a045f183e5319e31ac8d796b9301e4eb4ade972102e648bc89d9151055a5bba786c95d12b63bd44ae90192fca5c7c7f0895b0e0224845e78dfb1eb6254ca888f3b30de12cc78690b70cb2195c9ad548f87ca523a841cdfb11263d6cb8f947912a625744479102a57f3d6cb3190af176e5ca4bc68be31eb6254cc378dfaa4f70eb46fd571f9eb6254c6fd971f30de2f8a9a9cf5b12a637ec0c2846f03fa4d4ab8fc95b2e3e14b43fd87ccae3f495c5d18f5b2cc62dac57299e7323a5e34b8f8df11bd64e6c4ae8def2f16462c65e8d3b19f649ec5db92bf21061fdcc098c7f25a26044b5591af259e31ac7ad8b6b15ca495ca11918b12ba37bc6f5978b197a34ec67d8cd1297e4eb45688f372b7a66849e95813a4f64afc841942315ca604c93d92bf2106495c6fd918b12b2021c22094152c963f947f495d4b0271fdc6f88deb273633444ae8def1bd65e2c69d8cfb24ae2e8c7ad966316d6679cc8e978d2e3e) (ReplayFast.packedGroup 6 0x148ca4895572076255caa6853112ba14bcc418523016651c44aa895b1bd237ac84c81032a6237eca3789592d4a423c0c098711e8e54449e78e1d23824cb48629700a11f31ac81d8c8128e2555c8478be3264e2e8c4ab954d0a462b44997956f27d6539c6fd946f197a5d944ae895512b633446f48de7177242bc9558ae525064b34c9b92b51d025e34b5c92c133964bc467d95bd1ece012405982a907ca54c471a8b5530be5e8cb9194f729524ccc0e4814b307952464a88291292d5a9614896a4a11f40ec4ab810312ba54c414280b1211e5244bbb5557aaae256a81dc95b12ba54c4985903b2cf63e5c8728f270fd2546c9e780b30206620c4a890a1336e4d0c44f8ee2a8e340b4c2d9471238d546e3f4951aacb3052c154902d2d9a5c5c8919659011e4a1479c5989aa9a534ac67d8cf33113ec6c678fb0a4af633c7d85405b19e5012942d8cf250965eec67997aa8e3633ca385077b19e41dab7ed8cf2df951b6c67946cacb3633cb2c5121b19e4482b1ad8cf2c6960f6c67983cb0b7633cc2d5741b19e5d0291ed8cf247940dec679036a383633c8e05805b19e60128c8d8cf2321512ec67944aa30f633c8c355d1b19e57427fdd8cf1ff54c2ec67930aaa63633ca985575b19e55d270ed8cf1c394a46c679290b1f3633cc7c5519b19e5462940d8cf25016106c679840abb3633caec58f3b19e63ca886d8cf22195bcec6796f2a62f633c98b51c7b19e471ab41d8cf2d0539eec678e7aaa5b633ca965883b19e620a897d8cf225d4f3ec6793cea4c7633c9315011b19e4042816d8cf20595b6ec6796daa2d7633c8b557c5b19e5f12a09d8cf28255726c6795c8a37f633c8df597db19e65f2cecd9d9319f633c92b8f5b16d62e8c7e98dfb231625649a9832f1eb6254c1969871291e633cb8f901924ae2e8cbde98c112b55ef6572942305525ef4568966512ae0144c9296a32a7a4e9c9354fd3976e4e347e9928b2eda2b429a9d18b12b2021c9a98ded2316256492b8087319e5c7c80c84411bf63d6c5b58ba30f9e1f9c568928b271a2edc0fa9119218a4eecbb88b55253a5ea4cdd992723254d4ec679257231625642208dfb1eb62e8c4a88fd3271a2edc0fa911927765dc26f6d8cf1eb6495c5d185230a5a2b4457294232f79523e4ad90191bf63d6ca478952b19f633c4ae8ded20324d4cbf2895b1dea54443e658cf99a2256cb8f8dfb1eb6254c94387f70ff6255c1f298cf1bfa0614cb682a7211e3cf470494649bfb37b480c8be31bfa5af492b8ba31eb6598c5b5895b0ff62b94cf3991d30ce1fdc640918b197a5ab4ce18cd1319e33ec86c8ce719d21f243ce92b128463d6c5b5895b0ff63cdc56896bd24ae2e8cb318ae533ce6474c3387f71902462c65e96ad33865c7c66898cf2982254c4ab80511bf60f949438cfb1f2246945db99652d8e5da475b92f12b7a592c5aa972529ee3d6c4a98dfb12b61fdc4ab83e5319e4a1c7c8964b16aa4d4c69d8cfb23165a1492b8ba32cc62dac3fd8ae533ce6474b5e9867256654e46408cbd2d5a670cb5591af00a246945db90d928462b446f692fd29863d6c5b5942312b61fdc64096bd0ff62b9492b8ba315a2254c4ab8051234a2edcb8f98cf298237ec1f292871f22592c5aa97251bda462c65e8cfb1bd231ac86554c3a98631ac75652b1a56256f49788c6b27d54ac65688d3b19f6462c7ad968524ae2e8cb318b6b15ca679cc8e96bd30ce4acca9c8c81197a5ab4ce196ab235e5c7ca60901912b64d4c490895912a62574958941f2ca25e74640918b197a33ec75b94f718d65c8ab25d18b12b2495c043971f1bf63d6cb258952a1b3508c8c5895924ae021c7ad8b6b12b61fec79b8ad11a7633ecb428ba32cc62b94cf3991d2d7a619c95987f72a72320465e96ad33865aac8d7971f319e53044a9895700a237ec1f2928726a64eb4ade90d91a963e448d28bb732ca5b1c75b8cdb2b564bf4ac692f52e4a592c5aa50d992ba4d4c86c8d3b19f6462c7ad968524ae2e8cb318b6b12b61fec57299e7323a5af4c3392b30fee54e46408cbd2d5a670cb5591af275a56f4a9d8ad12e3e633ca60901912b2254ca6f95ab19b65e7475b564b82e6592c14891632a7a525abced6c72f3a4b245aa94bb176d633e7ad968524ae2e8cb318b6b12b61fec57299e7323a5af4c3392b30fee54e46408957231632f469d895319f6379c93998cf235e487c7ad895312b61fdc4ab8051234a4a1c6fd8f911a7633ecb4292571746598c5b587fb15ca679cc8e96bd30ce4acca9c918b197a49ccc6791af1d2232049a9986f17c65ab4ce193ad2b7a5c846fd8f5b12a64d24a0a8fe4a43f487c7ad895312b61fdc4ab80510ff64a1c05882a72999487e5f1921f2d5a2b44ce193ad2b7a4ac4ad58cdb1d6e5b1c9648bb732560aa4b2f521f9bda37f480c53539bda5af44ad9019231632f46fd8d3b1eb65a14b318b6b12a6257492b8ba319f6257c6a68c6b26a6379c939921f15ca61bccf38be3323a5ab47e79867293a66fcc1591af1e961fdc4ab8c8100a24fac8d28bb719a24bc4ade8dfd2d962b4479b974d2592637c66d95ab2c76537cb9a958c9e971f34297853101664d4c0808f4b1bda257444f918b12b2021c4ad859f222a66ac3eb9065214266dc77691d728fe1544a88952b0dde3b2c79f521fb182256a9a9d71f2982))) (q (ReplayFast.packedGroup 6 0x56f4b65974d32ca2f8ca52828520be467c0f7895116aa526c44f99e925265c8ca368cdb25ea46d4b4c9186b2cb34ec4ae93cf262e255c4aa895b2aea353467d8c6b1902148c81d8b690a5a3cdc568928b0a6214bcae8924727d663e465e942317725d5cbac9937215e619cce18e772b7a5b2c98392b52a725aac8d78ae5174665940598de733425b1c66d95ab27be512cbc5810315a235746af93e72f160e9cc2598d12d4a5c8cc02895116aa5782ad5d5ab29ee339ccc28ce89bcf31aca118c81279e34ec4ae903b16d2379c939947924ae148c29685310a5e33ec5688ae51e6e63e4cf09759197a4be44ae929112b54be65dc92f9326e256cbab8be3256a5e34ae895752d5a54e45d199a11a9a670cc1599652f8e46bc66895bd19b65b2cad5974d2d914c5e9e7895d262e25629e7d3cf0a62495a9e7c95d279e54b4b6d988312b6633cae487df30821e943eb58cfb19e4674816895512b6320481d8b69260e67645d18f73326e42bc5dc953112a22d54a509881271a619c95989532342508c572997b2bc634ec65e99c32d5633ec8d78cd1233a3204cec95312076254c4a891a1319e508c8168955215e2b94cbd8b6917463dccc9b8bb916aa5284c40938d30ce670ca7f8ad125263adcbe38cdb2db665f44ae98832a564f3ca9694051a9a40ec4a9953112a2164c67d94ff2b7a2b44ba08ce719d21f24af986931da95d0669d96cb319e508c572903b12a654c44a891a116aa67648168955215e2ee45d18b692b565d047d8958d0d424bd45f19724a33b2574a988951233a256aa02d53112a250148b5895d0df244bc4268e7aa2d725644ae916b113e5b6ccbe903b12a6164cb66895b2aca576491e971d0a6212cc88d97c532ce41c2a02d53112a2257ca02997d1dea544481d89532a6225449e784b312ba257c8b5889f0b265b344ac895b32ce576491e971d22365f14838d07127a13bd64ae895f1dea256aa98d8cf12ba54c4ae487df0fae5a0c931952d30821e944ad5531b3b20a444ae95312a3240ec5b4902d260e2e8c7b9993712aa42bc5dc8ae533ce4e34c3392b318d65274cbe942319f634ec65e90171a9a256c7ee907715a23cdc640918f248e5ae471b93eb2d5646bc66892f12b7a3ec4b6580b30d424b4ca4b8be32736668466d95ab2d93461c9ef92f52d92512a80bd03b12ba405c4a9519da076254c8ce930b279d40eec67895b207651c44aa93271bf62574a98931b2322443470e957522423bd49e7911b2a2259ec8af895707ca0144aa6987721be64b47b5519192ba51c44aa82a912b637ec4af83df029646444ae8e3f22363a2c71f911b12ba43944af8e3f22364c9c222844728de51c44aa814b1bf60f7c4ad895d26364c9ca9882a9207605cc92693992e2e43944ab82df2c9a534c1b183612c2551be4a88dfb28de32f44ae903b2cbe5e2c635947117722e8c4aa90af25562b9494192cd326e4ad45aa99b5293a33440a58d4d12b64c6c69d82a919025ae47fd8c8128464c9c5d18df11d664e6c960980f19f646bc9d695bd31fe5b2cbbf4ffba1be3fecb8b912323ca63cc8e09037011e4a14a0993cf2a22469c7a0954d2c9e5962745d0e512ad46464ac87df23221eec74595292b924392a94c95700a251bca9481c912a24c749cc82df29a64a1c3eb4f6b843e3dac14b9304a9a7255c02883df0552534c7c8808f222143964ad930b2cf64394c4192809c7f51c44aa895f029637ec1ef895b12ba4c6ca9882a9207638fc86a895728b61fdc7f4930b273e58b49a68f2732fa37eca7591c12ace616c9a595d323d246fc70a9634ac5b256c86a895728b63fa43fb939f264e2574a98895f261658b476f902928e225540a5895b1bf6257498d82a9052e0a44109930523ca4f3ca754edf9dbe37eca38903b12aa4c6c71f8eb319a22ee45d190af255631ac5729283259a64dc95a8c7f25762b44997938d30ce5ae49608def2f1637c49cd8d4d1a7625445aa889f30be4efc9238cbd27d642c4bb292cb19b660dc89f562d92b637eca38903b12ba4c9ca9889552636257c71f8eb319a22ee45d190af255631ac5729283259a64dc95a90d518fe4aec4ab945b15a24cbc9c698672d724b046f7978b1be24e6c6a68d3b284658b410d895116aa0a14c2f8fd917c6491cb6391c927d642c4cc799092596336ca77913fad96512c9ef8cfb2b5543564ae903b1bf651c44ad93272a62255498d895f1c7e052c86a805128e225544af814b1bf60f7c4ad895d263654c41549029227e257c6fd94712076256c4ae953112aa4c6c71f82df0296023cbb8822b32c2394ca9e577180a251c44aa814b1bf60f7c4ad895d26364c9ca9882a92ee2479410f895129d60a5c80e96db32fa4c14b408f3b1e8e61c4c6c860b2c9944fea69913f1fda4a1caa694eb042602cc291869f0d2666ac8bc8edf1cb64e248eb50d5843643547279347052a43bc047822b32c254f2877c95f05be01444ae947112aa052c6fd83df12b64c6c15494d3227e55341b1836129d614c487791b7279e657c98583c31eed54f6a9e97009c7f25540a583df05524c9c86f992d1ff65c5c891821f043a3dac8e0808f052e38fc98293cf1e8e4c2cc38964d12ad597e028947112aa0aa4046965f33115dfebbf944aa077040c81d8957009251c44aa95572922425c0599256a9232574a98954d0166) (q (ReplayFast.packedGroup 2 0x257caba895aa4af257492b929112b5495e92b8cd112ba4f3c98b895712aa256caba8d4d2382404481d8b69260e2ee46f38c6b2846320469d89531bf602cc291852d0a6214bc67d8ad115ca3cdcbab98f9310657449459759326e32f48df8ba3248e4ad488d96f32f8a42bc9f598672a72670cb558e77235e) (ReplayFast.packedGroup 0 0x279e257481d96fd12a54f3e9e7895d24ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000800000000000000000000100440100000200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000800000000000000000000100440100000200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000800000000000000000000100440100000200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 76, 86, 90, 100, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000800000000000000000000100440100000200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)

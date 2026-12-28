import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x102159) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x87)) (.fork (leaf 0x16e2bc53827) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2744681d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3b85f) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19231c62889)) (.fork (leaf 0xf61ac2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10e195) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0x130830))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15a29451825) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2dc53837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d454839)) (.fork (leaf 0x10815f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x13a2644a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0xf61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b432845) (leaf 0x120890))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101d1)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744d895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d636c6584b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b839)) (.fork (leaf 0xc217c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5702e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1422744c895)) (.fork (leaf 0x1622b454831) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c145) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x17a2ec5989b)) (.fork (leaf 0xd619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x79072)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc59897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432835) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2844e895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021f43d83d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da39452865)) (.fork (leaf 0x16224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc5788f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xea1b434865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x102145) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c45788f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842f859) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x72064)) (.fork (leaf 0x1722a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18628c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4c821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a26c4681d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ca38c62865)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x1161a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b899)) (.fork (leaf 0x14622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2d459835) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce18c23827) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b452825) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d2394718c5)) (.fork (leaf 0x10d18f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738e3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x108177) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219431845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1151c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x107147) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x85)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16228448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb4561234)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5382f) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19431825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ca33462845)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1161ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0x10aa13) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c63867)) (.fork (leaf 0x16a2744a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x6b056)) (.fork (leaf 0x1622a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e26c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee19c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x5b036)) (.fork (leaf 0x1131a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0x10e18d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456891) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0d416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2e45b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1a432863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0x101147) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224446889) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a804)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61dc39853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5602c)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f861) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec5683d)) (.fork (leaf 0xda1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xea1541a815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44680d) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc59833) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109145) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe618c29833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x73066)) (.fork (leaf 0x1622a452889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4781f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10ea1b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1422741081d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x1ea1d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x104a07) (leaf 0x131832))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a62cc49883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc29833) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x6704e)) (.fork (leaf 0x1171a7) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x17e2844f89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x120810))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xee1cc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2b44682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1662ac51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12222408809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2c45782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239471865)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xce19431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10a177) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c71863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1181c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1141bf)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4d62234)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbee37f87e285f31cac52f421b84362c2217bc64b05eb26dc4cb42f3926624d45924233846608361068b1685e322bc49142ef88be2e1423042ed831a139c10e42eb961e24945ec892285bb2c0c42182dc85d3219c41642e794d61cac54682e591aa295a171c8dd14ad0b860d58568815b02b4585863316250b7e2908b1885bb2c0c4d086570d0d0b6e58a845b08c6020c245819885b32c240c684e703b10b5e0c6847885ab068436e87310da90b4e10a8b0885a3202c16342cd924e2f5c49542c7926e24c40cd42af8b7e24dc48142a99616153c05582aa853b04c40998198853724a4587429787a60f440ca42939fa23f820fec1fd1c290a3e0fe8e12851b07f4708428983fa383a143c1fd1c1906fe0df8d28850b06fc6934275837e3492139c1bf1a4509b60df8d208323064468d426b83223462133c1911a2d09960c88d1484c706446894193832633f2130c19319f5096e0c98cf884ab064c67b4253832633d2128c00b19d9093e0f28c94848b0794649424383ca324211fc1e5191d08f60e58c7283ab0754631423b83aa31820ebc1d718a907ae0eb8c52838b31140f581c5186d08de0f58c32846b2bf42e4423395fe0de2118caff06ed08b657d83628453049c582420f9c4e38a4106c8b9162507f670480011c1507a63f887f30fea1fdc0cd894512922c920ecc2111611074e0488086839b31ac636809f8c3a027c58841c98c622c4a0c9ccf1034233ca0c8cd0f1a22063e0c787010e062c2c0c98b16831f2c240c7819116161c1458b41c199fe2d7c68041bf9a3a069468f41bd8cb22c32088ccdd19b632bc5ab8cb0820f33140838cc68017002c66b8cc5198e06e400581e303ca335c0888c85192a329c00581e50396335c0888cd9197a32fc6578cb11946324c0fe8c82837332645aa8c9a8223331c6628c7b169631f2005c20d0222079464b81e31912076463c81d518d206fc0de81c1039207340dc800b1fbe3f745fc400b8016301a0dcc1b9182907360e68c1e8393072461641c1838230f20dec1bd189906fe0e98c5a822307940f181cb03aa075c6558cad1932326c64a8c85190e31ec63e8c7518c6315408881c5037e30d461b8c31184a03d46114111988a30fc620811103d108360f281e3039633046618caf196207ec6538c95190e07f66398c6b168a31b20fdccb1195e32645a88c9a83d707ac610819d184507ae0df8c2483d31a4458241e59916068c64641e38396076463b41cb83c607940e581c5037e311c6248c41186a30dc6188c2501e6308a0f2c1d718ad078e0ea8c6483b307640eb81d318b107660ea8c6683af313c0018c5083ab31740cf8c5e83a706f40e58c4a837b07040de8c3a838307240e08c2a839307340e48c1c839b07340e98fdd1fb62fda0e9c00b180907360dc8c12839706f40e28c38837b07040de8c28838307240e08c1a839307240e58fdb1fb22fd20e5c00b180507260dc8c10838b06f40df8c26837b07040de8c18838307040e28fd91fae2fca0e2c00b180107060dc8c0e837f06f460b81bf03823f547e98bee8383002c5fe41bf8372302a0dec1bd037e3f5c7ea8bf0837f002c5ff41bd981a06e657f8c0880172bec5fd400980122e7400541b180122e6c00541ab80122e6400541a980122e5c00541a780122e34005400780122e0c0054005800a2cd400341a5800a2ccc00341a3800a2cc40034003800a2cbc003400180022cb400141a180022cac001419f80022ca4001419d80022c9c001419b96022bf4590419995fe2bec58f419795fa2c0458e419595f62bfc58d417f80162be4004417d80162bdc004417b95da002a0bccae9001505de554800a82eb2a9400541739196001a0b8c8c7000d057e462800682bb1c7c00341578e26001a0aac6cd0005054e365800282a31904003414f8c72001a0a6c601000d051e2ff8006827f17ec003412f8bee001a090c5f5000d046e2f98006823317c400341158b5a000a087c5ab0005042e2d4800281eb169c00140f38b4a000a078c0070b460012077c0070b420012076c0070b3e0012075c0070b360012074c0070b320012073c0030b2a0002071c0030b260002070c0030b22000206fc0030b1e000206ec0030b1a000206dc0030b16000206bc0090b12002a067c583001103362bf8008819715f400440c98af20022063c567001103162b280088187158c00440c18ac2002205fc38f000902f61c6800481770e2c00240b98712001205bc387000902d61c2800481670e0c00240b187020012057c37f0009029e1a8800081470d1c00440a183560012046c1a9000902160d380048107069400240818346001203fc1a1000901f60cf800480f7067400240778336001203ac199000901ce067800480e30334002406f81960012036c0c9000901ae063800480d30314002406781860012032c0c10009013e05f8004809b02f4002404981060002023c0810001011603e8000807b01ec000403980ee001201ac075000900ce0398004806301c4002402f80de0012016c06d000900ae0358004805301a4002402780ce0012012c0330001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c421f6c3ed16210fae1f58b108ac30694391455f833e021a07bc0f7160504060808b0281f303e458140fb81f62c0a07fc0ff160500de0ce8036842f085c584446388c62c5222cc4591629117622e8b1488c3118458a447b88f62c5a241c483162d12062408b1688ff11fc58b455b834a06b2109c2131611156600180788aa7068436a42ad855a2c2a1a7c007069d0ace1598b0a876f0edc587455194062c522a1ca05162914fe5038b148a7306c457543bf877e2c3a1dac3b5161d14de5588b1880130024578453390622c32092c1251609048e0918b048a3f147c58c45238d3e2c12290c699160913c64198b0c84b720b4586424390522c320ebc0090b0906e612d81b919ca339c66e8cdb0222090c0dc8ce50222336c66e8ce70d5e331c6658cb503ae32640de8c9a84872c0c09c8b05198a332c65a81d71932199c64d41b989e2090c6638cc50372090c662852309e214840eb8cb7193a08fc10881cd047607ac2298237185e2ce46184523848633142788b03196232d429081d6837332bc65a81b903ad148664c80d91935145e76483731d951446586882b178a20ba287c39107260652285cb09038e061c0ec422b8456084a283cb090302087c10d44259ac21e7c6b142ed884a0652015c03900560bb2094c129160914160ce88d70bba16c2280ca8509ff296c5ed8a5288a7114c62142438486333a181c3031f4913ce1818fa289e3090c66841cd839a31ba108c21118fd13be5298a5706ce23dc2d844dd9efe3e0426d84f7162d136e7bf8a871f0113666d887f91b6512a676489811d95129e6d887ff1b6512963d18241033612860028198893337bc1228dec892f36fc6e08db11b6636945c08d9c892739ec49c8e7c88fb1f8c585446f960603e45a680f688db219c414446b8cc620a2234c18d0901117e58582b30556120403283b288af017c2f18b0488ab299c221421984322c221ddc24510be21845848b0509ea01740ec434383160624585885f16110c8627681b50991094657285ca848b2c34122834310d62c22122c86f160908f6317869883f70c8458c41e587ee260458841e387762c3a0e5c7490e96065a0e0c47d162d06fe0ce85b083271d1439e819683232c5424482ee820f2c2c37b87f30fcd041673d83cf1cf903965f089968017070422a81bf032207546868193048a08f400581cb03c607946768cdb19de32640fd81051936326466e8cdb18d631b4072866f160504166398c87020e326c64c8cdd19b631ec63e81050d1a2c12083cc951906324c6548cbd020e334a11ec23d194609440888cb8848b09440888245197a33540058cee88ab112c69b41c19a96352422a81c11a7511560ea8d0904d60a14130c44b1a6907561308455048633540ea8245197d11566758243199e33146638ce919ba2d6466d424383aa32ec65c81fb03af071464f41d5838a08f465241c58486115422b81d503ae114c0e24457839a31c222ac2111901114e22a8453160a30fc2f18c4088ab2c3c22a8453160a31042f08c3e88ab2c246208063187d114e61f805f188111466fd80071bf9113e71a80051c6d0ffe72188f11c890de678283791e050f667ba8a6d1eed0c0e1818fa107b23e7a181cb1506063e841ff8f9e86070c0c58c444d9f8206c47e1424f9f9200247e54245847a32a4127821103c6321211ec245089a073411e444d8422320a0e6cc6b039a2c0c04e8c6c889734ac586874d1a59083e589844b1c52389c1078375162d112e5878e27116e38a2224c099012a2c444ce8b0285570aac585444796161bfc42f87ea842b2c24111805105a5084663d80ad18f901de584821100ee0852222c1a30331110e52d8bdd14a9105e7aa84a51ead1056209880d05e5104e4078813058d100652a8bc714b90ffe29983e187b22c521efc52316310f6e4e989d5032d0f6655a853716310f5e123824903290f560da8167043e081a1dec2b702ce0a02030c8e511d6065a02fc06100be2c221dccb1509a2108c22d43b3891612340cc43ab887210dc0ca439f899a134c591438f928625340cd438d962e01ec050847e85630aac158807b05730ae40cc438b813603e21c4cf55145a3d5a1c3ca6511b629521c2c27b168209fa1c1c16905dd0e0658a848d02d21182196c48316ca11f2030c0610bca2c3a058cb09161e0cb42768307076a0844058807703310dfe3e187c106fb23640cb43039f3e3e841818ab716210de64da8b1286ef257c58943739322262c0cd436996c6085a1b3c9dd13b6065a1b1c8db11fd0d861dc8b0e86ab359c6be43539b620af46d9412b82562c121a8c8b5152e0baa1a6c4a916450d2e584821b16ca0b4a1a4c2f312010d1e36f86d4868b3e240d48f8a867f1084293433d9eaa3d5c51c8a3b033504b619b812c839304b45824127960a2d2409340ad815a0724582433b9d3a3aba0d3cf11034e3c4a195cfab06550cd65c5852486671fb458543318842147a197c4ff06f90cb658784ed07710bfe17f8fb486570bfc7d9430b86162c42194ca27144a2c92193c9c316250c862938b7b0a390c7e1b088a316290c6658784ed07750c5e3dc86d4861f2b0c59242fb95aa0bea185c3e9170a0faa184ca8d14ad0c1e58484ed05a50c167aa848f1ead0c0e7cf85431f410c064968ba712550bfe7d781ab1f610bde4d082f685fb29ac46a873514ad) (ReplayFast.packedGroup 6 0x191e6c78da48c8b14a429344e1890e138424046438fea189c2c44641960a26f4582862f0bbe14822dac5b5037d18fe58586f30fe6163209fc8ff027e241a30ecb1514ca272c21146178a6a147a2a2c4d106410f862a283e088472c54211861c8533185c5854295852a0a640ec463d832e18c40df463b8dee163231cca89001105de0ba817714ad18de5308a5c8c6b080c5ae82088c67090c5e085728c631cfc39d81968c5706ec0ca46298e661cbc0cb46258b7606fa19cc03f067110d64f58b19086a277c58b462382c206242b1414f829e054429146218e5e0d1a30fc19b058e22ac2b4461d962a14fc2a1889d0dd2066a30dc999133e0ca230cc83b0e6a20d230bc6230fea18561998bbd0b11108e5148a2b0335027e04f8b0286d32c241b482d287171cd45338a5e85db108c176433996060c4c1c5432386460ce45914613963214d412c83de8c23097c12e81948c1f0d6c1ab460d848a090a305c1b704850c7618e85728c13061c2b14607886610c40ca460583fe2da410046038412180610f8223033117fe04d83e4865b0cb458b44558e6a1152203c407134e2c422fecb9f1606010c4d1899b01f217ee04d8b108bf32c34393883b0a6517de586873f0cd6090a2facb0302022d0c07d45ef9e663d2a2d2cf331e8d09d67928ef904e9167e7678ee28b3b3a8c75f459b9d463ae22ccce811d29165e72a8e6a88a3395473843ff88a20ffa2cacdb71b99164e6db8dd28aeb0e6c6d045039b163682252cd8b1b4d01e603c8d7c84a7094c6ac44999a7e3562229c2531aa5113e69f8d52850f09542cf8ed084ab09542ce8eba84ab09542cd8ea484ab08dc2cc8e96846f083c24c8e82841f083c2278e6c841f083c11b8255050e387a107c20f1cad08de22682370b2e3792226c44b0b2a373a225c40f0b2636e2207c39b0a06368a1cdc39b08a636321cdc079089a35fa03cc26d089635a2029c01b003a000c582829d00a604ac1cd807884db094c1368d5483a7067c009829703a5094e13182531a811036193840e87b31e8411c84a4862f1cec4e781a10df61b8c18b4365938e17ba1a2c57506c907160e285a483d7071466581eb081a338a131c1c504c60f646664303868a0c0a2d0c5a1060517ce7a98f648be33d447b245eb9ea63d8a2f4cf511ec517967968f408bc73cb479f45db9dde0a322e9cec71db9173e7628edc8b973b1c76d45c99d8a3b6a2e3ce9d1d61170e73b8e8c8b7339e474645b79cf23a3a2d9c2731cc107f66ec81fc8b63376c0fe45af9b5e370a2d6cdad1b8516ae6d78dc48b5336146cb400b801635d22d3c00b1ae516966658262838b16940e28ca08b4b327465b424f9f72093a142cfb7049d09ae7dc8fbc84c33edc7de41b983723572108c1b91ab5002e0dc800b1abd07561088d4283731694130828504d606e40ea8d0a8b4b08446a345a384223512127cfbb049d0bfe7d682fe86073e6c18144f39f2e13ca1a2cf73068916867b88344851f3dbc14743799eda0a3a146cf0105190a2677f8288834f3bf40d383791e15069e0d38f188b3f3adc2cecea10b373a4c2ccce7f093339a4227c20f1ca509ce712827284cf388c13342659c4209921ffce1d04a9083e14383ff089e386c1078e2a889f113c71c43ff87fe391a0fecdeb03f908fe6f4823e8477379c11d44519bc608da143c597050e11446f084991be111462288dfe8b2f372c2cacdb50b27367c281cd8908a735ec226cd6508973544136c2531a79098e67081ea84a71034225826d04c6340c66f82528897112c697440d99920f6664e8cb2839b30c40e64293985e0732127c293049e11347e3424f849e3f3a149c29307b211347e243d9849e3f321a2c3451f0e0f647be4345868a3e42147c28f1f0a0f647bd428f868a3e3a146c28d06f23c3a146c1a71e390a2614483791e190a260d38f1a84eb09d41bc8f0884eb069c78b427384e609d41078e3284eb113c720427387fe393a133c26704e6083c7184273889e38fa133c3ff1c9909961328267041e38ba133c44f1c7909961ff8e4a84ab0954132820f1c5909962278e3a84ab0ffc72441fd83fa095424c8df884ab1144703423f851e08fc24c8df6847f1144702423b851a08ec24c8df4847711447014237851208dc24c8df2846f11447004211842209d40dc8d0704cd08462258d3283d707ac139826504aa34120f5c44b1a61073611f8211039a08ec0f5823708a50c9e1938b05081a2c3c4df8b1285630ac458541598342071c0c3815889bf29ac1724491961a219c235441f8342107c0b18158810f067c06980ab010d0cfe58c852f067d0d1e0d0834687072c54246838286a30d4458741a989be06a424883c30a0506b60d2848d0306087c0b481ac8b23080c5ad8204824f049c09542ef85de2c52180c301161d03460d180d08b1f1e5458445258a4a2c6228ec51d1631149e2938b1888f311e458b458d8fd62c2a2c5c7e7161516263f48b0a8b0f1f945854007800e22122c2c79316110f961f28b108b07280458a458194322c5a2bfca1b162d15f60d58ae28af700144674579942e2c5a2bbc923161d06c60d8857a81fb03f45814573905e2c322b8c82b161915b64bf8b1286af00041ab42cd859a2c3a2b4c92d161d159e4958b0e8acb249c587445b88b62c522b1c1a102b10f8e1f18b1087cf0f9c58843e987d2))) (q (ReplayFast.packedGroup 6 0xdf646f837c8ee319ac33483668edf1d244ee8a528edb2c341218bb10a651dae2c48bbb0b15061658b848d030a0702386c70d16051da605e819884ff09e4035827e8e532c2c6cd84d91b4a36ea35bc54101360a0a332cb0319621ada2b2c3790e321992240c0410446082a15cc29d0ac90ade15b82b888f311e405a848085f70bec58544cf92ba25840cb434386860eea253cdb11b66129c4048b248997133c26544979b82125c6cd8da48b1f24040af858f03351c3e35686930335105e3948504869b3d547ab841706990dd66d8870f1b6508361ba820c8ec700c401a80f68e8b034c06a8194891f123c2558b17033228e43a247618e323cea3afc4ed03b114e641f8a750a7117ee4cd85fb0ea11d6e58b84e70901127624e8a2d162d1d663358669032d1d5e588835f06c11d560918b4d02491d464d1899b07d102c6586866b016108be117848686c32c441f68b4307cd02c606f80db0ea22c3204fc86108f900e658480b1161e2c2402a84ed06c200e4183409d813a027a3a9c6d7000606622fbc5f716191d4641d86290ae11cc63988b088e9b01440cc47458006066a1a8c9af06a11cfe58482171676086239cc1610e6f0c4c13c40b180ba02c217cca8511ba0be2393ca6b14bd0ba639382e88d2b268c4cd83e48bf317e4586466d8cae19b434a81008af728f42bd473180a21cb619b81d885bb2c0c2e082dc8bef217c2fb46958cae198c34a8b028bf3217c2fc472b82de0812392c83b1082080a333c09907d10906114804f0245036606c8667160908e66b08d63047209040cc472391a61c864d08996810309e4040827c88af04d409b8b2286632c64297833080c7018c22b8b0e8c2701bc03482768a4b2c6429284390c260eaa292cb190a6a14942938257052d184e14b861286eb22dc1ba8b0e8d6f0444131813919891a2632f87330bb2189233fc53507c90ba633182e88ca32c240c1821f042d0a4e32882930d6d194658a82931e9e17cc381865083ab136c6a78b091a761a8c0ea8d571ad5176e149868889bb19fc2ed427589ba19fc13a41a78cfe069a2d1c4db0b450ffe33d83fe84cb19ec132444b89b607342258dd284cf19ec13345b38cf616ca108c4db04211c7e26d81d484a7073426d82528373136c0dc420f89b619ec0e6820e8aeb136c0e68574881f136c0e6840e84ab073433d84db04a908de0e684db0cf608dc74a4453839a136c229444d89b60734226471d839a136c2258dcc80f3136c0e6807884db136c0e6826c84c7136c0e682628223136c0e681108737136c0e6839b1b4d16a600585a88b430a4c2d0430385260c0a147c293051d0de614983788bcb13742f245e389ba178a144c67f05110a3633f8ef105191c6e26e8f288e331374795431f91420c7c5884717960604cc02081008ac7062c2b14715962a06641d9835f08b90806100802f040d11b62368b0c8e270634159471186a636fa387c8151022066a386c0ff166e03f2385c0b903311c261098b6f04351c1e58785df152e15da382cdb1059e36ca1f1cb11013615041f146af99ba1abc66d47039ebe3d841c48f451e911c067aa86d71ead1bd618980f881f72c0c07d8b4101fd1bb60c682188d33150434c46ab9cde394472c46879d0e39442cb465385fe13cc19586e68b8b161c5e4847c893f28b424f8b168b4f299452e400b89b6169c0058d4d0d45002e108800a89bb3c7c21a8f2089b733fc0b78d008527137458784db162e3e0432986ca839b07343558b030b8a0a4a33dc67b0d0e2c4233fcef51de619fc4d48b028dcf3efc12746e5884a34ea272c4e508f11b8601f84d10dbf05b410046d79492291c0cd44f989f2139c52b46d5880610145914661832e064c33085d7037d04e666e813919b500ee581848d09160ecc14e803b0be9197632e8661032d1b4e0cb83670dfa0b52321c6431615016602c86ce8da32a342bb46cf807e00da07ac0f501e6148208dc52302361482366c4e709911a7e532869e8d972a3458442f994d60be2364c8b514451b1e1ad86c482bf24040af88fe8d8b0dc41ab46c394ca2c52360c0bf07fa066235fc08d03311af6163819b113a241a33cc679120d1ae61e281988997132c59146b79e9e17cc32886b39ebe3d841828f431e911a6604d86988d633d247ad46ad9b62200c6d9453d8a7a06c20f5c487065907167538ebd1da504460e2811103d51aae149804303991aa672c8e6e8d4f35843d48d628d4b3d545248f56805b03f401680f88d4735841138d628c6b066430080410c69195632a8b0e83832c5c0e08b8709011a8679b8f488d3f2c5453686908d3b0984142469b9b0e363a34cc16d04f11a560998b048d2736c44038db28d2305b4230468f94d62952346c4f91611159605480d085372c3c2b28bd505351a2e02882128d132c5c7a283050bd23d347af86508d0f385c18f8e188d0b0d6c0ca467f9de6101c77a467b9c2e228470c44878912121a339c7f10ce519e65d089048c772c2c3f9863a8cef337466d8145828a052c0cc46758aa6065a339c7f7164919c67608ed68b1f0534097858e811302242af466f961e0b1c0cd88a90ad1199679d8f4d1ebd19663178b048cab22d4541856883cb07940cc46539efe13e47c046518b420de417f84f304c20cac1424487890e2c8a327c7f5033513862708b168c9b29ac3958a8514ad) (q (ReplayFast.packedGroup 6 0x16664378598889721443e3844a8b8f21bc2e3433b90de0cea129c85104a515d642887c70ae9103e42887c7081d095643787c710a2158c12a445390a2114a226c8510f8e113238ec8510f8e1c7203cc8510f8e01e2136c85104d90446428811086ab1f1c1aa439b8f8e21441cd45a98f8e16a2005c7c7001636146cc42ff90ea0bfa195c8750655226e4378e98912f1f1c6c148958f8e3602449c86f1d3522460e58a5e911f05b429884648af30d9c37e8578911b0b1c14d4415961e26f42ec857685a3105416882f291172c642938b7d0a3d0e9e1d3812691130934288464f8fe6193a443c16d0a62116a11bc6571069083e3e3886f10a2083c2cc83cd046d194e43a83030ca522161a98d9a8daf208c0d186d69107268c07b48819b7a361c281487f936e21f6473899690f71f1c428845306aa1a8a2dac5cd0b69164e2c9823a90f329b452a4877817e1da605081988c3321843d98618806b01c401a8768879b39941e68e6690eb2c4c43a8b171f4e2b5c7d448759f4e15547d4486f8ee63a4224bcdab092d21ae0c78555142a0702160c7f905822c2a167c2cf059606623a3c747036e2c22304c1630c111f1e6bb824d1af11c465858d9d1b521c42126cb0d0f8e093458545659dae1592315c7611e9914063a085008387070c31548658b2e21762ca83fe857f36c415f8db290b71084298869090a721445828cc7027209b22b6cb1317c615b2332c16502b1098e42882630cc9214664c8c9b01b1213e6c88da5103521363468e72909714bc210833116fa149a2b2c7cb0ac91a4658a84d10d21212646d88e1032d211e0b687f68d5f1ee43dd819684c7098c08886af198d196632c8b1290831d242a94833960604cc4164831961a20f4288482f847636ec6e8441f810a06621f6c16308b501b61f2806d07d9062e0c5841e8477158c11d43ff8ac60ffa11fc563047d16c62b185b083fb158c0fe420f8ac6083a11bc563046d14b6294852d0fbd06c629681b0905b2c0c02085f486ff237c1bf482b831a1212414c95f1631209e324883d106920964ea87c48d3736fc24b84d90d35208e24e849f0331208653689f1086a116a3d6cd610f5a358a40ece7b127a39f240dc3531b7520667978f368ea7127c3a946418c8221c4582481791d217742bb48118f6617e2406cf5b1eba0e2479885a4891f3d547ab8a3b091d041673d8e7d020a1ae2405c839108a2c923a9c49d0ea5139604184628577139458b42b585760ad4591480989ee2a0c16b43bf81521e9a0f1cb0f077e2cf40f14805906e215c299438f9cf60e3c73e4801961e13d402e83b48fff1bf42a947fd94da237452a47198cd2072a35ac6b5162d1aee27a8b0e8d6b13d416b45639bbe0c546ee41b98e3206e427e8d56837306e46b744fd9ac2358c6a78b751a99123e7aa848f1ead13de27e84f7161e2a0c58b442f8d6a1aec0cd4247848e10bc2b147fb8e821db23fbc09b062609e45bb82768bfb240c2fe89068fdf18bc08d47ed815e02cc1f547eb817e02ec1f547e99336268c3a880b907c90db61b6835685af2c5c2a782d68fcf23744e58a8514ca297a30bcb19052e185a3f2c1c300b11f8e3a281d28b072c542c18bd30a85196e32d865f032d1f7e112822116451e960cc82b7013201a603487930f4a03423eecd3b093235ac6b686a31a9a113a031ced31daa12a475a859a80bf018c02f8b04841b083458947d7813609e23dfcf5b051d1eae6d882cb1b6516be55c857c8b5716bc2d58db11b6636a46ce8b811b35179606c85708bc739ec4a58e7c88bf117c58b44dd89ba1792146c28d0bc9099614685e2847708ec1324211842235ba38cc1b91ae1179638c85e484e71c6479e41a7834e3b3c774426784ce19ec1398e628e37099c72f468d84ce39720d3c1a70e350a26776828889fb13dc58b8a8509fa2c222aacb1315b6155458544f789ee2c3c54e868c8c3f187c58746c38f7e1cd441d857083270f6c0c942b980420ae22ffcb110a8217fa02cc0d500b1107620e86c686bb0d741ad86c3120d188e0d7862288d32c5c2a7846883a700340e946c587221b120dec0e703791cbe02b87aa882f16ec20b448f895a123a384c709161118ce3198b0c8dbb1ee436e872f0aa512662d184988b8b171458547d591de23b40cb47d196320eac28f47cd87560d5a362c42d0d891f2e77582888327065c0c986f90f6a1f123e4c60f03291f1637185528f6f2c5c51488ad0afd1b4e2138429032906f607080dd0f6a1b4a06cc0d9037a2c0a094cb0502522cec09547b187b610023d7c4dd0bc51eae06a81b30d9d1ea61c48b168bc309b403c83550d4635321fec3fd162612a4588406380c6178458447a7960a04a459e81c88f4b0134032827c845b0c7c116479f93962a0c1c546e79e5e2c542f78f6106060bfc373832b09e60a3c7ad8f5d07123d142d2479d9da61e6e38d8ee7034d1e66421877e8f2f1e44121479594823d5a3c9c06d00e609f2034c06900de09f23c8c7c30f82065a1fecec907fa3b2a09ec021003e337466d8677027a2c0c3578b048e072c547978f371e9e17cc2d082ff0dce0cac279870306f11e3e4308b048f1b2c3418a877f84b62f342b840cd9cce247c73240cb819a032c094477b89262c3a1e6ce7b171239f21e4c3c9079a2c8a2cfc59f04e91dce4b18b1289c72c8c271822505a5) (ReplayFast.packedGroup 6 0x25fa4c2c68d1309235e32488d68cb72c14430865a8c2b185458549c78f2606624e1cb031962214a4e0c01b0032007431a49bf9d12171a4ddc71d0aea136442e48219042294a44fc89f11fd26e65878e65092622923f1c6930e0a1f8a4dbc85f062a14ca439c10503460e3a11bc85f0e8208da004c9b115a621cc00446df86261b7a387c4d102da1504232426b8e1e000c2f0424f84d6093a4dac8dd14ad08de41e823689e32c3441e865709e126a612687bd0a39062e12e818a8c7f2c2c42f87b30c7d1c1e58788b5137a1c1a4d3c71b1ce526960208590928f251c1c7408784be021a379c3150e2d06c618d81b08c7f2c2c37987f30c7d19be58782c70cde175414d46758c6219d24cecbad06650a1633483da82c306ec0b0426184c20a12278cb0d0f66217c278463f86662eb431f47298e52230a217ccdd085e336a32dcb050c5e26f407a865a93272e4c28f4271862609c4237498b8222113a4c2ce7313073a2444b46ef9d66166a13ec535013609f236dc9d50f821b6c3778840904f1ecc413481d91d6226c40e859706ea21721d3c3a3074d224e728889292d318c445348f788061c3235dcd871b1e129435d48bb9d863b5a449c45111d6226c2498e670b2d1c766c3840f10ba221438e42a984be0aa23fdc7b30ff518e656986388563008405482b085532c2c19b82a88acb3b0c2b247e391ee35823a9cf550ea63d5a381c2730e063d341828f5f0be622ea304c013002a1f8a2d8c9dd0f721822133c5b104cd07f60fe82668b6716c42d942ff83fa16ca135c2ff04d5098617f82608b8f224c2e3496791263ab244bc8931d5508461088896837306e444b423f9bae08fa44acd6d112925464b38b188cc31f54330491b92d22c32235c46b1619235e48d8b0c914f229c586484b90962c6240bc817161d0ae600f82b88f6b254458644138852104a393c9cf0e4d1cf63da873c90b7216c58a481190222c32344c8d70d1122063e089cf0dfa1882118c20d0461179e02f8b010bcd213e427888090ef01cc43b4595808204cc11180510ab10ffe2ca83fe8db32c1422b86d9164526063a0896885f72c2c3e1862d10be0bea3fbc5350fed25fe37e809e928b023c043457999ba336c4a2867686d715e47ab409f961618bc04f435786d60d5a4bcc3150ae1022e052808a92df06cc0d781948e3b1c741ff48e191c23d524b6c8e714a5248e5858ad510be248a4b5c2ab00ca0aca43acacf10e925a642f87b30485249e6dd8592909f249c427444b9d663af211dc44b0475259e29782971115018658788b500c12596087819692b724dc2ea892e82bb05742c049598da6221a4abc355094925564d788168b2b15d41a9859492471bfc2e2484990922412102c207166e08120eac1d511291f763ee889491373a1c44d484994ca1d243a588491245254632488611235253e1228532924f249c6dd42939612353c351820e838b3b5c73787cb1d0a0a340e28292929b2c542318b5d08b9252e1b384fe92930a6431d819a928f0694082492789b23672222c92707fd0cf67aa8f57067a12b42558444928b00142174413835e104a0e2c89b038a1e6a40dc81b1615250e2558462927b011407c492d91ce2412235c86108d522ae11088aa925709cc7a64929869a0c941204927919e1652393c7b50e4d23a669d8b091a9e1a8c47449259cde23aa35dc88106a636ea2d3c4f713a213fc2d3874111aa1aea491c3db14b9247e0208208923b375411f48239eaa208c7ab491b8f6620f42b94915934611ba35dc6bb1611242e6b58894920b295c5f48a5291ef0f646b148eb9d0a226a474c44f06a9239612b82590329238e02188fe9167235445948e1916e3d5a46dc6f714561ba43f9856084f709ec5ad827c91a30d546c848219042295a467c3550a05219673d8e7d0bc6251c592459990ca1662466ce5b1cdd232e75e88c99d0a226c75343c59cf60f1473e46878d0e226a123cd611ac608e40d182469103364444048c7849a092c5858b0d0ff7217c3fd48bd8ec23e5445e48c5847636446e888819b361ca46d288809187374411d48c186aa36446d2408b8116157a45fc2b7050522f67a68f5f11770de432940c5818a2c8a018c2230062164245cc9cb0b4d113622683fe916f12ac25681988b7b16f448048b393962a0c2d348b19eaa1b5c7ab48ab8622080a393c6fd0f89196e32d81970bb206fa378c7350e4d1b6619282288c131b6437888408827097430442d188260b42454c0010eb1229e433846d1796096a443c887162922962cb85988eab1d54582441591ba297a030c0610829228e6d882c11b65228637d82d490eb21a4004432b9e863ce42b18f4906551c9e46a872686573d84195486f95822c92428cb0d0e6a15c23dfcd4d0f7e2c2239ec73d0df220923dfc4530f7d1b9e2f487610dcd20661478652901b01c40cc47c794ca235452f47bf86aa1b9414346879cce396c73786868f432704004467b9e6e19ea373cf4d1e6e1a767af8f490f7e194a123c7a10f46066a0b0c161048d19ee7a487be8bc336c41678db28bb7068c0cd4579946628dc59244f3962e15e40cb432b851e0c0c27982ff06561a722b1cb171e863d2440644db89e60caa149c87504e60a4c2ed8818850f1f1c42885e084eb21d437341cd90de21443e3856304ea19ec0e684db050e3b8a381c8750e05)))) (q (q (ReplayFast.packedGroup 6 0x1b32507c5110ae215cc584824500ba07640db45558aaa2c5c56b8b1292ab2554587442f81de03b409c842f160927161a9869316150d461a88b0e842308446b081b90e3e34ec5b98d628aaf2c5c5858ad90aad08d658180430469053e58282d1058e27140a749b7941e2c22305c8610c1519d606e86748937126c584484f936e2c3203cc079109d09c61388b0280c3036c03049ff93fe2c22329c6531611291e53a8b048abf09642af4a1f948e2c224f5ca1f1629142e2858b088f871f0c58649df93be2c324f0c9eb160920f641e8b0c836310140d842378f6608da43aca9510e9209e43088269303260458647fb8ff62c3228ec4f7153d0cd658c83350a3914de58c8be50a6d1dae3b58b0a933b2ab4586408787a6021a044c0d3011114f618d853c8b1b2c2c4ce858c92330c9c48c477f8efe2c324a2c9e11619092612489448fcb0e4c3f241e583ca3b22539ca7313f12b1600e80190471196e32d8196957f29b449f463794f218da55ec6010409279654189e4840f0ecc234420188c208041034805900a2c3255bc501162d27be586873513dd2ad60d2851692cb2594588411b8236066a20fc2190052107a558cb0d146f18a44f749658a6a092c588809b07ca0fa404080b900d1235e58a8541162a0d6c51b4819962e120c5b3847e8d3b2c54797869c8ac73d0c79c85631e923d8440c415382a62592387c07300ce0ab235fc35f1299106620c819907660d7c38741e59d960ff40f2469d9e6e1a72100c2010d7d1a7658b8f4307121a72446c05505a503e60f981ef01f1199e5878a8d11190db61ac836c8a772c4429d83f90ccd01865878a8300c111761ad845c869f235c586413b864a04ec1a74a9b95362c5a507c369043201545074029843200a40ec4aaf95061dc44b64aad84b62f2c1214aab862605b436f8b6903fd24fe49f8a5695531df4553cb6904252a960c781d89543257c58c47cd8f9a0652043c091010d2a7658b860715370dbc35a4a99961619cc3d986148d1f1cd43474a939d86174c3d785e90b42093c26d83791ebe3d343b087cb1523112c76c4a8f87c22acc445440194ca1002539c90b084a1f723a1c7431619263e58180fd0fda0a72384ca7304ee021403d8708930f261c4c78b24950f3d141398f4d081d288658b8a210331213e42788c285bb1c1411c409d813a026c16e42f1935e0bc253ac337077d29ce03a807f0e1129c64af8b12878306540f1c35b08b502f658481990c0201ec39f40af815e0d8405e80b303c50ad61e082b4934b26940cc47d786261f5a537cb090c0206640c1873e94b72c0c10f8601053a296604b870c94931824500c50f1401291e10f818104310226052808887db0fb458a49ab9356265a013c02701ed290658481b509da194a51fcb030626010423746f58cae036437a8b028ceb1bec33a4a3d86260adc0348167070928de58a816d0771288e5118b1892832c24276805d0a1514f6202853c927f2fac52a41e9928224fc0f441439606025c201814301ed28d646e8721132e2c0c04b875093f3168c5848d4f1aae27e2519cd8f0e2236ac34d472191ba1c82026c04d00ce0f9a518cb0f135e239c45a857680d701cc03583e6945f0c541268570909f098c2d18d57121636441cd884f04751cde584821908f218021b5c36b1ea9023e0478736824b02b40924a2786be18021ebcb05198e04e422942ed85da0f5a442ce5113711c764a98b128c171ecc305455f801a0a5c049855e8e0701d403f873e8dc3257c58c46bb86261b82329c22300aa0da229ec4d70a79164e6588b03160a331c09c871c881f3d1479c8f4904ea3d8432943559e8a1c0c58b423b84c6168c6ab890b089e0d5435d8d87081e08ec4428592944b093431945798f5615e24a0c673128207a2511c54f05bd28861d9836f0905287e0b5848d08b91cde0b68736943b254c5894a1b92a62c4a35cc3cf0d7126a63d98b0b0ade15344d444e5960a0a740cc80a50f4d01f603e845d00fe01d410e408d89ca116a045c08b032901f6046807d0439022e472874501152866582805d129e08a21a4c8d50691277e42189de9233083448c83b48efb09143be403781aa00da30cc6630c31285e1258d9a942b0cec2e44a13849a15c2508c8e50c2d1f0e43087c2941f06040cc4a07856e0f1c15a4a05836a280e300821c94031f940ca47c38f8618ca285c3370a1519962a6840b03ad01a615b806903310f5e0ca83d70cc91d6e58b818d0eb5126e4f3819500b60b620a4c1490331125624d84951645232e3cd88cb1da5020e04182768247253c09149ff866e0b62329c6530d620a3a46cc8d90d5d1ac658b8f45060a1ac24f3c1cf13cd27f603e808d0e7d1df60c7877d03b127ee58583370555188e12b862293f31a8c485480b901627de42a85328b0f161c2c58bcd16151e563ca8f5493eb02540804069812a01a23cfc8e70f3d27ce0a4855893e3095c12c850e85572c2c2a7818d055520ae2a7882a8e272c2c2a7871293df20ec357857093d7218411e43bf960a04c41df40b7962e060c24681c0815f02bc05b81e293d3029c0f149e7838e06524f2c8d5112329944e5889093c7198c43f49e18ae22ecc299483d907a277e32b857093b336ec11f495992b22c524ebc1cb12952736281826311d1272621a8a528f6b04441318cc70f6a32c24bfcb0b15aa) (q (ReplayFast.packedGroup 6 0x2bee57d8b0e8e73026c29a855289f70d0420584fa8aa7095c39c41db92be2c4a047c16f0ffe154c585818f066e076a006c015001a23940474b1b8fae0c4c0b38199053a2c6a513c09b0e710fb658a8163035e0fb4513820487832c542978a7503661b4c1e04b3d831e1cfa59dca7505392a9e58a88d70d760652265c3250682132a39dc90312020c7c34a44eb8e76154c3e7853283af13ac0eb4201954e0802031c59d00c5117622e8b14954f02ec22d404b960a066414e804b024d202604681988d97202436546b5961213d40c686b5066e01745534b399a9e084400581d51b2a16ac658826311d2364424b891d04ce170c2e38e891ce63944346468b96120cdc3454b3582d60adc35b4ad19d3e167456847138f6620dc389415182a215da337cb0f11a619ba14ccb0b0f66218414c47a39ac2358c56288b10f462cce3518b0896632c243ef81b50e7d2cbe58c85310836092c5114a718a6a226e53888188b2f23ac44d83cd0b2d2cb604d80808d6b2c2402e84f50e59175658b83710d69038e07180db01c22c343a087590f2d0fd658687350f310dce1b98b12859b2c3c16382cd152e175430f43ef87ea0fbc3ef4b2b80ba0c1a594c1b50046007c00d84e714dd1e6658686570f310ef618983bc95931554564833494f30364121480394f2298452f42bd90060af45854b2789ee139c4824b21954e076258fc5b71ca21a3234ecf430bd21a72575c16715d50f0e1e182b4963701040814ab58d322c52248c4911619258e5848d4d084a2c72462ca3312390d8e532889906c521c64a98963162214d440cc3df172a0b7a3afc1b50ebd18e633988710c711f063e08840902f006401087a48f7f1efc281418183022c223f3c7410fcd1f7655a81e48c472c3c45a8a97102d02d65848b1708d20b5c05a80288943128476445b9962e0dbc2458818886710cc31145b78b6e16e41e68e728c93192466281110fba231458688e9160a09342484a179b7e285c6d44afb80ba13b41da4603862617840208602889f098c22746ad92a62c42349c18d15f516f64d088d30d5a1a4c2de48c79622025c1f8840307d5192669d8649118e2c0c658813904c61f744628b1b1619231e46386488e47195c4d787228c93075446288e90222098c6638cb10c922c4a2dec2c70b7a1af2324cb0d0c9226cc390472d96120634396497f92fe133a248c741092128a658a889d145214fa40dc81b1185180e6d8870504d2180a58ecd5712152c6e12687410922231c6638cb1050d2c1e48e8dc68a7f14fc58a48c58496371c462443d9eaa0e2421e8b1485d30ba4586487190c619ca176cb1105da17fa24ac0210046007458a852f15590b8659182e1145a125458b4661962e15fc5f5858081eb037c58288710cc226cc07a492d951a24b2580cda91b7d1f563ae89610fa92bfe46e875c929323742004891961e39942498924847b2c14438823c906b1b6c0cd471390aa20d22edc7ad0bb51bde2aa89488477353c5848d3b0475186e46e861b132d107e46e8890882b299420a421d8dee2c5a0c0c181043e2bb2032c05504460872014cb0b031a00a438982ab00ca107a400cb0f06e2200257dcafb1611046e582862f10c2046a0a8c12f0ad1046e29189b302a2046a515c29104f91bde37b8b171456272c2bf4afd96120174584818915f713d40ec4359829603da1abc35906ad21e621a84b110f113ee27d81d695f32c3c73381050b852b3e7ca8a92954b294c4a184f703b114fe29f8bb90aa125b6374880f0ac11d765f189968dd71bac3ae486d91ba299449f47278e921c9a3d0cacf10da2a043d047c58f8a0c5c55245378a6e2c62250c9871d9508ee351823a86eb2a0c4b642bf857e12841ba49438e822a1452948ed94d623b2072c77301ca0cc4588488d9612088c44642f591a60bd2450c7b913ba228222fcb0b031a117a477c8ef037d22de3e5879b102b0a341aa43d99ac635846d88db3114620541ec4169962a14bc45b821305de05a40cc4213962a0d7c4a141db8426076c0ec481d91d6207473e4af78f6a23a257ac3f10fbd1a767a6869c95e72c240e7805713fd251e753894711d52bc658686630c65197632e837d132d2bbe1c18ae504ff008452c416582ca005c472853104fd1e5e42f8796958f036c1be8ac6807300e458748ed91ba23b2576cb0904322cfc10d4aeb84960e12476c735127d1a9e4ed88ed14b9148e582862f13662184331852280df2c3439a846a809f013c03782ac8bb71a9c2ed823885e30bc4587438b87b60e2a4e8cb0b0df2217c327858c8a6f274429b4ae98a2e000c0f2441f883e060c0cc4ae7951a1f1a29bcab30a6d1f1e1ed87c695cb0e0c35f4ae3831e2102015c22300a204cc020802b0ab10c86287832095c30f842c14adf843e05a410543b9962a0d6c1dc4add9e8628347a2489f9336227a56dc74709ee2f1c3294ad9961206cc19b80570a0d24ee58c852f0836288a0c2cb170a9e106c0c2481d91d6207449d8e7a95af1e6c568c6ef1da903d631780f4959b09144ce4acb95562c22176c35b05d92b1e399862493272c644c983de955b2c5420d86bf962a06641d986be82770b1409d4459817202fc22c4a9f866e017410e4a95962a13441c14a5996060a7452c81988ddb2c2427386ec8d330c4c34c4a7582d2087c102425f84ba097c28746cd836a) (ReplayFast.packedGroup 6 0x2f9e04f846b12c2054a356c95f0ee6264c29a86ac97cb017c29985711552042c41284ce97c3043c3a484ce970f04bc5c341c59cb2170c19d884d0d56172476081c4945302c44f74a0380be13dc3c587ec8f0325ac50146f780be063c3c082168c77255c5cb442380be063c3c0875e87bf2c542118a290dee0f7a2cbc5971d4d10f66ab8b7688772c2c56a863a82bb3d5421e88e1087601b20abc15702b924a6494848e97bb2f744364bdf836e26725eec10f099d2f6e5dd8b1285430a84153875e97b3021c5004bd781d603b42114b999b3a2e645854bd58f721d242994925921e24844924989902626225e9c73513392f4643784d913b121be4688b6082f705ec4374bcf817e25324a5ca8312952f363fa86270b0d2f2e74f8982979323ac4b34bc795060d9c52f4bc3872210725dfc0d90ae12ef653283db14a92eee46e8b40977301c41854bb7898a0b62510c0b714412ea6487892117512e2e5978b8a924b39f44924bb5934e1aaa5d9ce5916f1176e2ed88d0973323445cc4bb191a2255a1fbc3f704712ebe0c684f50fd92496732892496f32d1c5bc4bad9b8e2e5a531ca7b14c6295a5d5ca830edd2ea673e8e6513092436484890d132d2e9e0db883c83d3218c0f44307836a0c1a59fcb3f16212e9606c885097472c1405481310391118e58a86d308c52e863a08ae685632c2c00c82b0973b2a0c5ce4b9f886a1d1c25f8a5285cb29b41724b9d96422c5a5cdc19503861aea222cb0b1b3a0d4c22249479dae2a441fe89468d571aac44b4425884a23442128dc7172620443948d9d173336945cbc353105d2e4e6c38b7c902b018c3cd42898a96151c59141a79db23b4c0d38289102927d6581813113e9229e5868663114d19fe04d867e80972c1406a804a9723134453a4a31950628c25c7c74914a92e3611180550ab12e2e3d68d8714652cae72c8b2a8fff0c4c0b684d1090306d4240476d832e072c3ff46f38a661db4379400f801e18440ac4b899cb611425c3c11912052e16268888680c7018c5684b839d4e266c74f47ef962e11ec5c9847e8ed7062414b8aa1162514ae2a3852b11351d0e58289b30cc621843f740a191e2265a041c0a1010507460e887431611162e2c4876b1552162a522c91d1b8d1dee7aa8a451ead0416082877a970326fc1e685c692c7098c4b18d3a96af35345ab4b7f8bb6233a5bcc983112e0f361e68e6e825b2c14055805d053a034c0964b2189ee2a345848337031a01443f64ab38b121df42c34a93833201024f9c9171222241a27ec24d048a090a131c2631216225427e844e893f18044f9819886ab3cbc76085d30f5e2c547a28ebd15222a4c3e58f551eae1a941aa849f16f11fb65908b08854b1fac3f6847a853f0a7c152821a87bf0f8455983de96fb255c41788c306a62d925bcc79b15d23b4a5bbc90b0d4510b646786a2857710b41b882ba96eb2c2c30889fa96e70a5c20e4b6b86fa2d0212fcb6b161905ce58c825f127505c60b881731205283e4d18a3e940f0a5c5b7478f941e1e3c2b942b5856a0f2c15b42b5856a281a5b8cabb0e21263679787ae931315f44c6898903352dbe2a7824b14e12db622788ce96d718a43cc4b69935e2c4a5b3c961162519be58789af0cdd2d966cd88ce88fb2c2c42f847c8b8317044d0890096c7139c5024b61961636741a98b5f9b4a2762368c8e70da124f6024893c8d5b1ab458941118222242c44a84fd13152d5e5ac8d57112a258c69d898a966712644688d3b084a2cca462c5a911892d462528abb0b561eb45b049cf894a2aec2d5871116c1023e0478b088f8b273c3e244eb89d62c3222fc45f162d094e5ac8252912f3a2c44b49679d16259a2e3ce8b0b8d1c6e74489668b6f1c6c2db4b478e3639d2346c68d0b6d2cae3468e74847f36f411f48c39b7a230a594cda91b8108461088d92958f08446ca400b8422002a0dcc1b91b252aee0dc8d94894b06e40054287850e1292281c2870a0512661438d9084c7098c24c45a384c6168a088c111093102d605a8b0a805300a4584487190e22c623cbc797161927463dc89d08ceb039c33a47fd89a21ff23afc75f161129ce5958b08902f007c40b47218cae1c8229ccabb0a7127e606e8ac690f72ca4584481990322c620b2c00f02c9018606e80608f6b371c13185a303722c146638b4f027229cc5a8887b03fa1ecc48e8b570f6a0a1c2fc8d3a91d310d4347487b96a22d8a3dacd4f16122c14663813910f51a6e6e38d4f04222c2c6cd8b470f6a07f44fc869a904f07546a7821116be2d5c41388e8857f355c15f890a95ef353c10881d516a2371c0fe891d16be2bdc5ab48c58b5623125b1c1fd16be24725b0c91d03f9231646281fc8d371a6c48e4b5f9b2a1c42496c74112592d765858d9d06a616b25acc1110b45209e0888263198e209c6584b579b2a364424b4b5588561b325a9cb0b1b3a0d4c58047ad9616366c26c8b00857f228c56287ad057d2d460058d950b551a6e6ca8da90d352d3e5828cc70272094a5a6c29d02052d2e1088d870016364c2d54b479b362c2c00585ad0b5613646c38d92928b0c544a24b458fbe081240ece651cde2c3c728881c9683268432b875c94ff2c0c20380fc83bf077c0ee81008abf004c2af42f3961e0bcc5928a7f0ad12aa65848245031e2aa259fc35f08b20f9a1dcc3b91401))) (q (q (ReplayFast.packedGroup 6 0x3a7c5888005049a03cc10f8049021619a45de83db082a1e2c2f385ed06ca09445518063021619a41ed84150f1623745de81b501b22c5c58784f514ca0934581805f048a218c5548343060e147441281750eb2000444c8a01170e241c4818045134603e411a40638a663b7c1268b051626257c7ca8e5119622c0c2d18b4f198e2ddc55d84d9142e2c1c35181390846371c5878b170d6a1ca45d98e591b3621ec6a781b501b213d473384a50b5616cc346833b1e8a0c5441d88331a7607944dd85cb11263a9c7618a910f960a340978021078a208c45285e900c61e6c543859f1d66166a024c21f01e6286c002805f13022c3c7338b131ca232c458185a3169e331c5bb8abb09b2285c5838e9f0d46353c5828b170d6a366c1388bb31cb2257c7ca84fd09ea1fb40c18713094a16ac2d9868d067604e446e8b111dbe1d744cf8049036a06cc5ef8dc70efe3d9c3b58863107634ec4dd88931d4e3b0c54885d3116e2b444528e7d0bc6219443981e915722b0c521857d16f6261c2fd404991ba1d744d18edf09b232c45818b05162e168c5a78b7704e2257c7ca84fd09ea1fb40c48183145e129455d85ab1ca2285c2d98b0716220d2c10a81e5043607147b3842b0fca1dac14c8b17085607c41908049008a04d214cc93d1402143c1b641c59d3e0f1475981c484372c5c27e834b09ea1fb40c48b050d6a28bc46e8a6516222c0c52d86010092035404b860708de07c41908f6714aa274c6588b030b462d3c6638b770d46353c1eb88d11b363a7c2528abb0b56394426c8a170b662c1c346833b160a04e41268dc714521ca469d8e59176626ec2e588931d4e3b0c54888b71da63acc75e41a7961636745b8818d066e2c1c2d9868d0676057c6e38b05066e2c5c0c68b030272331c72886a31962017c3ba8735036e353c35a89ff0a0e086c3f68d3b0c920ffc7b385a7044639645d9889313723e547538b130b3a3b0c0f285d30dde069a0afca0300be2c9c52f87ed13aa274c3c38759048504be06c883311ba29945818a5914de0a744d181a30bea010c1b1890102be1d64097883484e3192441d8a12843f043c3a484cf162503ce0028cb11606168c5a78cc716ee2aec26c8a17160e394450d8e9f01e6042c10f86690f8e2ea425285ab0b661a3419d86a3160a04e412688dd177a108c5738b1700be06d44ff8dc70e5239644928ea71d86174c54889211b362a2453d8d4f164e3d1476f87cb051a2c4c4af8be51f2a20ec41b883f1a7612844dd89b900c61e6c1398f4d0be62a1c2cf8eb30b3503ce10f80f30f1617743e38961162503ce58b821f000a13f446e8b2700be1fb40c68d9b049a063c4128cb11606168c5a78cc716ee1a8c3898a1b1d3e129455d85ab1ca2136450b85b3160e1a3419d8b0502723d1476f8b13135e257c3ea89611f2a268c4cf8999099e03cc2e88439036a10ac1a58215044e1f7445882991a76192472c8bb30b963acc7608ed70f960a342f4827103e21b341968dc684e309c4582443994ca017c4248439088629ec5448903164a18e44f68ac30b5e25d42c5432d9a9e26ec4498ea71d7a3b4c3cd8a870b3e166c4f88884843f2f84589413596061c3409b813516222c5c112821f03e2296c4c781b105121fac196457f8eb2267221cc909121e2412211c8d10932114c69d85f91a9d0f7e35786e310810a665338be882432e3c2674005962600143568b17139623745328b8f17b90016589895300090466541841e81cb2c2c21d88db048a089c183400596261ab458b81070d5a2c5c0da800516222c0c02f8b0f09da039408c8437087225745ec8b050b9a048208cc0e5160606d40028b0f09da1ab458b895f1622017c19a895d0a92153408c8b1700be1734090c66312c21f12072cb03000a2c3c27686ad1622017c0728435084210dc21c8bd902422c12072cb0f0d5a2c5c4af800516222c0c02f83350a92153408c80050d5a2c5c58888dd14ca2b2407241219366198c58b895d11ba1f9c3d0875d12c2267c4cc81cb10062674554885902f6186c592857f157225c430e811f902616ba08ccb05010e1f9c582833709da06d41b4850b0ebe088419082a3073e10243aa40e59366198c4ae895f13961e843b9875d01ca2584547899f1332072c5eb861d133a200c42c8b250c362622002cb13000a13b458786ad020e2c5a002c0050d5a2c4c58b810793962a0c5f08414800b2c4c3b983df08423cbc3568b17086a257421c8437036a1a8c5858ad51cce2c3c3d98e9f162232c42d18b0300be00141ef8439086e108421a86ad162e2c2c56a8b0f0f662c44581809f0846041c3a1811f1491041e5328298800b2c146638b4f0272280404486091216371c0cf8eb3015a2aec5a889230b16041c3d68d4f0fea0e3c52283d70b86234419d8729134e1aac002864f024204643758edf1d82174c3d7838f1b8e2c5c4af8f951cce2c3c6cd8b0b1d3e0e246588b031a7626ec72d86871cde3a9c4a387cb06563944452462796161ecc31387f515651bae41d8a770c521baa002c0050f6e180437b43df92be1dcc1ef432b9e8617a474f8ad10b361e6c1398f4d0656167c34e8b9115d10f7e58885350a3d0a6658582990f6621841ef47c58d5e072c0cb860d0f891ab63568b128fe31d1452c4007906e21543f8800697db234c39a896117792fa641d87350dd5) (ReplayFast.packedGroup 6 0x113c46880b51d3e366c6d28b0b09b2331c2ba8927025e399400585ad04ce170c19d815f0ba209c2187c8d312c226bc58587b30cc60cb4317886112ba18e40e585890e260c3a2e8ccb1137622121a4c53708d50a6e18e8bd503e719ac26741ef962e2c4c4a98b1112c21c8c3d98aa110761cd405885e50a660f6c26782450dba063c39f8225044207bc0f985f5026204dc1448736800b2c4c5878723000a28c46e386a31a9e2c4c58787231962168c6ab890b000a0a6c1a48d3b089e23447b3813915761eb4585895f1f2a254c74f8961092639943d98d9b1dbe2d4448e85c30676394421f87291cb222447538ec31522174c45b8ad1137226ec663849d92ba072c235434991a61cd45f6866b0c490a6e6e38b13161e1c8c0028961135e0a9458b895316163d1465885a30d46353c6ab890b15761eb474f895f092639943d98d9b1dbe2d4448e85c306760a6c79783051d6610fc76085d306922c4c587872312a62c2c3d98b17000a25844d782a505363cbc58884e7036a20ec5d2849d129e085224ecb1710f6139c0da8313083202c44fa84cf03e62cf441243499a76113c4688729020e22447538a910f9613742f4846b162e21ec6a786a30ba21ffc0f2429b96262c3c4a98e9f1cca124c3518d4f0e4632c42d18d5712162d442e1833b15761eb448e800512c226bc1528f451616257c7ca87b31b363b7c728843f069234ec22788d10e5239644488ea71d862a442e987cb04ca12745898b0f0e4632c42d186a31a9e355c4858abb0f5a24744a98e9f087e39942498b510b860cec72883491a76113c46887291cb222447538ec30ba62a441328edf0f961d847a28f4d0be600144698961135e0a9458b887b1616257c6cd80e51eaa3d5c35287950ef60d54574829b0ba22a24331832d0e262c9224ec6e70f362b444dc82a908d50d265898b0f0e4632c42d186a31a9e355c4858abb0f5a24744a98e9f087e3944732849316a2170c19d800512c226bc1528b1710f62c2c7a2895f1f2a2c443d98edf107618645df83d711a21ca472c88911d4e3b0c54885d30f9609942ed8b13161e254c5888723161600144698961135e0a9458b8a6510f603947aa8f570ef612741aa829d05362a243d9883b177e0274189810514fe0d242fa45db8dce1e6c04e83130e2e07947698eb31d790d2602183488ba33e5474f82a9110a2b443cd8a870b3e3acc2cd45cd8e52371a2d3c9cb0c362c9455c8a08806f01740e78393006d15f658b8af31282021c2bb42a9960a04e466389bb1b8d097602e8b0b066e2c5c12e8b0b031a0aa212eca9d16162c5c2bb818d0a9e13d40d7825d0f0115de58b86070baa0652138cea715a23b0c54885d3116d0566075827081572c2c19b854f031a06d42738b750c2202a4055878102b21d32178c6310eea1ddc17845678e6227f40cc402996161a4c014805b0c2114e633584ce8a6f1d243a584ce8a3b3b4c7598ebc8a0f2b4476988a509ff03a43ee44d392c2198c24fc95d156111b6582866313c107160e284ce855724a458242a5961e293c5288577115e072a05acb0b1b3613645af403d9616153c0c68611055602d40148607007a0a9222ac4f500aa194c5d7824517bd1146587829b0ace0834365444792de2a7a191c1b506461f7c376444380162d72220c63108d90bd64d182f4887f39445878e650926261221cccb107ad0d960588364882b0f5c21643cd96fe21721e2c5db0e510e1e72c889086cb234c428866902b50d2e66389c31316195c1a5436380be177c16c4355927224dc2ca86d6801f2c642158017001e09740b78ae1144506c626981b0869720c46a7415b8e6a29ac5e34159832a0eac0ad815886871d04453432d935a26644cb432b878e127a184c9d3070d0a66220843f15790a1638d83cd12cd09c609a8a6e84a3250c3b88980846b217c22387d30a65087e3ca877b1649086e3a08a8d120907a63a08308838b1ee43a4883c834f20ec42880b1050a1152097ce65161e269c09741758ca613dc27f415f9962098c22788d10e522c0c6cd8b05198e04e408385751039041641b89f681e336cc15e8db081d7008c010810481d303a4075838e81df03bc078838e826b006400d8104825f124c4c14005800a2c4c085cb190f7a14da083ce511cb103ce12680d910a1012646e873510a219a45de404596221f7c2968601012e0fe41f44005800a092c0248b0b008a00141268b1315aa25745f340e5933e14e2024ccb10b46001458584d90d462c0c5a7890b009212946cd85ad1576285c1338e510d1a286c74f833b008a1f9c46e80f3160a04bc27681b5198e1c9c1c4824d00be3b7c589895f15aa041c4ae80e51f2a189c7338759071e21343ae89831d663b042e98a29071e399c6a78e9f160606d409c86a3196234ec324810b1cb21a1c22888a51706251c568859b0f961e6c146832b04e610ac43d85eb15d2167c79c8f4f04ea27c42a2412f961601143938bdd1625042e2ba8dc710b903e6122834a81e7011458781071625018e75e8ec11522174c45b83551da627040f240499576285c5834045962e001453288dd008a198c0248b0b031a018c0878749099e2c4a031c24d09fa057a024c005008a0934235810f0e92133c589404591ba29947288a1b1d3e2c5c002824d1962168c2528b03160a2d3c5bb8abb0b56069c58288dd1436)) (q (ReplayFast.packedGroup 6 0x29545de84350bb2054c228402596262c3c5828663004a091429b899c804b2c144af8b19162e10ac2a784e7031a06d44a98b110cc60bd439189b306c60b6439b846d012e013c01e80250e1901160028b1302162c4c0af81b5000a0cdc589804912be2c6404381a7148206043f2894114e6143c50083ab052e0d5c0cc829d012e01144ae896113c901160a788dd16821d7427681b51336268c08d84c90ade15ac0908044834f2c4c024895d161e25844f2415f92a62c42085c10b02be1ad458b886d0e921d2c267415f91ba0cdc58789af12a625844598b1110922c5c04384f7031a1fb450180570c0e11440a987490e96133a0a9c8dd14ca29545de89d50cd623bc47a87d4829f198c06c83be8243102446380a715f5046e0f881ed01ed018e0588a36809306d4002833701ca2c4c58b818d0d6a2bcc27386ed13fe2c3c113805f135e254c469896102160a942a7842b05ae1d6c23c873708a208340d180a9058e0d54175895d0ee61ba45268a8905a2158402486db0fc215fa024c0ab055a029c03583e10a5e160a01ec8d3162e139c0c681b512be1d7458c87731346153c21582d7007a1cdc05380970e1e0faa002cb1316161ecc0a98b13000a048458989531d3e2c4c0028bbb1962168c3518d4f1aae242c55d87ad16161ecc4af8f9500c604e46cd8dc70d36247458f833b009234ec22788d10e52053c66389bb1ca23a7c7b38e67176a3b7c08d4153960a053a090c8dd14ca21b44e5874b0241053e4b0849c82373a7c73386871d4e3b0c54885d3116e2b4445281350a0e3acc75e4049907602c4024400580c6001402e8b0b0f662c4c55081b509da054c1c4895f12ba2b54313815f071e23745dd8727029e1d643ae899b1962168c3518d4f1aae242c55d87ad1d3e399c09c8b0b0f66366c76f8b131b8e1a6c1a48a29123a170c6638d3b067626ec03c8687176a2e0c7618a910ba61f2c26e8e511d3e3e540da8e67114a2b443cd82730bd606fc7ca87e510f62ba408d842b09860e440d3411b9d66166c2cf8f391e9e09d421987ff023506fe7a1869d1e9a2e442b18ae90b3e3acc2cd41a7886628420afc1b51616236c21d822702b309145394153829e2c4c5dd8cb10b461a8c6a78d5712162aec3d68dc7123a018c733813916161ecc1a48cc708461ca44d3869b163e257c7ca800509da01745508d9b1dbe041c5c081530f6620ec058873510a214cc3348aa907b60b5426741539a760aa4343828512a63a7c7538ec31522174c3e584dd1ca23a7c7a284ed036a399c5858153000604d44468223114a091439f8ad1031e1e6c2c687f50e021b9c3ff8f2e82a72c5c43d8e6703ca3acc7a28b170fca13b40da8ebd1da61e6c1398f4d0be6103c2cf859b114a03a40ac843311620a5c373808b17863cba0a7cb1312a62c4204fc66310c218ca031cb1312c2018c4ae89e480c72c4c3918cb10b461a8c6a78d5712162aec3d68b0b12be3e544a98e9f11a62584002805d027213640058d9b0b5a1ecc0728edf162e13d404f8f671092069c53d8a89124234ec187844f198e23442ba80b51b4a249c13385b7067639445d980631626053c469896112a62c4439187b30e8e2ef433581bf12f2010c04d846e80c719446e386a31962168c6ab890b1a76113c4688da5027215d44938e511cb23a7c4dd88931d4e0c4c7598062829f234c4b089af080e21f44ae866b0e322ef204fcb1710f62c4c5858aa1085606d400284f50e4632c42d186a31a9e355c4858abb0f5a257c7ca89531d3e2c4409c87b31b363b7c6e3869b123a027c2b584c3096a0d240f78cc71a7626ec03c8e5b0b6e2d1c5bc8b8111263a9c7618a910ba61f2c26e814f111a088c02082450e4a2f540f98572829f1f9458b81e51d66053c79784330235053e7a28a650fca2c5c4698edf1d7a3b4c3cd86e71eaa3d5c4118355012e1dcc21983130a6a022c39d86c5008624541ae411b88320a5c20e808a813f2c4c3918cb10b461a8c6a78d5712162aec3d68dc7123a1a6c00287e5162e21ec5858aa1085606d427a89531d3e2c444af896100ba1ecc6cd8edf03623944346833b013e34ec22788d10b9a2ecc08383490552224c7538ec31522174c3e584dd023622341118595078e0d04192873f07962c8c144876b0c89046e5508b17085606d453287e51e8a3e5458888d303ca046c3cd84330626185c2928297142227c400086c5083a072c18f8f2f0dce3d547ab846706aa0eec53c85fc82373b4c7598ebc813f2c2c3d9883b01620f6c39a84cf068e2aa4299400596161ecc5898b0f135e234c4b0809f16262c3c4b0800512ba2792002c13916262c3c39186a31a9e2c2c4af8f9512a6234c4b084930f66039476f811b1e8a2c5c0028b13161e1c8c65885a30d46353c6ab890b15761eb4585895f1f2a254c74f84931cca1ecc5508d9b1dbe06d42b58b9509ce21ec6e3869b123a170c19d84b503de34ec22788d10e5204bc08388911d4e3b0c54885d30f9613741a482a9110a2b443cd82731e9a17cc207814f042a088c02082450e4a0a6c101414f9d3e07942cf8eb30b35046e7b3884914f62a240d38d3b061e057c6e3409f960a11b4331832d12ba027c0a9846a813f2c2c58288610c5e198c3d980e5013e0ccc569897b12e61fcc08d814f0ce622742bd4271807e27d20afccb10b46355c4858abb0f5a) (ReplayFast.packedGroup 6 0x106c0f683b3033215540c1847f0752048c0568025034d03fe09980ff008621444ca88fe8877026c58844318f5e19c41dbc5e90f9622f201acb1707660edc23f8183033200d43ab42539d3e1cd453589b511ba29540cd8e511b36331c5ac8b0b09b20ccc0028b1516262eec6588b0502720b9c6a783d704a62aec58b8b8b0b662ccc05a868d06762484113891116320c147a28f671dbe2c442978f311d6610c45a1873b099e16fc0aa83430b921ebc2f48303049e0bac1bc8f5f0c561f2c3388bb30e52371a218c19b0e6a29ac4da8b0b163220ec3d98a6b050e0c7c4f9899510a10d0e765897316163b2c28b89750fe6161a0cdcb13177632c458b8b19000a2c541828f45198e2d6458281391ece3b7c74f8f31161e399424982e71a9e0f5c1298abb17160c1c72885b30b860cec1a18b07087e10c41fe819a8863172c3d785e90606093c17583791ebe18ac3e58eb30ce10d0e74f8b0f092639940028b15198e2d645898bbb19622c1409c82e71a9e0f5c1298abb162e2e2c1838e510b66170c19d8edf1ece2ccc1828f451e623acc7288e9f016a10fc1a387af0bd20c0c12782eb06f23d7c31587cb06863af475388911cb21ca46e3441f851e0baa0d3cb15083614bc24a81a6881f091429943ef9e860d7445e43eb849e0de417543e18be20d741efc3051e850f163ce83791e6e1aca1e1cf3706a90e6e7328b0f0926170a1c3c9830d5603bc1e2425384a622521b1c5a51eb90d763b085ea86ab1d847a7434f9d863b621a3cec10b9d0d0e7608ed8866712942d6430f8b5216b2183c4a50b55002e00585aa86073e542d042f19f2a0c0a175cf9509b50b962718b0882eb29040ba42d986ce1db2168c78f16190aee00d8b34856b110458642b3967e2c52156ca111631080e010820281db03b458441058f660412152cb8516290a6e21088288533134417242878cfe2c42142c3c305690a0e3da8b0c84eb1b4458740f592be21c206dc0db01ba03d2070c0e10ce909ce10c839a8237046c58641b18ad606c2124c343161908d610c8286844f19ac4fc421984c61262103c24905d9080e00c8095862605b404a81f083e723544de8a83116a252c32f85d909de24ba0f8c24b0a6222fa0f7cdc716262c2c56a87b31b3626ec6a787410469079e24c81e711a107b658b84f51441079e658898b0ff6353a0a9c31319622c4429783ff19ba336c33f824b013605b4141814b02a506fe1af829883572f3c3ab41a794de079c572419b962e106c46a873514d6137c27c8b21040d057e129890a82a70d7c15b41218676172a08fcb170862175208dcd3b03aa0444131885f198e0d3c658410b906e20fc25040ed835e062439f404f9ca20e1a024c8931d4d01165188b0e805706d419b802a807b18fc33340258f0611f2002c005004a252446e874113a6275448287590f122672012c0250fce0012012c00516260094331895d12c225a2012c025007a2c5c0c68005160a1f9402e8337008a10ac54d825d16c6053c4c040459626257c58c403d807a19ac0028b0b16261cf4267403d961626040024025800a2c4c58788d3004a19ac33482f115cd009658788d3162626bc002896112be0bc458c8025162e10ac27382d7133a08343c3878905d500965898b0f11a600144b082f11616246a007c97b12fa11f2002cb13000a0114582866312be2c644ae8961004a00f40228b13160a198c00782450a6e267201eca6511ba072c4248a5510da2ef427b8435162e06742348a9b0baa06342a784550c2200f4122899c807b2c144d98a0308da25ac3b482b2801f2374007803d16260114582802512c2257433189b301ca0cb429b89cb0f42200c4ce885902f6186c59280ed00be009427681b516260114582800f0a6e00f44e588030cc60cb4002895f1632267442c80e502f626cc3d0861b164a046c0c7821912ba2584076805b14ca1d744a98b110ee600a469d8049009e2c9455c861b139629945888b1903421b8c2d38543063e1084297895106c215bc2b583ee809f065c47788f90b4e14fc0b7842109a214bc1af8465017e0d82024cb13008a2c144a98e9f000a257c58c8dc7198a2d643518d4f1aae242c3318537133a21844e7804916e2247458f833b004a29040da84ed143e0794733898b17322ed42e580e5007a272c401832d0f42216459281ab1366186c6ce817b0eba268c5a08cb1001e0e2458889610ee625747ca8edf0cee06641ff81a3012e1a1c7538ec315221f2c26e804f00b6042c0c782190a3a1e6c139869d0842104c4a8830b0ade15ac57a411b8cc2042c4b8811e81db2ae427681b516261f1402785b501da2622085c95d0cc619843db89710b5e203c0cd85b507be133a027c9cb09da06d458983070f8a2aa411385b50f6e25b40cd402993f22ac2007cb13008a2c14331804f16260114002895f1632063401e89cb004a254c58889610ee625744d1800f00520e4420e86c514ca107c18f8a0d0a7d013e46e875c801f2c6421584ed16220dbc4158a2d09161fac05d800f01221b1424d4049962600f44b0895d13c900f65898005008a2c144af8b19004a198c58b818d0a9e10ac15d8a9b0052091429b899c805313b40da8b0513661fb4014805f08d900965898045160a25844ae895f163226cc0028b0f11a600f45898045161e25744b0800513ca009201eca650396))))) (q (q (q (ReplayFast.packedGroup 6 0x22d40228a83096a056c08484bb00be19ac4aa824d06d201dc5e9881904461df42aa819904261982059cb0f11a62c145888b15039e130425989e706b6183c1b0808d016608c40cc829d065e0144208809b040e1a542018997081a036409341478d462c7209fc025161e2c2c3d981088247036424f410990760d92079c773163203cc58283371622001c0028b1508420094297883b162624ec445824d161e26bc45a8735008a14cc02f807d176d03fe175824e81e72c2c3d98b0f004a2c4c47380b112c2056a012c7350049032644980b79d4e00ea01bc3910d8d009658b8b051632001458a8007162200dc012811f0afa204405b8b050152291c06a8b74816f017458b84e7031a10842a78479066e2d8a012c7731632001458a8037162e001c588842112760934297883d1076222c2f284e705ae153c0c684e108d211e4299820d0ad615bc5898b0f135e001458a8489091a063458284e7098a01f42b3802508060c8a03ec78704e900de3b98036809b1ca46e3403d9d6600ee1a38ebd0f5e0d3c1db403796161ecc5828007000a2c545888b190a5e20ec5898ba5007a017403e81310882286401d89a3064e0294026806714d6237418f835b146a257447f87590086068401b819480fb2c1401e8005162a001c5888b19162629ac46e8bbb016e268c03e831f06be241c47f804301922c5c0028b1508422a52064c29d03321ae45c6407d8806001458a8b0b0f6620ec5d28b17160a2c64210852f00fa13440848aac816f001c0028b1516222c6405b835f019206643ff40b7850e2c6203ec05d162e139c58a8421016e02342a384b9099601f2064c005162a2c5c2108a94807b001458a8b0b0f6620ec5d28d9b198e2d6426c8333162e0c147a28b0502723b7c5888e9f1e622c4c5878e6511ce03241fe8e5114d62eec2498cb1006a2aec5c585b30b860cec09189a30eba25743ac803d063e0abc483893113a2353c1eb8b331b8e02d4394843f1cb2172c44887af1d4e17a445d87cb0c563d7c178824f05d60a3c3588f370f3a3acc75e403d9d3e39945878005162a2c6458884931ca2366c6638b59161613641998b0502722c4c5dd8cb1006a2aec58b8b8b0b66170c19d813107fa068c47387b3060a3d1476f852f10763cc4026803b1d66017c2e4803d0f5e353c2f483d7166602d421f86710f9618ac7af82f1049e0bac14786b11e6e1e7475e8ea7112239643948dc681932c3c4738b05000e2c440028b150192268c53580ff063e0d7c483893901e606642ca40ff800a2c545828b1316222eec58587b310762e9458c8007084214bc07f84d1021103fe0028b15162e03fc58c8421162214bc16d8715096a09bc19841238262025c3864109906607d422d40ff962e2c640028b1508422c4454a40c9800a2c540038b0516222c4c5dd80c906be03cc14e809b16161ecc41d8ba50e1903ce0028b15162e2c642108b11152903261438b18800f001458a8b11000e23b430c8b0b0cc61b0c58b87731275001e476800680771cd45d2840f0391009600c8b0514b1001e3b98b19000a2c5458b841b160a1cd4588852f10762c4c53588dd177626d427c819b000e063449d8185066e222c54d8469023e184412680f30a660efc1d9803b00961e2434580c9081610241174007800a2c546638b59160a04e45898bbb196200d455d8b17171639441828f451ece3b7c74f8f311616366c26c83331d66094c733800700420ff42d98dc7102224746a78b1f109a0f5c19d8387028d001e58988dd000e268c3ae866b1622001458a8b190e6a2c5c53584f9160a2c2c1298e671d66366c6638b5909b20ccc52a8e51177632c41828f4502723d9c76f852f1d3e3cc401280af0472057c55d8b8b0b6603fc001801b026a2be419d84cf02aa0d0c2e487af0bd20c0c12782eb06f23d7c31587cb0ce2260c426891d1b8d03fe39a8a6b11ba39446cd8cc716b22c2c26c8333000a2c545898bbb19622c1409c8b19162e13e41298b110a5e0094057823902be2aec5c585b31d660c147a28f671dbe3a7c79880ff000e23740028b1516222c642978735162e106c53584f9160a094c01280af03320f744f540ff9d92053448e8dc6806b1a8c0af402590762c2c3d98ba5160a066c39a8025026628641ca8594804b23740038b11080610140028b1510762c6439a8b1714d613e40cd8b0b0f66094c5d289b5083614bc0f683b30a8e152c01283a908fe060c35f402583da1554582805d162e286409186d9006a02b4084836f08e600941158198800f001458a883b16321cd458b88dd14d613e4582819b16161ecc1298eb3174a2c4c5dd8139198e3b7c588852f088210ec057800701362c42003c3e5063e03fc58a8b11163214bc1f2831f061639446cd8b59161613641998cb10472057c55d8b17171616cc39a88dd14d613e41828f451ece3a7c7988b1302ee23745358ecb0fba001c4cf813e82ef053448e8dc6829b057c58587b3163e0cec2e487af0bd20c0c12782eb06f23d7c31587cb0ce2108c5d987291b8d051e2e48430800f1cd453589b511ba2c542978199034a0dcc2df873b02ee051c0a68007034e2a2c4c34441960a2c4404b81310616019c20787a688772c4c0028b1510762c6439a8b1711ba29ac27c8b0503362c2c3d98ba5136a2eec588852f08760f9418f835f01fe2c1402e8b15162e) (q (ReplayFast.packedGroup 6 0x7840ee81e2804b2c1458b80071622001458a8b190a5e009427a8065005206d426881b10fca018c00c85950082088c1f683c7079622ac14b8289006e0cfc40c8745140215bc023848700a6120a031cb11162e001458a8007160a2c64012806500523acc5898a9503ca34ec38f8cc702222aec09c88dd168232c410c84970fca097476f83051e8a3a7c7988dc7050624740318e67163e0cec2e487af0bd202a406c89810e3e331c0888abb160a04e46588219092e2474728884d16321f9412e8b151dbe2c5c1828f450d463cc46a780b1066e06d40c08a4112822c643f28297010e0eac2878a0106ae066404b805d0ebe29cc27682a1052a0a2c19a8819057215bc1f8852c816301e46cd86ab020e26ec3388893016102a67a28005162a2c5c1828b19000e0094582806500523b7c7988b111d662c4c54a81e51d3e134446e8b4119620a0c69d871f198e044455d81390432125c6e3891d00c62c7c19d85c90f5e17a4733852f15ca1a8c5238e51009a041c5d98e6f0ce202a4058c7cb1d4e18ac75e8f5f0f3a0bc479b824f0d62107a031cb11162e001458a8007160a2c640128065005213442978ae5036a23745898b41092a2cec54a896100c62c5c58284f511ba1dcc01b895d0362100c4d1875d01b21d640d08a0109ca02940448325068204a424383af0762120c284854480cb2c5c27a824d0f6627ec585825d169206342a781b300ca117a014c0071a761c7c663811115762c1409c8b11000a2c540128b13177632c410c84971dbe3d9c58b84f516321a8c74f8f311b8e0a0c48e802904463944346833b01620094582859507960f1c1118b11000a2c545898bbb00ba2c5c27a8b19074a0e641d0872f04ba02cc06980d913021dcc07687c881633acc058818d023e021c2234029800e34ec38f8cc702222aec5828139000a2c540128b13177632c410c84971b8e24741418edf1ece2c5c58c86a31d3e3cc40658b05004a017458c8b17000a2c5458989af01f2268c43e80d91d6600a419b854f174607b207ccb11000a2c540128b1317762c5c58c8495160a3acc0148185023e104c3f840cb963e0cec75980b10a9e047c20981ed0e8a291a059cb0502662c5c416822906220c6c1a0828903d502c6733871f02222aec6588219092e247458b83051e8a1ca40838bb51cde00ec75380a984321ca46cd8b0b0d0e23ac4dd80e901de353c327863f10be0e3c439802b8b1a190c246886a8053001c69d871f198e044455d8b0502722c440028b15004a2c4c5dd8cb10432125c6e3891d05063b7c7b3805d162e13d458c852f060a3d1474f8f3116161ca42db810706762de41a387af0bd20c0c12782eb06f23d7c31587cb0ce23b2476583fd03ca0fcc1fd81ed15ca06b41c685550a96135426b87f907622c8c22b858b064a0492012c00516222c5c58a8025049a1ecc5858773127500965878005162a001c01281b516222c5c58c8495160a134459d81b1162626bc69d871f198e044455d81390d463a7c6e3834b11a2125c48e80291dbe25840558b430806268c21f887d0ee6257406c81cb015200ac111805113821bcc585884f01f102a658c8b17162a134454a84e716262c3c4d7852f198e2c143518f3115ca07940d180b1066e063423482d70152222c0e48489041a032c02f8275166102c67a28b17060a1c7c0888abb11a2125c183891d04ce0e6c19d85cb0f5e17a45878b0b1b361ca408388911d4e22ec3e5862b1ebe0bc412782eb051e1ac479b879d0b3a17446a7863f151a19ba055c007036a001458a84d1162600a44b080630082088c2c84063800a2c440da8b1509a206c427384950a5e2c4c5728aef0ee6257404b806d01a6035406c81cb06160d6c0ca8acd133a0fe41f880ab0312217c0ec8b310226152c2b781d6805320f43a581c4804b3b7c74f80071a761c7c663811115761a8c1a588d1092e0c1c6e3891d04ce0e6c19d8f671632001458a8b17060a3d145888f3100521dcc49d8649025e394472c802480531ca4083812f004b22447538ace800f001c4af8b12800f2c4c01289b30cc6001c0028b1516222c64297883b016213b405981090ade15ac174877312c225740318ab10c5200a412687b9033a096c02f88190cba09142a489a3098a0da403b82ed0446001458a8b110a5e02443f4875103320fc43ef41098166001c0028b1516221dcc42540b3804a186458540b1961e00943448b1309a500963b981270f7609340848005162a2c4458c8007016602c401284210a5e222c4d488190ad615240918b05066e01742768a7303b20a8c3aa84090fbd048e17c812313b62f4c3c38028824f20ec012812702461442093c007021202cc2768b050162017419b81d9031e20ec0128b1310a21dc416a853882471dc417c4109800e06d2079cf43007502c60128b0b0f6602c458981bd099d02ce5888b19160a00945898b0f027e02cc4698005162a021c1e8812712c2056a059cb050166001458a8b11163204fc5898961066e021c079835b024e048c5d18057032a068426740f3962202cc04b8b0f1632001458a852f1626234c4b089af004a1a544cb866b02b502ce5878007163204fc0028b15162214bc210888b16262c144b0856f066e021c07989af004a02cc084414d849e3a9c2b282ea824f06740ca841282132c3c4698b19162a14bc210888b1626) (ReplayFast.packedGroup 6 0x1ad41ff8f4311263a9c05bc3470f5e3af41a787cb0c5617c401d83031eae093c51d82eb15d20f12059c741157d01f65888005162a150403e877300bd01f60318b051622009458986e1010e001458a8541066e0134059865701b2053c3b88501005201f2059c063000a2c5458986e108262c442a0804d11ba2c1405980970152291a059c063160a2c440128b130dc2021c002804d11ba02cc46e8b130dc22c540db896f127e0d6c5368886816701f41284029836e25bc01487fd06b620cc40440a981aa1d143ae829706b61a5203ec601160a0cdc02e89b7053e06043aa819907461652031cb0b00c61ecc589834880c7018c4af8b1280cb257c5894063800e01345828005162a2c6403184d10fca0194033cb15162214bc010805f07da0a5a032cb19000a2c54003804d00c62c440da84d1162600945858b0500ba06c45c8852f0f660a74032866b0cd2036403680a9162a06d426888dd1682006401b8403012e102c4ae84cf05b206840b783b905de081422d80a50fbe0f7406380d080cb001c5828b19000a2c540268063162223745898b4116161ecc0d8852f0eba268c0328019006e034c3b9806680db00945898b0b0f66001c0cc860100821cac4ae82d880cf2c4404b84d1036a2c1402e806d06160d6c03383f907e228040b182050fbe102c1a0875480cb06d45c886350c020c744c0815880c7001458a8b111632001c69d871f198e044455d87ad160a04e46cd8b0b09b20ccc01286a31d3e3cc45898f6711ba3b7c5dd8cb1043202d46d2826700ca01f4334877100c614046a78575124e16dc19d80b3003a008424a88e103ca3d0c75985c90f5e17a4181824f05d60de47af862b0f9619c47288bb281672c145898005000e009458a8b11009a2374032807d0cd2018c14e8e9f1a761c7c663811115761eb409c8bbb1962086405a8d9b1616136419982671b4a1a8c3b885011a9e15d449385b7067603643358edf1ece01743d98f310166006401b84050806394472c8bb30152102c05b84f5162a2eec00c80370806101402e840b12ba133c0e5808f0ffa06445a240b79d6625742678f43016102ce5898005000e009458a88dd00ca01f43348063062618d2058c1cb05b22eac2d887fd02de399c43982051cde088447580ab869a02da054c0d916162b54114812b048a02b42e286fd0a7101f60328b11000a2c540268b1311ba2c64297875d134601f45898007000a2c5446e8065004a29d4536893f0e921d2c267407d80fa0d7c4a680bf07c501f646e8b0b004a09443b98b13177623743ae8edf00fa1d243a584ce80fb3a7c0038d3b0e3e331c0888abb0f5a2c1409c8cb1043202d46cd8b0b09b20ccc1338da50d46353c2ba89270b6e0cec5888005162a267c4cc89a31ece2c6429787b3004a3cc43898acd12f2270431a8e5114b201b472c8bb301a6035453c8eb306b607bc0ca886311262bf41b58ea701e5018e58a8a7514da24fc3a5836700c501960038d3b0e3e331c0888abb0f5a366c58584d906662c1409c8b11000a2c540268b13177632c410c80b504ce3b7c46e8f67163214bc3d980250d463a7c79881b7036606bc49f81051b8e07bc14b8a6d14d229843948e5b00be16dc5bc833b00fa036455787710d0e294c7538a810942172c45d87af0f96019414e80a90032025c01b81df08b60d6c1ee853912de1bf427280a5048a0344160858c81532c540cc8041155501f674f80071a761c7c663811115761eb45828139000a2c4c5dd8cb1043202d46cd8b0b09b20ccc1338dc70e5216dc19d80250d4607bc72d8b7911ba06dc49f8a6114d2041476f8f670f663cc45ef875d0ae2218c4cc810b06d6224c2e58ea70f5e22ec3e5835d0606093c17583791ebe0d5479b879d1d663af2032cf31162a006c00f838311c20fba031cb1514ea29b45c784ce80bf2c4458a835f035501360128b13009a018458788b511ce26bc541856913c625841b3853711e6297a026cb1312be001c582802516262c440028b1516320134209808700a606d4553404d800e34ec38f805f17b632c41318abb160a04e46638219092e0c1c0128b13161e22d45418e9f000a3cc458a8b0b1b3602d43d98ad504ce0e6c19d896100a6013409780630cd625742794063836a2c3c47389611dbe2b547a188b5135e2a0c0a886a31a763a7c4ae81cb09e625e431189c11a9e0cf43ee8eb30552172c3388e5b0f5e1f2c2f4862b11263d7c75382f11d7a093c3ce867b05d5014e58788b511ce26bc5418569008a018c029405f9626257c0128b1300ca018458788e70e0e198c022805f15062c440028b15163214bc03e89610ee62574267888b03961abc3b7860d176d01f60128b1300c22c2c3d9897e80cb2c4c4af8b05004a2c4c022805f161e22d44d78b11000a2c6424a806509ce06d4054818d066e1cb45028ba30e8201f406c899c81532c6458984e7004a011402f81b516162b5431387b3161e26bc45a88e71506054430f80ab0b62268c3ae866b099d01960128b13161e22d447389af150615a4022805300c72c3c4738a830ede1d2c2674053955e24fc479890c804b2c4c4af8024808f011c5884025800a2c5458980250cc62c5c4b0877312ba072c4ce8861165e2c2a023c09717721c32012cb17000a2c5458980250836257c58c4037803e09fa012cb1312be0092014cb1512de))) (q (q (ReplayFast.packedGroup 6 0x2c4c012802911ba10d431b87a116162184317832d0eba267c54c403d961e01844698bab099d00de0028b1500522c4c01286e10852109c5828745007a0134523802516261b840028b15000e00a401e841b160a013458888dd0032109c2148745168200dc0ed8e51080610146588edf0d4634ec6638111086a14046a7898b11a2017445181a30e3e2aec18381391e863d9c74f8f311b361eb405a8da504ce15d4493868d1cb22ecc19d804b1d3e001c69d871f198e044455d87ad060e1a8c0148435004a2c440028b1516261b8420d8b05007a01342808d4f1316234405a8267084e10a43a288dd16823944346833b1b3636944518139196215d44938bb31cb2014c58587b3000e34ec38f8cc702222aec3d68b05007a04c400c8005162a00a458980250dc2109c21487450272106c7a18f67086a1a8c74f8b111e6206dc0d9896f174e0dd46e381e7052e02240528cb1006e3b7c0268e6716a21ca448e81070a1a144c28d87a703de10142018bb50b6e13ec759832511260cec055405396161ecc00c803713461d740ed86690cd6100c2028edf003e3d0c7b38f3108163acc4ae80b1099d012e1208eb3068207bc15580c8807b001c69d871f198e044455d8307000a2c540148b13004a1b842138429160a1d1409c841b1e8610d43518e9f16223cc401e80870da625bc02b86cf11e2250c6a78ad91316234424b805317763b7c7598e51196216cc1398bd10d1a0cec025801d11c207942e487af0bd23d9c0ed8303049e0bac1bc8f5f0c561f2c3388bb31759012e5828ad9066e180402583ad136d014e0268024807b001c69d871f198e044455d8307160a04e40148005162a2c4c01286e108363d0c7b384350d463a7c7988b0b1b361eb426c8edf0a022eec6a78cb1043209cc2ba80b5124e099c2db833b007a146475981ef1ca2041c4498bb300c500f60028b15000e00a474f8d3b0e3e331c0888abb0f5a2c1409c8b13004a1b8420d8bbb1962086405a830704ce10d42808d4f0d4609cc58584d91b3615d449385b706763b7c7a18f671e62076c01e801d004623840f28eb30b921ebc2f48303049e0bac1bc8f5f0c561f2c3388e51176500f60128b130dc22c2c6cd80071a761c7c663811115761eb458281391622001458a802908362eec6588219016a3a7c1838267086a14046a786a304e613642ba89270b6e0cec02981bf00be076c76f8ad50f663d0c7b38f3100ca207c321848f03de041c4498b791d4e00f2032c6690cd6014c0038005162a00a421a87fd14ea01b2031cea700763d547ab84ad016d017e0028b15162623743ae89a30bfd014e74f80071a761c7c663811115761eb458281391626001458a802500521b8420d8bbb1962086405a830704ce10d42808d4f0d4609cc58584d91b3615d449385b70676237431b8edf15aa3d0c7b38f31036e01945cf8375020a24fc0f78a811cce29a40838893176a128475385cb11761ebc3e5862b0be20c0c12782eb06f23d7c7ab848f14162f32026c053162500a60028b151626018c370820300ce001c0da804d1622001458a8b91162600a4031852f0ee6017c4b0895d0332290431888a680cf2c4c0318005162a1b841018005000e2c545888b13004a1b8429780290cc6013446e877300be018c4af896112ba072c49f8a6d00fa00a43318b13000e001458a88dd0eba00944b0895d039624fc4798e7d1ca229844cf89a316820cb44af8edf1a76019c66281110dc21dcc3d08f6700c61c7c3518e9f1e62182c0d98bdf1b3a2dc46e3824903e6216448e8d4f1cce0dac250898b02a6213459c88a51732396c44989831d4e172c45d859d0f5e1f2c3ce835d1e6e0c0c1aa808c80fb29d431a8199166e0c4418d8a2f00aa09244ce807d05be09142a6854905c9023635983ea80fb066402a832a80cf00140038b1516222c4c01286e10a5e00a4331804d11ba1dcc02f806300ba0cdc043875d12c225740e5893f11f6019c3318b1311ba1d744ae8961039624fc47d8a6d162a1b842978bdf12de092434b835b11de116c26786af06ce275c27b808e80cf02cc31a8945133a1abc34b88ee8053018c0038b11000a2c540268b13160a00a426887e511ba019c1bb8b190826025a033c07d00ce1b8203ec04d000e00a40da8005162a2e44031812d160a1f9427684d1066e01745888b13140a18d40cc818706220c6c2ca8a0106420f1c1e5835b0dc214bc14b856f08c603141b0402980c601345888005162a2c4c46e86e10a5e104c04b80290ee6017a014c063160a2c4458980250dc2021c0028b150a5e001c02688dd066e18045a0807d01b21dc4280808d00522c52046c0b3136e066414e83a70b2901f60028b11000e00940268063162a23743008b130dc2104c582833700ba02a474f80071a76331c088871f00fa2dc43518b0502722c440028b15009a23745898b41196208644e18b6115760c1c1338dc7173216dc19d8025036e24fc7288bb31cb229b45ef8d9d00c63acc798852f010e25bc1ad894d011a2c4c46e875d127e23ec6e38b4119623b7c7b386a312be031c280878713ba23bc26740a98eba02cc0cc829d0c6a165418a80a9160a0e9c1ce839701aa1d1414b860e81530da428087410a2227744ed893f133a1eec47d80ca812f14bc5828337012e291c0a780a8816706040598a7481971e1c31e40c79a9e) (ReplayFast.packedGroup 6 0x1d946b181b71a9a217c2218dc710ce331c5ab804b123a04946ce8bc50272257c76f89530e46258474f8cb106ce0f5c0c882f914be206c69d8a691ca204bc1ff84a1035619c402788850f5e1f2c0ad41fd92a62c420bdc9cb01ca0ca40bd41f383e62c4a0facb0d168220f446f88d882e724ec0b9841d0c2107ce3b9895316222dbc58b409582c61a8404a41ef82c602560c68094835b2c5479783890359018e46480630b2d05ee0bd86c883db048445d87af0f9617a4315815502be02520d2c83b114207b20adcebd0f3a0f0c1f0859b0b3e056c0bb81a5049d07b644488a90c210256175824e80f32c340028d4d160a04e46638dc700f22b1404a823883d7036432b870c83cf39440d340d18ce203440c741ad8d42058c0c681ac83c72c1433186408367237432641899dbe048445d8188833707f401bcedf0b6e28543d785e902aa093c175815f0c561f2c3388037176906263d781b2830b262c0eb40e9962a13440b682010d2100ae280877111ba1d743a0893f11f62584282894a801318fc58587b310be2c5c58c841b01d23944595818500ce2c5c58c841b161600243a08f4510be1ecc31f8e511dbe1cf4072892d06122c3c733875912a600ac35487131d3e2f24464818f094205340cd41859e622c5c58c841b060a14bc3a08f451dbe06143548e6712a62a3414c8e9f0702260c574818881d3124c587802b961603a40778873071e193c01540f3809a3534584845301e506466638b571a9a2c241eb80f381e61b944604049976619c43e5862b0be2055413082eb02be01243d186a10f3a233c0c841e186e228020d2c2eb034a05d20c8c85d0321077e07580ef038a0f320eec8c9038a2172062c0c51e61002e563800a83b3060456340258a6a10cc01241d7976207265cb8b651185071607581350bc1063e33880b50952063a0c3c7cb030d06fe4d88874837b367458583530665061e1468186836f2c3c4d78622835f0d741e181ae8213042458241b38bd21f2c0d94029961e39940928493005106ce31581af82aa057c0d6c2eb049d06165e4815301fe1ebc74f85e9095206120d5c14d142a2ecc7648ecb07fa0fdc5cc419b8f963af4146879d030f061c0cd8b14834f2e242cb419b9e62066a0d2cf5b07be0d8a0cdc3c307c2055412782eb02be01241828f430d4105860b08a0683232e242cb8ebc806b168c01a8abb0e22367413680f310de0f644ec40ff979223240a880b501fd063e74f88c8831b3d6c0ba41519d660542014ca1502b2260c33887cb051a23344648ebd0f3a24ac2f88155005209820c4ca150ce203fe3d787cb01fd02de3e580b7030f24ac2f88155049e00a6175815f005201220c2c67102aa1f2c0c2824e80a7361c02940ff8c560d740b1815f01fd0616315815f05d5051e2d18147009906065ab8b59087905de7b082f080933d8402441759ec20a3a0b1cf5f05e1057e7af804882bb3ce47a4415b9e6e17ba0acce5b168d05567b3830282a726fc1a341518b8e0d1a0a6c33b068d04fe4df85c8827726fc2e541278432125a063c0c70525014e093805280bf049c02f40918c960242096c79105b104ae01182ba811b02345864047808e2c2a04fc09f161904a621687be824f00d4599411f806a353c2298b33023e2c22092c2670735048e462839a823f255c351400995160022089cb1715e62c244a085768223268457f410b93aa1be43e040c7818e083a084c5d7047900d601a804c80c7018c1ff41079612353c0834105820a2c4a02fcb930d4500a602f8028820f1a8c5b6410596062eec58640f99162208c07487050b31031e06388a481e708646d240ed914a02da068c0e90a2d032e2948547113503264ea8b8e818f03ac12340c580be3cba05dcb0d0f220ad205bc59d15ad02d6225834e81670a446cd40b192222402055cb1509aa116c23080bb09460662054c221061a04ea04bcb0b032e1e4437c858c81231f0c12f408f826a13fa046c84300fb1cd43bf406d88362ada033c74114c229f44da406591aa086a031c0eb01de091a027c04f1d4d016e1448a7080a7014c02d863b0dca08d2030c35d0be20e247a2405f860a1ea202dcb9700a7366c6d28b0b105e1f8c5be404d8b46258a025cac70e2101267b38378808f36745b882bf160100f64ae8b128077257c3b9893a806f0b9c73340299e5e1a82012c2971325001658989530009001e1228532800b001458a8b1300520a6c0148435004a001c69d871f0d463a7c0028f31162a2c4c7b386e10836109c2148f43006e198c01e8019027a140446e8d4f03aa1dcc55d83071ca23b7c4af8b410eba25844ae8cb11346072c023815d1d660dd4413893f1b8e1d1473385b311e6267448e8cc5109a39f4430868d00f2260c4df8b0b1b3a396401d8153009100f658980370cc6001458a8b11004a1b842978029086a001c01e850111ba1dcc025804d00962c4401b8663162600943708007000a2c5401488dd0ee610d428081d51a9e18dc3d0841b1e86109c7b386a31a763a7c79881b70c1625bc5ef8827127e36746e38af7010e2164534891d198a3944250868d13160cec5cc8e591766172c76f895f065a2d043ae87af06d6268c2f481530606224c0a6404d837e0d843ae896112ba1a540e580910ffa05d43698a75033a016c0cc84cf0d5e1164306816f15c62a92025c0370cc6)) (q (ReplayFast.packedGroup 6 0x100c0a1814901ed033e021889e805b0fa401687930e15028e46481df03cd01fe05180c3019e2c8a03ac07b00ea09da002c005020901e603f807881c3020c0b3847b00f609da063c9a114fd02560dc8a3316020b7458e4079810a09da036c1370806040a033ccc5160a361c0eb882f08a603c42bc403180621652031c333060e13646c381b8809701041ac404789a21b7a01dc80b161900de58a88d717350036298800c806b1d1c4e08b08800b0014586402b8c560252004c0091625002e45280ef018d002658680051612002c585885f0f66002437f82fb0b1a2c24586885f0f661d0429985f70f9e25740964009961a0014584800b1616204469d871f0f6613646cd8d4d1b8e0024586800516121d040154009849208dc071811b0bee2c146638cb1158e2d4409c81270322247441785b7006a23743a08bbd162a257c7598008806b254c588402b806e2c340028b0900162c2c2788249160a217c3d98a7911ba213c58b842b106600ac24a8a95053a066452c85f50346268c0218b0b161a1ecc58485f701c618fc42f895d099e025c37c803509d500de4a98b10806b292c2c7402b961a002c58587b3000a2c242fb80e312ba064a007c00f0601002e589895316263a7c5888b0d000a2c2401d8249198e2c1409c88dd0e82019c6e3895f1dbe2eec6588283001614040d987e7037e24fc01587711a763cc45348e67130226743ae8d9d006a091442b899911e603cc58f84a106d6394473e881b109a2ecc354813b119203fc3d780b51e861f2c2a78495035e0384076400b961a00145848d4d007609246638e9f12be2eec6588283006e049476f8b1103b22c1409c88dd0e82019c6e38b171e8a153c182804b1e6212540058d3b024e01e448e85b7008e2c340028b0904922eec6588b05162e3a7c4af8037024a2c4476f804b092a03640364047930226743ae824510ae21a44cf80e1094205640318e9f0926011c07f40639cce2ed40f381ec808f39445c4400b9d3e257c76f803b161a2eec6588037024a00145848d4d0492331c5ab83d700963cc458b83051e8a002c0ec8b5911ba1d040338dc7102229ac023842505c624745458063161a00145848249177632c45828125006e2c5c74f895f16223b7c025849501b201b2031c99d0eba215c4cf84a11d66066a025cb170a9e3d145868005161200ec0318249050635346638b57160a04e446e874100ce371c2008065120a039418489d51cce13dc54587590b7226044ce8d9d0096091442b878501e624742508eb310362c7c50a8bb50ce2061c3ce8ebd03ce038469d822713dd04965868005161200ec01b8249177632c41418edf12be3a7c5888d4d198e0764582813911ba371c5878e6509260b9c10d802b0b8634ec7988b171e8a1254093830500f224744d380ff1ca21aa201bcb0d000a2c2401d8249177632c41418d4d12be3a7c6638b57160a04e446e874100ce371c58a8f2f10da1004032890501ca0c247a289d51cce2a2c3ac8981133a1d746ce804b10ae1d9c4cc80f3123a12847598d63043e206c58f8037176a062469d83ff03cd03866ce8139161a00146a68dc707fe08e412582b080db0c4c0b6809b106607c2031c43500d900ee5868005161200ec1248b0480772c4c01d8953162100ee586800516121d045868063133a00ec3dc8538807700ec031899d02562c340028b09010e19ac0928b150a5e055c0d083b902de277407041578cd6133a095c03b0fca058458b403b961a0014584812b036e018c0fa8125162a10842688157161a0014584812b036e049458a815b049a00ea0adcb0d000a2c2409581f5161e234c4d781b7024a125458a8421152a018c4ce80d90a660c544198199099e068c2d882cc82af055c3dc84ce82af2c344ce80d9161e234c58489af116a0c044998a97036e06fc2998805062a20fc17988331582133c37d85850b02055c0b481a3059904ae58b877316dd049618b84ce80c72c4c03189531621018e5898eb312a604943f281c3162a021c0318f4303b605ca031c1251dbe070c7988b0d000a2c244338cc716ae371c42f8e9f1a9a012c48e8bc503ea32c41eb8b59139e04e46ce8191103616dc3f28e5103561ebc5d981b1162a09140c581f303b604ac33887cb0c560f840318edf03863cc458680051612219c6638b571b8e217c74f8d4d009624745e281f519620f5c5ac89cf027236740c8881b0b6e39440d587af162a2ecc09586710f9618ac1f081f303b62a1446e84d1084226bc45a81fd02f6256c69d84c502b62c5419e80410dbd056e0b1824f05d60634350879d1d7a069c1ff8ac5062605b404d82a506be07c2031ce670d52018c46e8cb11dbe04e458680051a9a2c246e38f551eae28e42558a3b095a091c43988c902b622941ff8d3b05f21dc4189816d01361d740f88407147d018e0b1824f05d60634350879d1d7a23240318e7b1a760694189816d050a1ada095cb0d000a2c245e281c303ea2c542108ec91d960c4c125885b01360a9409586c107ba28fa0e1cb0d000a2c243f381f2831715bc274866482e705cc1e882970386062a092c125162507f654b8b0d03fa19ac20b420191a626644d541fd961a1bc43b889db13dd05ee58a852f08421dcc445412583fa2c340028b0903e63acc42b8869161e2a5c1a8877911a626bc45a8301126624d40bd8f31162a) (ReplayFast.packedGroup 6 0x2c4458486a311663d1429a810501363b7c74f8d3b0c92041c097804f001221742c985e10cc621fc3b987e8809f013c05a8885016d01266e3824d00120414324809f0e6a277c5828cc7196204e41eb8052803f05a458880090a6a0414189809b0e72361c46e8edf1d3e039c00f806d052e2c4c5a081e51962168c0dc83071d66012446e8b4102d2002408280d90cc62c140388a650cd6237406484ce80e32c4439c82970a6a0c4c04d8b15001a05b436981b302b209da024c75d13461fa434a85fb12ca17840cc831f00ea055c6cd8b0100e201cc58a8f2f049a03dc13b8e5114ca371c0fc816f0b66247469d86490d1a28543d7807900923d144e580f3117101e6082844f031a214a03ac739001a1a12036c105007e067400f8169162214d4189809b11ba01b403c80d90cae198c3348101160a2ef40988075053901e6082803f0022007c0b48b11001214d4189809b0e7223743b98b130eba268c3f481450286148a03acb15155a05b41af8821162e2fac4768a850ffa2b2a036c19d0e92133c589401f81ce05a40828b1100da02ac0ce803f001204141898535013601d403c81670106156c165808104b2092c12688dd022211ac0778b0509ee007c10481ff14da21e449f838d162e0dc4589896f1612038c04b40ab962205a40368009020a026c29a8313010209640b38075010601e439c8195025a1d043a381cb16122bb412280ab02d200240828313162214d404d807500f2059c041855b05960204125824d0c2a18b458940ab962e13d4055412d8a6a237407784f701562a1449f886d161229b447683c1020902ae58b83710fdd025e42f8096803f002429a810501360c4c04188dd00f2059c08880750ab60b0c040824d003e23b434789df162e10d4237812d1346100c2028b1305121d7405589d50eb101b60828009013614d41898081049a059c04180790e72237400088e5007e0444184846b162a2c1429e874500da056c082831300ea01e40b380830ab60b241618a6d09aa21e449f8b23025a152c58b415b83fe23a417741118e8e1cd410440e782b6044407384cf1625056e0b48b11001214d4082831301361ce446e819d0cd61d2c14b81bb02aa1424589875d0fd2055c2fd4155820a05a458880090e72067414b874b0a6a23740ad810502d22c440048739033a0a5c3a5866b1b0e2374126824b11ca284c2fb824308d6371c6cd8e511a9e066c0d0886310aa331c0c082ff1466191c583868d02aa268c3ae8b1282ab05a45888535020a026c46e8edf1d3e0a1c05c835b0bc2066458a8f2f105e0ff45898eb310da2ecc3ae8a151e8a19c40bc89990f5e05520adc15b086a06920aac7cb043e05520ddc0810a26142409641118222268c46e81bb01b21d7458941bb8222268c0b48b11001214d4082831301361ce446e8b1316821d7433187190cd22c145de8b15001a1a640b685130a12145413b812d036605660ac83e683670c4c1ad835f032a09c40cc412d810601d434f893f038104460b48105162204441e88287162223741ad8b1514ca03242678b1282231e440d9810502d20024588809b0e721d14069803f025a1bd40888b1283672c142358749099e2c4a069cb110e720a5c069819482a33a7c0d38b89016a05443e581b282f705ec58b41b7820a148c0a287d4836709940aa41af835601a20d6c82f1b8d06ae0d58b1112a62c4a0d5ca1d02f9069652a8a65156905f60be81a5013614d43b980b881df03bc52b41a5934623743ae8b12834705f44d7895310fa1dcc58889a30a6a026c05c406982fa00240348b11162623744cd875c80d314d403441938bd21f2c0c7cebd0f3a00aa0c6c4911a9d05fe52a8adb14b905f60768b1282ef2c3c1c8880082d303b45894145828a19f407b40c38f22027a044c00504d20624061816d162a2d6c0da831f01521e4c044816914ca15bc1cf87df0bf62374471859082eb0c4c111891e82bb21dc447414989ce11dc2a58b3081a7096404480d3012614d405c8b1a818b05740c68149018a0d8c0ba411b8036046a016c02d07c900ee0bf817d007505260bb819281fb0c5434180fc81ff052407f40358e6a00d2087c10f161903960728b02825b0ce4581405f825a2c0a025c04b160500de01b810480a7017c029415f831e2c4a031c063037902c648b80b080a73534584845300a5055631585e902aa057c0c9c193049d06866a78b09000a2d2a0cdcd4f161200146c3821083270524175402b829200aa0c8c149035906360a481ee809305240244025829200920bbc14902ed02de0a480b6805305240144155829205520c5c149055906260a48818830f05244c9417b8292288a0b9c1490c2d05a60a487d082cb05240fd41638292149a0b0c1490a3d056e0a482de809b168c5b88b53009a06e40028d86806b1d0401a415990ee25320abc081138d05264af8b1282871d145a640b981720fa209dc7e50e8a280447281d2826f03e42cd40e9962a14c42108165037603a2096c13711ed00b6040802c80d3092c03440e9820a0c4c074412b90be090a004c009020901a615b831315d601a2093c313036a0f544d2410f8efe15cc0878790824b006400f802100d1046e00c87630d721702081c919043903ce56e855081df272434f40b981720a1a076c95f1631019e0028d87198a060432380670d45028e6c380a281cb)))) (q (q (ReplayFast.packedGroup 6 0xdc3f38b16806f002402b8b150096041400680a901d200dc4a98b1280af015c58889531625015e02b89531625015e586810500122c5402b8698810702cc6ce405780ae195c3318b05003e0364004825704b22c542108105013602a4298885b054a1c5c04181b280af2c4c05b824b1616095c1268b150a62007c3b980ab020a2f0404d8a2509fa11ac42f8b0500ae031446e875c818b101c34a87e906b60a743a280fc80af2c2458a8421020a002404d80a90a6205ac041870908ba015c47240b780122c54082869881572c5408280090d32093442840a9820a0c4a052ce51034e286c74f4097961a198c3e1878d12ba18a2014cedf01a200a204acd4f030234ec04a40539b0e04a402986a903ba079a04acb091a9e1a8c0c240898be20312040c553140100a63e58029005501c60e2844c80db14d4596406584ee2dec14040638496049202fcbb3024101365898eb30099012e00f8953162500c60328b0c804f025c58540258266052c291401181b2195c07d40058ee600144a98b12800b2c340da84f508660014189806d162206c404d8011004e2c445b78b0b161a198c012824d00f22c4a013cb050e8a04ec50087e500be1c5c0cf8259014a062c53880810a5609f401284c30ade12d40cc87df0cd602bc0d48ba100fe29ca012c00516de2c2c04d8b0d11ba0c4c589875d080e17ec3f48094802300145888b6f1616026c58688dd062600441c886c506da01c4012807102ce05bc362831f07222c441b6837100022dbc585809b03622c3446e806d14ca0c4c12682690062101c0258199004e14ec07b81eb1626010c0fb873b16aa15bc03c8b0500ba02a41e4831912c2244c48881cb11de1f1a018c09b161a018c18988e3120e039401888e3013606c458681b500da022418985470a96142458986cd0eba0e7c06c8141020102260b2856f096a164445582250fbe0fe4170855113aa1d643ae8b128063066435c80550b2a0c644f18b04804b0094295856f096a2c4c0558b11000a0c4c13e8167013606c40da80310332055c162808907d2035c36a40ab960a198c3ae84070bf60256025815680f30d24586404b81360c4c51f804b0a462c4a038c6c5063e0e44588836d06e200145b7809b03622c3446e806d14ca06d418981750fae09dc1268071059e2c2c27a806d00e621dc0cc860103060e3424283bb0c2a196423b87e708e21cfa038c3e90bf6100c4718605041212d4266822105120592031c43300da00140068a6500c606d402386bb1736143c0388b731621018e031801e80e32374067406d80da20a4589406d820a001458a8433001a1c7401bcb11006e007a031c95316250146125895301ea28ac588404f9792057a026c13f02a612a45e540499d3e3acc0a6403b8c8e06b201ac7930bf500b64d1802c805321cc57488ca804f2c4429a809b07d202e4406401f961a2c440b4810500120c4c00f8041013619b43b98535004e1d040268b1512920c24014874111ba1e5c5898b4101b6283c3ae40299616092c01440279b8e2c440b4810500120c4c00f8041013619b409a801d0a6a1ce46c388dd1dbe2c246a781a1006a04141898b110136007c020866d004e01145f18b12806b2c54798800d0d32211c0b68035049a2c2c6cd846b09fa39440248b05198e0bfc0998051008a2d641938095160e08a43468b2b0e8a03541ad8959104229b4066803a809b1a64423824d02562c2a01dc93f0d5200ea022c8dd0e42283c4cb4027962205a400f80271616237453280c9020a0c4c020809b0cda007400d8b130eba268c0db402794ca2c2411181050626010404d866d0ee614d446e824b0052295452e817f004e29740bf8b9d161d009e3a384f7161e2c141b482f705ea009a014c435139605ea00fc1691622002429a81050626026c6c388dd1dbe3a7c00f8b0b1b3a211c3fb824b06a60ef43d28817162a3cbc0b7830f1046299458681ab0192195c331866b0cd21d646588b05198e39445de88490f620f6c44c804d027216cc39a8b091a9e154408f84530476371c3518add13b211142db8bb31656054200fcb0d16261dcc0b48b11001214d40828029162a211c6cd88dd168232c42d180631b0e06e400f8b0f135e1a646e3816d1e62124c732809b1dbe394417f85c3009e29b453582b30c9217843548b01160e213401d86551756011447985391219013e24981690012041458886991b8e14d44238d9b11ba2d0465885a300c60bfc2e18d870372258476f81e91a9e01240a386a914662c1c426803b127e2a0c02740658e8204aa027c6a7039500ee74f8b171e8a0c1407f4029803e2c3c0b48b11001214d408283130136237453280c911661dcc0148b1312c2212426784f701be0674335874b0cb61d740d189a30d2a17ec06980a702ae1424070815480532c4c0b48b11003e2c3c4598b1711ba299406487731b8e002429a81871d6601940cd8d4f020a026c6c38edf1d3e2d046588029099e051c0ce866b14662c1c091875d087e1a540a68075131900a600f8b0f00ca066c0b480091b0e353c658814714663acc58486a3034222cc7a288dd14ca032476f81051d3e09341258b071b8e366c027809f0e6a0bf453183d7082a0c2454481d70eb200ec1008851108a2c4c25084a710ba00a2027cb0f00ca066c0b480091b0e353c658814714662c1c1258d9b1b8e) (q (ReplayFast.packedGroup 6 0xa2425a816280532c5c7a183890bd23acc0144047801a3cbc76f803f001e06840048d8703360754519800313b2099c58f8e671ca2213474f8135130601243d78b0f161a012c5208d9b020a0074584801901522c443518d3b162614d46a78cc5131606b446786a9119202d43e580211b8e21744528815000a0042021c68111f900165dd8004802300dc0068f2f0786018458b8f430321000e589801d004e00fc5888b0d0096003c5848db10e0a17840238105004a004405481b503620c4c02084cd0c06010c0138b0d003a17845898105004a00fc588809b0006271407880370b7a234c07b89a30d79010e58784ed171a22341e3807f01e900ee013807d161900465868009003a17840078b0901e2041401f8b11007606840cd83531b362ca41338047009a371c7598f4501361c1411c8037138a1d4c3d58b1315d2071474f800d1e5e353c6c38edf1ca21a3450a87af0bd2014c01b801d004e09ac44e8b0d0bc22c4c0828025007e2c4404d85bd1262234c33c89031346010c00880f70e6a1e32029cb0f1cce21344c180290d5207245dd8cb100ae019c33189b300890136026896116250136589895d006e2c340138881003a09ac58988ad15aa36cc3ac819706fa16ec0b8856d0fb61f643194047820a012c536800f003a1c14584803714ce02a201dc00f03360d4c6cd8b29123a371a010c4b1009500766e38b13007e2c44586801d0cc6041404d80208047009c58688610cc62bc41bf8996804300fc588853511ba1dcc3f4875c803b04140048d87001e066c6a78cc7030228cc48e88c5004600740f280370042208c01f8e9f001a3cbc76f803b1b36011c02689af00d639941cd843f00921ebc2f48e51001e353c6638009160a04e401f8037004200744118e9f161a00347978edf1d661c843388cb100ae1f2c029818e80d7003c5848b0500ba0134004804b007e2c4404d85350fca1ce414b87e912ba2584586804b001e2c240da84ed004e00fc5888535006e068c08c8bbb14ca072c3358759162e1f1c3c883db085602c4002874f0c421df429940598f3a029475e404d960a012c0078b09001200fc5888535161e13b43f28739052e02bc4f884bd098605ca023c03f16222c1429a804b001e2c247a18f4509ce011c7a2895d161a00dc5b38118808f2c3c02383930ee602ba023c03f001e00240258b05161e2c242738b11013614d439c81b1052e02e4057840313e206240658148807700fc588804b00763d0c3b98b6e807700fc5888b0d00962c14043800f006e00ec7338e65022625745b38118807700fc0048eb306a62c1400781391b0e066c6a78cc7030228cc48e88c5004600740f280370042208c07580271d3e00347978edf0b8628543d785e9007620bc04a811f07ea32c201dc03f1d66008c00e81e5006e008441180eb1d3e00347978edf176a19c43e5802b0f3a3af44648e510d51009e01f8e9f16222c340068f2f001e06840cd8d4f161200dc0048d871dbe36745a98b131d66011c7338027162e3d0c1c4810500b2007401180eb02fa079432b86631962015c5828cc7028e105401d81390c8e08fc4d38bb51ca2371c1338b1f009a19c402987af032501660078b0b008e2c3c0258a41020a0024585824b007e2c4429a8a3c804f2c2c589824b0a9e009a023c03f1622012c5858047162e1dcc5b74047961a2c4c01b895d12c2279201fc9531625007e042807b042d0036006803f015600245888531003e0f4414b88e5144e041201fc03f0209007e055801f09a200240b68421162214c40078b09020a026c189848100ea0d840ae8276801b00240b68531001a268c023844900b22684006405996060c4c30980f6808f011c00689a30156007c268842116220d7c44780bf13420f8c58140478156007c268816d001e2c240da860104160c4c082400d820a0024055801f001e2c240da8047001a05b45888b0d0fee2c2c268831315be120401b879f13c60fd458b8b0516d2106443e80d913e90036004816d01562c443fb8b0b0d32093400f84d1001e2c241898481013614c413b8739001a06d42108b0f09da0c84287851500de2c140578059017a01d403540ab92a62c4a047ceb3011d00ee6c38b0b1b3a0d4c01d405788722c0a007c00f161900c60048d870a06371c42e402781ea012a007cb1300ae02dc0558b11020a002439c8313009600dc007827d049a09642fb802701562c44004810501360c4c007806502de015c01b810b0002002408280ab16220c4c007805704fa09343ac8030804f280458789611741003e02b80e301562c4408280090e72012c0078b1300ae02dc3f2829700a20c4c05980d90cae19ac419895d004e065c3c882cf0df202b421b839106ad02b6004873900961f9414b85350276239405681890aaa11f2059cb1300ae02ec5898057016e02ac028810501ba237c5b5875d080e02ca05dc95d0c621e5a05bcb051366198c084895d12c202ea007cb130156015c0288105161e1c8c4b080b7161e234c4b089af13461d744ae866b0eb21e4401386f9100e0af4163800e816f078c059c00916221ce404d853506262c4c2378a3f007e0a5c06983e9017200040ab82cf049a17dc0134051820a002418980510095015e0558b1100962c2c02b877316dd02ae4a98b1280e3361c0d380711191023e0af808f0ce102a6300812680af) (ReplayFast.packedGroup 6 0x66c6a78cc7030228cc00189d904ce2c7c7338e9f105e2ed402487af004e2c4c00d8ad5161200dc008821d071e0064733803f1d3e3b7c0f388151ca22292010c03f16220024581809b003a012c00780211611008e581803f1622002404d800f162626bc00e800b16122c3c02584ed064e008c7a181770041008e01b801b071200347978edf007e003c0d080091b0e066c6a78b131366331c0c08a330006276413389af163e399c74f882f176a01243d786710f960d746588b03004e2c24015879d1d7a00640f34021836a1ce41898a6f0e8a1c5a00cc85d082a01446cd400b801e06840048d870336353c58989b3198e0604519800313b2099c4d78b1f1cce2c3c01f8e9f161a00347978b091dbe00641fe8a150f5e0084082800f16122c4c4d78b0f064e012c0bb804b001e2c2421987e5001500866e38021105e2c0c6588bb50ce21f2c008879d1d7a079c42e84151b3606bc19b814e804300141fa8026803700140018b13004e00fc74f800d1e5e003c0d0819b1a9e2c2401b80091b0e3b7c58b8f45020a3944010801907fa008c5828cc70302371c519882f05fe27643468bb300be1ebc01289af161e399c02e86a90036366c759808f0f960fd43158cb100ae018420a80a31d7a1e74044802b026e167a012ceb3161a009432b8cb10cd219ac002803711ba0e2c3b98037001a3cbc76f8003020a012c0078b090046371c4178e51007e3a7c01083fd03420bfc0048d870336353c663818114662764346805f0f5e2ecc33887cb1e8a18ac03088dd0032001453b8b1101362c5c29a8b6f1b36105442e80a51d7a1e74044802b0b3e22c42cd85bf110a03e439d89111ccd0096010803f1622002400280270a6a2c3475980250e6a09343c687730f2628d2012c00d1e5e3b7c0018105161a003c58480231b8e20bc728803f1d3e00841fe81a105fe00246c3819b1a9e331c0c08a3313b21a3402f87af176600647a280051626007401380370ce21f2c31580610076023403488dd0c661d7442288391962366c4318999082a087c42e80590055008e0028027004609340374023800a00840828b131366009c004803f162214d43b98023012e00d2010c03f16220024082809b161a0014589801d004e14d40108b050a4626cc0128023012e268c0368279028a07e2012c00500422c14013824d00dd008658b804b001e21ec002802707ea003c082804b16122c5c00e8199004a00fc588809b09ce2c4c0da8433147e085401087451346045c0bb89af10f900a64d08b13004e2c34391875d161e0dfc168401b8096003c58484e7007e006c5884025803a2c3408280d90cae198c5828025161a198c0078b05162e012c43d40258332008200dc50b0035008601f8b11062620ca00dcaf3140d002e01f8b11052e022a002c105009600740078b09003602a401f8b110012026c0d08d8703360754519800313b2099c728868d0016124c58989af1d3e00347978edf095e00a45d98b2b00921ebc0028b0d1626258401b895d0231001658b8f45000a39947598021161a012c0078b09036a00746638cc50cc6011453740218d52371c02788c90f9600dc0068f2f0c5601840048d87001e2c345898027007e01446cd8bbb1962273442e8105161239443518d3b1d3e353c76f80051cca26e47598815011200ac0e6842f0ea5006e00481050626003c0d08d8703360754519800313b2099c728868d0016124c5898b090d4634ec01f8b110a6a3a7c586800d1e5e353c01b8edf07fa04f40318d9b00522ecc02f87af003600640048105062600fc588809b162626bc00e80270a6a2c34663866310fa01e43b985fb049a055a00dc98b119e371c42e81a7016a1f2c5dd89611962257410789e5102a2c5c7a283c3011200142cf8e6504a9002e01b8a65001e06840048d8703360754519800313b2099c58f804b16122c4c01f8e9f001a3cbc76f8e51020a0c4c00d800b000a2c3a005c00b003a002401f8b110a6a092c51e400b9b3600a45d980490f5e01040068f2f1dbe00fc00781a10012361c0cd81d51466000c4ec8267163e3a7c69d8d9b00522ecc02487af1cce1aa45898b0d00962c243518d4f0016399c00180091b0e003c0cd81d5146627644268021004a1aa2010c03f16263a7c44b808e80171f2c0108011177612d4658800b161a2c4c013803f162214d433188610a6e1dcc121824d02c1002e5828cc7027200c40388dc700162052020c3d503ca2c34007803f00122c4c74f8d871dbe371c46e8b411962273442e81a7016a1f2c008879d1d663af2014c003004b20bc6e34005961a012c2158105162600fc5888535001e0014584401b80120414189803f16222c3402581b10e72026c73380031b0e003c0cd81d514662764728884d16122c3c27681a104ce2c7c0da8b13003a009c74f800d1e5e3b7c00c81350082088c02a888d004a02a44c1866d0ab209142668049079e0f1c3d780470fca0c946e38297105e1aa400d802900b6093412c89f10ae607841da87cd022e0c7c08080c7008500a601f8b11020a026c1898b0d008219b40078b0900aa012c2768b13004e00dc58b8ad5008a12dc081401b807e3a7c5888009020a1ce4586804b161e1f9414b800f161206d4276888d064a088c0138b13004a010402a8559078e133400d81b1001a3cbc01b8029004200fc58885350096))) (q (q (ReplayFast.packedGroup 5 0x366c1258189010609ea002c001161a003c0048d870cae198c6588b05198e04e408f40018ee600fc588800101360412000cb0d000a00045828b13004e148c01e8663136618bc4308521004e2c3443080090cc62894589801d007e2c4429a80910186043c5818115062a1d74036827d13460fa40a28073152500063b98001000a2c345898037004e006c4408009007e2c4429a809912c20df44ae86290eb204145a0875d0f1a268c2fd846f00e601940fc4001806e2c34002801b0f3e0002001c0270f31000601b8b0d000a009c00d88811626000400180070cd6133a003c00f161a012c584803f1622071c0e78297161e00dc002802700362204589800713e2239457d80a700320a1c4d187d4800f012c25f800f00962c2401f8b11038e073c262817280072c3c586804b000a002401f8b110a6a000c0098017020a027404040038002003c5848b0d00962c3c01b8005004e006c4408b13007e2c4429a800b0002000c00d803f162214d4025800f161200540cf825907a6024c0c48007006e2c340028027003622045898009007e2c4429a810512ba2dac3a287590c521e3401680a0800f2bec23a80068017143c57d8039048a02744ae87590c661dcc267837f033a1d740ca80a70d29001e00e803f162214d4025800d001e2c2457d803904660cdc1a0837b065e0d142ae8557018208b41f34001961e00740088199000e2c34025800f16120044587805d006e0014013801b110200fc58881d1003e045c086811d0abe279c0008759007e2c4400c809b006e2c340028027003622040058b12803f00740cc8b0d0096003c01b8005004e006c4408b13001200fc5888535013a25743848759062a00ea003c04b001e2c24004805d09da007c03b8703000a009c01f8b110a6a001c00287351619001e3cc8b0301360e14032824d062a001a00cc005004e0fd45814011802200fc0078b0d00962c2458881cf038e0a5c0e88b0f09da00dc0028027003622045898535013a29dc4ae8759097e23743ea84c5098e1e344d186950316046c4f44011801e2c24587805d009613b40088033005e006400283f5004d006601f8b111606026c01b8b0d000a009c00d8881162625743ac87350faa1e34441401185a6045c086803f006e2c340028027003622045898b11013a25743ac873500170fd43ea878d14fd000e00280271b8e0fd400180091b0e003c0cd8d4f162626cc6638181146627644d78e67007e3a7c4178bb51d663b7c0118ec91d9626444bb8011001e2c4c4d78eb300162c24587804b09da0c9c0bb8020802300443e5808f1ca21aa2008ccb1160600347978edf007e003c0d080091b0e) (ReplayFast.packedGroup 2 0x45898027161a012c0078d4f006e361c00589a11962051c3238d9b16de2c5c44084ce801704140008b13004e002401f8b110a6a2c34025800f1a9e2c246c3875d06fe234c04f8b0f160a331c27681390302047c3238cb11b36210c1258029054e0622003c001001200fc58885350096003c6c381d50c8e)) (q (ReplayFast.packedGroup 1 0x4586800f1a9e361c00380050e66000c01f8b110012026c01385350096092c0c4829104f5000e6cd8647028e32c40014005820a001401f8b110012) (ReplayFast.packedGroup 0 0x2c4c0768773020a00fc58880090136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008082000000000000000000000000000044010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008082000000000000000000000000000044010000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008082000000000000000000000000000044010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 86, 90, 205, 211, 219, 235, 250] 0x400080008082000000000000000000000000000044010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)

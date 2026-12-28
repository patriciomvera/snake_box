import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x144858)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1842e84d) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0xd20c414827) (leaf 0x116a2b)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10c16f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1f23dc74879)) (.fork (leaf 0x14227c4e899) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x16fed829e)) (leaf 0x1822fc5c841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x157ea854e)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c28821) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a62cc49883) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1e43b857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1161fb)) (.fork (leaf 0x15a29442825) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1ca33462885)) (.fork (leaf 0xde1ac3182b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc58871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x42004)) (.fork (leaf 0x16a2cc51893) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x15069928c)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfe1842f84f) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1a23346588d)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c629c528a3) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x20230450841)) (.fork (leaf 0xd219424829) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x164ec2298)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c49853)) (.fork (leaf 0xf21d434859) (leaf 0x123896))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f47687d)) (.fork (leaf 0x1762b45588b) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2bd)) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21bc3582f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3105209411821441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x7f07e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(start h 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x14be9028a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237468861)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023e45c879)) (.fork (leaf 0x1c23045089d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21c434867) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22844c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15eeb6294)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc216428821) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x158880)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1c43684d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14621441803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x60040)) (.fork (leaf 0x1722d4598a5) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 44 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 49 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x1546a128e)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10915f) (leaf 0x1c228430821))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d2394718c5)) (.fork (leaf 0x340580a012223044010) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1816fb2a8)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1ec3783f) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1161b1) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x14e86c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xea1a432863) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae2644b887) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b232462849)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18e25c47887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x2a04c02803)) (.fork (leaf 0x17e2dc59897) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14968b288)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1f43085d) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c237c688a1)) (.fork (leaf 0x1962ac4788b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23d474879)) (.fork (leaf 0x1422744c891) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x172ede2a0)) (leaf 0x2023045f8a1)) (.fork (leaf 0xde19c31847) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422644b889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c69897)) (.fork (leaf 0x102a03) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1da2b45288d) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14a864)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x16a2744a893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x122814))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e29c51887) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15787e)) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e234458871)) (.fork (leaf 0x1422744d895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5602c)) (.fork (leaf 0x10f1b3) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 55 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 62 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x152e9e28e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x15e27c4780f) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x120810))) (.fork (.fork (leaf 0x105145) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17def42a6)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc7386f)) (.fork (leaf 0x17627c4e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1e2304588ad) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x14d8ea)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c619431823) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a2ac4582b) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d2344648c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x11e22443883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14685c)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1c236450861)) (.fork (leaf 0x15a27446885) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844c821) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x152874)) (leaf 0x2023045c841)) (.fork (leaf 0xf21c434865) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c819) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622bc5388f) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x161ebc296)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610b816028020) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xf21dc3a869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e2b45582b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x2b5)) (leaf 0x1ce32463847)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d45a875)) (.fork (leaf 0x1ba2844e895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x1c23746689d)) (.fork (leaf 0x14a23444885) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x6604c)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x156ea6290)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2e851) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c4b893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x121812))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2b452885) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x15587a)) (leaf 0x1ca32462885)) (.fork (leaf 0xda1ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17627c4d81b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023e4788e1)) (.fork (leaf 0x16e2d459833) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x16ced229c)) (leaf 0x1171bf)) (.fork (leaf 0xda19431825) (leaf 0x1c23745089d))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b817) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0x124818))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b4558a5) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x12e05c09807) (leaf 0x1d232444849)) (.fork (leaf 0x10616f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13222442809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x9211404805)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 53 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 75] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x148689288)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xd20c414825) (leaf 0x1c237c6e861)) (.fork (leaf 0x15626c4788b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc36851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1822844f899) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1706d95b0)) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433863) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225c4a889) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x15aeae55a)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1c21842f821) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xced96242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ca2d452825) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x188f0a2ac)) (leaf 0x19a31442845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023c4688b1)) (.fork (leaf 0x10d19b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x4e01c)) (.fork (leaf 0x1762dc59893) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 54 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x14785e)) (leaf 0x1f23045c899)) (.fork (leaf 0x1be1fc3085f) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x13e2444780f) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1538f6)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434829) (leaf 0x119882))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c236464899)) (.fork (leaf 0x1fa1f43683d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1e22c4578ad) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x165ec4298)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619c32863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x13225c49887) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1f21e43a859) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762b45582b) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x63e)) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1c437867) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746685d)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(finish h)⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c237450861)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b434831) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1822844c891) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x176ee62a2)) (leaf 0x2023045c8a1)) (.fork (leaf 0xf21a433829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1b22644a819) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14b8e6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c21842c821) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234464851)) (.fork (leaf 0x105177) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1762bc568ab) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff182b0)) (leaf 0x1ae32463847)) (.fork (leaf 0x1da1c43684d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746a89d)) (.fork (leaf 0x10ea1b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xc3)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 63 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1488e0)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10c15f) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a626c4a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x181efc2a8)) (leaf 0x19a32462845)) (.fork (leaf 0xde1b435863) (leaf 0x11a804))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f4788c1)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x16bed029c)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xea1b432863) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1131ab) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19231444849)) (.fork (leaf 0x1de1c43782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x19226444887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x3205404805)) (.fork (leaf 0x17e2dc59837) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 53 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14585a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23746c861)) (.fork (leaf 0x15a23445885) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc28831) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c22844e899) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x173ee02a0)) (leaf 0x2023045f841)) (.fork (leaf 0xee19c31827) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1722644b889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x104a07) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x15deb4294)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217428821) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a2644a885) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ce2dc53887) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18c7112ae)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc216424819) (leaf 0x5b036)) (.fork (leaf 0x1141b3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 55 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 49 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x153ea028e)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d638c51863)) (.fork (leaf 0x16224447889) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3344684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc958b240))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x154878)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1d21c434829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a26c4981b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12681c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1e22c456831) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235469895)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762ac5182b) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d232463889)) (.fork (leaf 0xfe1c43784f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14e23c44887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1722dc53897) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14f69728c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe1842f857) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c234450861)) (.fork (leaf 0x19a2b446885) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1151cb)) (.fork (leaf 0xe21a428831) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x179eec2a4)) (leaf 0x1822c450841)) (.fork (leaf 0xf21a432849) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x14c868)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x380400610bc17028020) (leaf 0xf21d434865))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a25442815) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc34859) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f47a87d)) (.fork (leaf 0x15a2ac5188b) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x2b9)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1c43786b) (leaf 0x11c808))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18a25446885) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 57 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(start h 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1576a754c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc217c2c821) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a626c49883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1be33c6388f)) (.fork (leaf 0x10c175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1121fb)) (.fork (leaf 0x16a2b452825) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x184f022aa)) (leaf 0x19231442845)) (.fork (leaf 0xf61bc35863) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x114a27)) (.fork (leaf 0x17626c4581b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762d459893) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14f8ee)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea19431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x3a05406805)) (.fork (leaf 0x16e2cc4b837) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1448d8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21742681d) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x19623c45883) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc36869) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1706d929e)) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1a433863) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644b895) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1622b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15a6ad558)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1c21842f851) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1d239c718a7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1181fb)) (.fork (leaf 0x1ca2d452885) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1887092ac)) (leaf 0x1ca33462845)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a458871)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f636c698cb)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x4c018)) (.fork (leaf 0x1762dc598a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 48 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe1842f81f) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x153876)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf21c434849) (leaf 0x119802))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3605009912c25044018) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1822c4578ad) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1656c3298)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a464869)) (.fork (leaf 0x13e2644b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e43a869) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f46e87d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2bf)) (leaf 0x1ae31c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(start h 7 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x14c69128a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x2023846e861)) (.fork (leaf 0x15a24446885) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346584b)) (.fork (leaf 0xe21b434851) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1766e52a2)) (leaf 0x1822e458841)) (.fork (leaf 0xe21a433829) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a819) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3a83d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x14b866)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c21842c851) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13a2644a815) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2384688c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1111a7) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x158900)) (leaf 0x1ae32463887)) (.fork (leaf 0x1da1f43886d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x43)) (.fork (leaf 0x1722d459895) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 56 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1546a1540)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10aa13) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625c4a893) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1816fb5f4)) (leaf 0x19a32462885)) (.fork (leaf 0x1d21a424829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1762744d81b) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023f4788e1)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x14e8ec)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xd219431825) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225c43817) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1121ab) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1c43784f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3185309611021c41006) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10a20c02803)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(prev h 46 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 59 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x149e8c288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1842e81d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c237c50861)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc34831) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844e899) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1736df2a0)) (leaf 0x1822fc50841)) (.fork (leaf 0xde19c31827) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b22844c897) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10317b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14a8e4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1c21842e859) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a25449885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233464891)) (.fork (leaf 0x1ee1e43b837) (leaf 0x122894))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47d87d)) (.fork (leaf 0x16e29c51827) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1578fe)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744d88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x5a034)) (.fork (leaf 0x1111b3) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 55 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x15369f28e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1be1fc2f857) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e27c4780f) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ba3346288d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120890))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c62cc538a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1762744d893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c23644c859)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc708c1)) (.fork (leaf 0x1822c456831) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1686c929a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1d62b45582b) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2364648c7)) (.fork (leaf 0x1de1c437867) (leaf 0xbc571238))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1c237c6d85f)) (.fork (leaf 0x12e23c44887) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 58 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [99, 108, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1468dc)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1be1842f85b) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x20238468861)) (.fork (leaf 0x19a27446885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x1e21c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c230450821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1528f4)) (leaf 0x202304588a1)) (.fork (leaf 0xe21a432829) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfa1d43683d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x17e2c45788f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1626bd296)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a885) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1131d1)) (.fork (leaf 0xf21dc3a859) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762b4558a3) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x2b7)) (leaf 0x19231c43847)) (.fork (leaf 0x10616d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3846e89d)) (.fork (leaf 0x18a25444885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x73)) (.fork (leaf 0x1ea2d459895) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1576a7290)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2c851) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xe210418829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x10a175) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1558fa)) (leaf 0x1ca32462845)) (.fork (leaf 0xda1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x17626c4981b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762d4598a3) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f86e)) (leaf 0x118a2f)) (.fork (leaf 0xea19431845) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x16e25c49817) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x124898))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1622b45588d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10716f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226448889) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11221404805)) (.fork (leaf 0x1ee2dc59897) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1842e81d) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x19626c4788b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xe21bc36831) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c23045089f) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1508f0)) (leaf 0x1822fc58841)) (.fork (leaf 0xee1bc33863) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1da2c45688d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x15b6af55c)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xc21742c851) (leaf 0xc216428849))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c718c7)) (.fork (leaf 0x13a25449885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e2bc538a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x188f0a612)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfa1c43686b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023c458871)) (.fork (leaf 0x11519b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f636c6989b)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12781e))) (.fork (.fork (leaf 0xb215424819) (leaf 0x54028)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 61 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1478de)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ca38c51863)) (.fork (leaf 0x13e23c4380f) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc8589310))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x17d6f32a6)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1d21e438869) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23846c899)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1822c456891) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x14d86a)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac32863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10e1e9)) (.fork (leaf 0x16e2644b893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1f21e434859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3384f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3744e85d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 58 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x14d69328a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe1842f85b) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2364688a1)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346584b)) (.fork (leaf 0xe21b428831) (leaf 0xc458123c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c230450899) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1776e72a2)) (leaf 0x1822e450841)) (.fork (leaf 0xd219c24829) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622bc5588f) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1616bb296)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c218428821) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225442815) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234464851)) (.fork (leaf 0x106a0b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x2b3)) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43284d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x115183) (leaf 0x128820))) (.fork (.fork (leaf 0xf216424819) (leaf 0x64048)) (.fork (leaf 0x16a2cc52895) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 56 7 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1566a5290)) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2e859) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x181efc5f6)) (leaf 0x1aa32462885)) (.fork (leaf 0xf61b435863) (leaf 0x11a884))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023f4708c1)) (.fork (leaf 0x16e2d459893) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x16c6d129c)) (leaf 0x1101bf)) (.fork (leaf 0xda19431845) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b817) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc778df)) (.fork (leaf 0x1161ab) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d236464849)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x14227c4d88f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5209404805)) (.fork (leaf 0x16e2cc53897) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 47 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 59 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 53 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1458da)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c437851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023e46c879)) (.fork (leaf 0x1422744c821) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee05be)) (leaf 0x1822e4588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x10817b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15e6b5294)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c21842e851) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x18c711620)) (leaf 0x19e32463847)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x5d03a)) (.fork (leaf 0x1161b3) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 55 7 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 49 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 62 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x153ea053e)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10615f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1622844888f) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1548f8)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a424829) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1762744d88b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1ec3785f) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1696cb29a)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b887) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba354698c5)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x19231c44849)) (.fork (leaf 0xfe1c43782f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12e23c43883) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1201c02803)) (.fork (leaf 0x17e2dc598a7) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(prev h 46 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14fe9828c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1be1842f857) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x20238450861)) (.fork (leaf 0x15a2344280d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e21c428831) (leaf 0xc6585308))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1151a1) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x17a6ed2a4)) (leaf 0x20230458841)) (.fork (leaf 0xf21a432829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3345686d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1b235464899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x14c8e8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x19231444885))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e43b859) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2ac5182b) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x2bb)) (leaf 0x1ce35c63887)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c888))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1422744681d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x7c078)) (.fork (leaf 0x1ea2d452895) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(start h 5 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x157ea8290)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1c21842f859) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1e43b867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1141fb)) (.fork (leaf 0x1ca2b452885) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1857032aa)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023c4708c1)) (.fork (leaf 0x1762d459833) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x16f6d729e)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xca18c22825) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e25c43817) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x10a16f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1151df)) (.fork (leaf 0x15623c4688b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x9a11406805)) (.fork (leaf 0x17e2dc53897) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3fe6f680ff9ba603fe08380ff9b7e03fe6d280ff81fe041668781059a420416082810b9a62042e6a08d5482133764084cd79021330946bd41079bb2041e6d68107985e36ba082c0f3020b03dc082c0cb020b000c082cdd9020b3694082cda7020b364c082cd95020b361c082cd6f020b03fc082cd0f020b3484082cd31020b3504082cd51020b3524082cd4b020b055c082c6c9178903fe6ca80ff9b2603fe6ec80ff9a0e03fe68480ff82b203fe3658bc480270334009c0131ba903366e380cd819a3722009c01301ff03e407fc01701ff370c07fcdc501ff36b407fcdaf01ff03fc082cd53020b35cc082c075020b3694081cd93020730a46ca407580ea362a07fcdaf01ff36b407fcd4901ff307c6a5401781f2005e00b8d5881f303e407fc0031a8503e607c80ff819634ca07cc0f701f303e4691401381e6004a07bc0f301ef03dc68840f381e603fe07a8cfc81e703cc07fc0fd01ff03b407fcce701ff33a407fccdd01ff337c07fcccf01ff32ec07fccb501ff2fec65b4013802603fe07b80ff81f203fe00b80ff800603fe06580ff9b5603fe03a80ff9b1603fe6d480ff9b2a03fe6c980ff9a2203fe69180ff9a6603fe6a180ff9ab203fe6b980ff9aa603fe6aa80ff9a9203fe6a580ff9a8203fe69880ff9a4203fe68780ff9a0e03fe68480ff82ba03fe3678bc480eb005c03ac0f300eb03d403ac0f700eb03e403ac0cb00eb000c03ac02900eb01d407fc0ef01ff355c07fcce701ff35c407fccfd01ff363407fcd1101ff35b407fcd2301ff354c07fcd331a85005e00b80ff8006351200bc01701ff032c69a401781f2005e00b8d2481f303dc07cc0f91a2903de07b80ff81ea33fa07bc0f301ef03dc67640f381fa03ce0798cd081fb332407ec0c7199503be6bd80ef81de35e2009c01301fb000c07ec0cb01fb005c07ec0f901fb03d407ec0f701fb363c07ecd9101fb35e407ecd7b01fb00a407ecd7101fb01d407ecd5701fb351407ecd3501fb349407ecd1501fb33fc07ecceb01df3374077cc0519bd01d66bd80759af201d66a48075983a352a014cd7b005335e4014cd5f005330846b040138052004e07c8013802e004e00180138196004e07a801381e6004e6ba80139aee004e6af80139ac2004e03a801399fe004e68a80139a4a004e69a80139a8a004e6ab80139ab2004e6a480139a96004e6a180139a66004e69180139a22004e67e8013802603be66880ef99ce03be66e80ef99be03be08980ef8d0a2f0a009ccc90027004c665407581ee01d6079807599d601d6676807599be01d6668807580ea332a014c0ef0053000c014c0cb0053005c014c0f9005303d4014c0f7005303cc014c0ed0053356c014cd5d00533524014cd45005334d4014cd250053344c014cd150053341c014ccff005333ac014cced00533374014ccd3005300a407eccb5197503e607a80f981fa340207accf501eb032467b40ef800603be0778d46800734e4001c0031a7503be06580ef81de34da065cd290197032c69540ef802e03be0778d26802f040c00bc0fd002f345c00bcd19002f341c00bcd01002f33d400bc01719ed03be07780f58206346a077c0f501df03bc68240f581f203d607a8cf281f303fc07cc0f919b503fe08280ff81fe331a082d0e3020b4384659410381de040e07e8d0281df03d4077c0ef19e103d607c80f581ea336207cc0ff01f303e466240ffa1c203fe86f8cb081fb03bc07ec0f719dd03be07a80ef81de335a07ac0f901eb03d466140f9a1be03e686e8cae81ef03bc07bc0f319a903be07a80ef81de330207ad0dd01eb436c65640f381de03ce0768cbe81df436c077d0d9195503b686c80eda1ae32a2075d09701d72f6c848400b80163d42074c00b1e9d03960058f4c81c7002c7a540e19e92002e5e98f4480130024005cc5b0015037600480dd98b2002a003c009000f315c0054005800a001e629800681ab001406acc51000d034e00280d3989e001a068c00901a330cc0054003800a000e60c800680030004001cc130005033e00080cf9822000a066c001019b303c00140cb8002032e606800281930004064cc090005031e00080c79802000a062cbdd018b2f545f640c397b6030e5e98bea81832f54060cbdd17d102fe5e980bf97b62f9a05eca4d001502ee51f800a817328d400540b7945e002a05ac00b016b28ac00440b3801602ce51480088163002c058ca23001102be4e38006815b271400340ab9386001a054c9bb000d029e4dc800681432624003409d930e001a04bc983000d02564bf8006812725b4003409192d2001a047c007011f258c002408d800e02364af800481171cc400540898e5a002a043c7210015021631f8006810718ec00340818c72001a03fc637000d01de31a800680eb17ac001406d89860022034c4c10011019625f800880c712f4004405b8976002202cc4b90011015e25a800880ab1234004405389160022028c4890011013e2418008809b11e4004404b88ee0022024c4750011011e2398008808b11bc004404180120106235800a806f002401bc469001500d61d7800480670da40004031839a0022017c1cb001100b60e480088057071c0044027838a0022012c1bd0011008e0c3800080430304002401f8126000200cc08d0001005e045800080270154000401180a20002006c04d0001) (q (ReplayFast.packedGroup 6 0x2f3214dc005018109263dc824984922f3214cd0cb219908f6469823d919608f214bd0a3052f06448524295854e2f3a0f0c69f178507760f081dd83ba2f8a0facbcf03eb0b4c0fac249054d078e0f181f583ea030a149cd5f052719dc6b0404f8a4a013e0278520852312ac148ca6317ad0a3e5ec828f92660a3e6448930851b03d4082428b9ea60a2e4628f548513199c144c67501810a1e4998bd884f71a745e1427784f609da142c70b1789018e29280638a42018e0318285809e030a141cbd905070d5c141cbff06b9062e268818b89a6062e0c5878a8503105c140c41d017d09fe09f827f829202fa13ec1ed04fb077c061411f97a2047e08f827d834a09f6453827d903e2f0a13dc2d504f7216c5e7407d8d3601f603e827b8bfa2f5a13cc2cd04f30b7c13ccbd104ef218c5e64155932a05564cf80c082a305440aac155017d09d60f2827583d62f8a139c859114d09c61a98bd884df1bcc5e2426d965209b62c28be084d71a945e14269979a09a613382698f7e09a61248bce84cf09bc5e6426584762f1a130c7b304c31ee412fc2a5179d09765ec825d862e0d4a12dcbe104b72e9c12dcae504b721845ca425997b209661b98257861a0d4a12ac99904ab2634060425394c22c5205ac0b504a702c4129c4f104a7091c5f0425197c20946593825190b209465d08b94849f0cdc5eb424b978a092e378824b98d61bca123cab3048f2adc062424597920916310824595321e2a11fc7a91145082e5e3820b894a082a11ec7a3047b1e9c5f24239978208e630d82399166177a11bc3750a4108ce1058bc6846307fc294422f83a608be0ea81fe845b2f24116ca83045b1d8c3c64047978e011e1058047808e08b624980c284570f6c5eb42298f7e08a63d981f8807b2f0401ecbff007b00f45e0422795a2088e4f181cc843b08747fe4221843a3ffa06ec0dd20b508767fa821d81aa3fda06ed05301bb037482a420d841a2f1a0e1c76303850836089820d986a083210dc2c504372f3410dc2c504370af410dc2cd04372f3c10dc7b3101507460e890148433074480b4217a04a085e2129026840f41ec103c4f120f908161fe83a08407001c2404201978a080635a8201939e1bba0ffc4e503ff137406141fb8c9207ee32f80c083f309cc5e641558d6605560aa8bce83ef2f440fbc70b114507a63d5811283b714ac0edcc350a4907662bc81d98b0a076654c81d99762061a086cbb10219074680681d1800a403a0e7cadf1795073654c8b6a8397273c0e5c9df018107265e381c983a607260ef8112838f2f2c0e3cad1038b208c3f241c38eb603120e0cbcb03831ecc3f341bf963206fe64f8b14837b027c0dec09917c506ee5e381bb841206ee10581bb804a06de02980c2835f26740d7c9930181065e2518196835b2a6c0d6c4d517b1016e02d81ad80d214a20d1c1ad03471c3c5e241a18a5206866268522833327a406041978702148a0c1c0d70307060c3f041958eba06563b380c483272f440d9419195de06465738191979a06462a88be0831f12945e3418d880e0636200818d978a062e3108bd883131cec0c4c7330189061e5688b72830b15ec0c2cb3717c1060e39e8bc88303172c5f0417f878605fe1db80be80fb2f0c03ec06f00fb01f40bfcbc102ff195434d417d8b922f820bcc6550fc105de5e88177823e228a0bac1ab02eb06bc0b9c8a317a105c658d8171992e2c620b7d0d521c9033e0678fce82db033c7e6416b819e3f2a03ac0751d0905a603a8e8282cb01d4740416380ea39fa0b0c0751cf9057e03a8e7a8027004c70940ff81fe37ea0aec0ff1bf1055e07f8df6829f03fc6fa414d81fe37ca066c0cd1ba5051e0668dd0828b03346e74141819a373209ec0cd1b95005e00b8dc08277005c6df40df81be368a09cc0df1b4103de07b8d6a826b03dc6b440db81b6353a099c0db1a99000e0018d3e8263000c69e40cb819634ba097c0cb1a5903ce0798d1e820b0414686412d820a342a07ac0f519f504a607a8cf881fb03f4667412781fa3332076c0ed197904960768cba8247435c65341219782048601c812197de00ea08fc719023f069c5e1411d91522f42021c0431781046e3d9811b8f7e04661388bcc822b2f2c08ac2c5022b0af408acbcd022b2f3c08ac7b30fc9044e1098bc6822317d4088c6710223234c2f9410f904604365688b1482172f5c085c30d02170dcc19b40f989c603e627580c2819f3f0c067c0011f8901d673b8075819e39e200bc0df002f369c00bc01700e9037e07b80df81be042a00bc0df002f005c6b940f781b603de07b8d5081bf03dc06fc0f91aa9036e6a480db9a96035e06b80db978a036e32980db8cba036e5e180db81b62f0206bc0df01af035c086cbc1021b195c5e1410b9ade042e6c3810b9b12042e0148d6881ef03dc085c0031a8103de07b810b819634c207bc0f301ef03dc69040f3820a03ce0798d0e820b341c082cd09014b0294082cbc5020b188c5e440a5814a04165e081058c3e2f22009c0ff0027004c6fe40ff9bde03fe0688df08027004c07fc01701ff03e407fcdeb01ff376407fc10901ff03fc082cd8b020b35c4082cd73020b357c082cd61020b354c082cd49020b352c082c111020b1a0c5e140ff819a03fe00980ff81e603fe07b80ff819603fe07c80ff800603fe6f580ff8212) (ReplayFast.packedGroup 6 0x48e65b812282d332dc0b4416382c640ca174c1632059000e0018d6481db000c076421980060862163d0b5058d03ae84680ea81bb40fc06e41659fbe0592067cfc1019d0b9e7df80ce82db3ef40b642e59f7605b20b5cfb902d50b8e7db816a80173d0400540e99e7a03a2072cf3901c9038e79a80e281c33cc407041619e160582170cf0902c1057e782815e829b3c040a6413d9dfa04f2099cef902650b7e77082ec85bb3b7c17642db9dba0bba16ccedb05dd0b5e76c82f085a33b5c17842cf9daa0c02166ced306010b2e76783028197032c74f40759ce601d2098ce6f026104be735812e825b399c0964129859604a2093ce630251032e065812685973994065c0cb1c8d0afe72580cb819638ba14bce330197032c70c428d9c3a032e0658e028483032c703415d9bca05720abcde102ad053e120814e81e737740a740cb819603ca120c0cb1bbd051e6de8146844336ec0a341459b6e05120a0c2210281036e6d981408197032c06d42219b6a032e0658d9681ef032c6cd40ed81ee03b209ac13501d9032e0658d7c843b3604065c0cb1ac508660658d66819b033414641d186160a320b7d0d102dd073e869816e8247328c0914169994a048a075c29701d703ac0e740dd859a037616780dd81ba05a682382d082cb059416f416382c60b5a0b2c1650431058e0b181d082cb0594805416382c640220b2c1650441058e0b1821c82cb3f9c17041639fca0b620b0c2e705b5057e17482e2829b0bac172413d85f60be2099c2ff057d01d603a82dc826305a4179412f82ca0bd2096c163060904a60b08308824f0904093ce6102bd03ce6ed814c81b736c409e40038006036a065c0f30265000e065800281e7049c09840cb81e6032a093c12f024f3474093c12d024f33840944123824e048e0918cb884db09b4165435d879e0d7608b8bd680fb01f45e14047808e044a139c27317a1047e0d5811e840b034c102403d807a010a151c2a3179d0a7e14f8bce86b717145f0435990a22f3a1abc8a717a10d563c88bc886a71e345e4435191562f421a7c849179d0d363788bc4807f00fc5e0403b80762f02108c211178d083e1078bc6841308245e3434b909e2f3a1a4c80f17990d1e4068bcc868b20245e643438fce2f2a1a0c7e5179504463768bc4800300044a04009801229e2063c0c702210cfe2e38be0867b17345f0433b800e28ea183c30717a10ce63c98bc8866f1bbc5e243358dd62f12095c12b17850cce34d8bc286631f8c5e5432d8fc22f2a195c35717b10ca61ad8bd882f705ec5e243278d422f0a01cc03917810c964818bd6864723ec5eb418586f2148203dc07b030b17e45e140f184da03c60c28bce81cf039c078c0f1017d0c7e0698976810b1bac042c26f010b0244042c0a901090c765e3831d894a0822066c0cd19c90c2e0668ce284830904745430984823a32182c2411d1d0c0e7718ee886033b8c77542ff9e1a3c4217dcf0d1e250afe15f8f2085f30afc79142f584823a42179c2411d250bc67718eec85df3b8c77742ed9dc63bc2175cf0d1e290ba67868f1685cf3c3478c42e5857e3c92171c2bf1e4d0b6616c8ff085c30b647f942d785ae408216fc2d720450b461689050859f0b3c83242cd859a41ba16ec2411d290b6e15f8f28858f0b1c85f4017802e383a0e7c1cf21410a5e14b90aa8027004c71442a58f520a963d5852085431dac150c75f018904ee13f82a4824b01ac5e041179362045e1ea8bc2821306cc5e14085810a0302083cbe1020f15e45e74105979604163db82a081ff1aac07fc6b1018103f65e580fd8fd203f663f87e281eb1e2c5e440ef978603be34d80ef8d4a03be4cb80ef934203be04080c081db03b46c140138026005e07f8017802e03be07b80ef81b603be00180ef819603be07980ef820a03be07a80ef819a03be67180ef99be03be5e380ef81de03f65e080fd80e23372077c01701df03dc077c0db01df000c077c0cb01df03cc077c10501df03d4077c0cd01df338c077ccdf01df03bc07ecbc301fb17e466e40ef802e03be07b80ef81b603be00180ef819603be07980ef820a03be07a80ef819a03be67180ef99ba03be09a80ef822e357a00bc0ef002f037c00bc01701fb379c07ec1091b0503be00b80ef9bd203be0a380ef9bce03be0838dba81db03b4077c02901df04d46c240ed81de03b606680ed99c603b607a80ed820a03b607980ed819603b600180ed81b603b60148d64819b03f4066c0ed019b048c066cca5019b328c066c125019b32d4066cbf3196d005e0668017802e04ee09c813b9b2a04ee6c9813b82760b6e6d682db985236ba120cbc704833a1c120c2411d110afe16d82bf979e0afe16e82bf97a20afe78e82bf857e3c6a16dc2db05bf2f8416fcf1d05bf21c478d42dd9e3a0b7613b8f1a85b73c7416dc2791e350b667f482d981a63faa16bc2d705b32f1416cd01b05b3102c80c42d7a0360b5e4f3901885a34124168c00720950b3e82f82cf85224172166d067059b002483442c7a1720b1e85d82c7858e0b2e5988bce858f42ec163c26d2171073e84c81cf839e426a161c0c3058707fc161c4930a450b060ff81808577064415dcae502f90ae60f882b983ce2f8a15acf53056b22d47aa421384260ad610482b3893609f2154c82317850a9e13e8232854319143f2429d9016))) (q (q (ReplayFast.packedGroup 6 0xd0a09cc23b027107865e181e184f6078663781e0840f421c103c20701d50ece7b383b391aa3d921d8cbcd07631ecc1a443af860e30aa07dc66901f50c2e1368b6c85370c2c19b40fb8cf203ee14d80fa875b21541d6c859075b2f341d6c54317c10eae3108bc88753133c1d4c4990a410dfe291837f8a420dfe26781fe86eb06b42904069804e01a2182c4d103090b1e13c82c7858a0d5a0ebc06b00f906662528bc6829f06645e140cb83ae032e1bf80cb860a032e1ba80ca82830c140a0c1d7029d01d60eb8075860a0502009c01300e9000e182800282bb0c141634029860a00a2079c1d701e5037e06f815c857f0c1415f416386fe058a0e8c1d703a103761ba80dc85d30dfc17443a783ae38221d2c1d71c15005e00b8e268747102c1d1c40716d5020604083a3815203021d0c071178d0e7e327839f902a0d021cecbc5073b03fc1a6439b92920e6e4a6852085972f1c165c06f059506de1bc813880d301a40db439980d62f0a10dc2890437030410dcaed04350cee02e820e856322bc18f4139894a1482081c2b102070cec5e54013802e004e716801281bf0c1406fc0df020736bc081cdad0207040c09c43879f5a0e1e1c38fae86ff40041bfc35d20050dd68398375835a41c200bc01703af0dd40ebcbc103af2f1c0ebce0103af075c6ff437597920dd670083758e8237fa182c305178d04e615f8138861f0c3c1bac37f17ad0c561088315980e044a09ac375026b04d45ec42c19ea60b0618a8f5484af0194061413b82762f3a09ac0a304ad03b61608be0805303b4014c02902690e5e5e08397861a00e21cac4a307270e042904391979e0e460e1834a871f0da41a340b9963a02e66468b1a816f02dc05c438d8f7a0d021bec49f06f901de19a807780ee0cda123cbc5048f1864123c65b066903e683e80f9a0f603e612380f887173d9c1c5cc451ec90c6e7a9831b86363d521c4cd9507131acc6c943879f320e1e6248f9686ff3d4c1bfc8bd1ea90df624a80c2865f3d9c197c32f1ec90dee4f3837b93ca0dee5e2837b88062f621bbcbd106ef08ec18343298e722f0211bc4a9046d016602c832886df2a041b7ca9301890da63a7836886db020c1b6c09501810dae70b836b83c638521b4c74b01890d9e273836789be030a1b2c6b506cb1ab4060430f9ea60c3e1878f5486c72cb41b1ca7f16e508b611683618f760bd21afc7ab17910cee3278bc484b707fc12dc0f904b502e605c8b14861702b4147430997ae0c2630c83098c420c265e0830997b2042e037810a856709e45f042a19c8a0a861508e42832b18440cac19506a50a9e5fb82a783aa0a9a0f4c7ab03d307a4159c2b304110bf617e8172860b3374182c07119bd0c0e74b830384923a62180ce17060307bc70a42fb88420bee1b78460833319540ccc5f7066504064f7819881f7040407dc0fb017d091e068824684cf0e0417d414b9b2a052e0a58d9283f3099c0fcc05503f1095e12b8bd885f70e1417dc37905f72f6417dcbd705f717dc17dc8b306450bd652b82f594ba0312177cad505df2974177c8b1067504a681281298252409a05dcb15017702ec58d42ed939a0bb654c8b7484a726b4129412993f60bea07bc4a101ef125c06140cd978e033606180cd84fa033624b820e81970504065c0cd01970514065c15701973824065c0f7019703cc065ce3501970864065c12d01970bb4065c15d0197382c065ce23019738ec065c0170197004c065ce27019738f4065c07501973954065c13101970bbc065c0cb02533944094c12f02533aac094cea7025304a417acec105eb3af417aceb905eb0b8417ac2db05eb0b5c17ac28d05eb002c17ac15f05eb053417ac13d05eb0bc417ac0e905eb039417ac0e305eb3d8417acf5f05eb3d7417acf7705eb3dcc17acf6f05eb3e3c17acf8b05eb3e1c17ac2e705eb3e9c17acfa305e90ae64d080c083e316a40f8c5b104cd07760ee81f18572030a0f3c09f03cf07740f3c0c303cf07c40f3c1e703790bfe57082ff94ae2c5a17dc9f501810be65708b2085eb0b9417ac2e305eb3f6c17acfd905eb0bd417cc2e905f340ec06e410790aa041e4308106859f2f1c167c27d042101ee0378bc080e301c403dc07b17810b2e2548208852f3d647b541339eb23dc2070c13301c10a3675a82ce84833ad41654127824e3a72094c1291d4508767188e48843338c472741d19c0a386a079ce051c41036e06d80f28197032c094c129029f0a5c0a7c28d028309040a0c21901ef053c07bc0f702810336066821c8007074400142c783a20b1a06fc1d101bd0afe0e8821c81970744065412983a204a214bc1d1057d0a360e8829684830744146421983a209020a7c1d1029d05060e8814081ef074407b413583a20862076c1d10269037e07680de843b03b46ce421981da086209ac13504390b1e09a82c68007000c6cc42198432367a10ec21d1b3d0b1e0018d9e81ef000c07b4165858e4312075d08301d5037606e907882c705940b142f582ca40c2067cfab019d0b9e7d582e685e73df47c942f19ef63e4a16fcf7d1f29002e0058f6282c30b7c0b042e185be0b8216ec2dd05c10bbe7578ec484433ab476241479d5a3b1a03ace5b00e9004e0098e3e827304e40a340df81be0882176c1390441086610c8d7e8007000c6bf421d80060872175d0c92199) (ReplayFast.packedGroup 6 0x17e7c5805f9f4e017e172805f80be0b8e7ec82e385c60c0e7d183039f0e0c0e7b783039eba0c0e0718303827a0a36166828d851a0c0e7648303824e0c0e180830383a20872009c01700273974009401781be005e7168016856b0c0c5e5428b856a0a2e5eb828b861e0a2e1458bd8880b27dc00043ff8e760ffe56a832c86fb08241bec1c906f90fee0388208878326b41e040df81be0b066ec81a285170a2c160c2c117810e7e5e5839f8f660e7a1fcc7fb064d0fde5e583f78c9e0cb21c2c7b706810a1e103816482470e14091c37902472f64091c621050d0076091801d803a05a21dec6bf179d0e2e7bc838b9f1e0e2e7c8838b9efe0e2e1c58f7285630554158c2b1018105b60a4816d850205b605f816d8a8205f20b5cfa102d73e740b5c16d02d705ac1de43f5898e0fd626680c287cb2f141f2c9e307c90fc67e983f1870a3f421f3c39517ad016602c8270836b06d45e4424b978a092e19a824b87ce092a139cb7104e7323c5b9420386fa080e297820284572f44115cba104e5045e08b822a87df2edc5b543978f7a030210dc2c50437086c5e64109932e042203dc07b072d0b2e1658bd682e32f0c0b8c99702e30c9c0b8c0a102e10fb63108bc887d7137413e42b183960ac21f3c9df01fd0bbe54b82ee87570eac5ec43d5964a0bb217bcbc305ef0bdc1eac3e707ab19641eac0fb04f50e260d18389836605ca17ec38107110b560d182d586be0bf2159c82105670fa4159c2d505650c565e3831584fa0c52194cae506532e9c58d417982f22f2a0d3cbc7034f01bc0d342f797860bde4d6807c85ab0bdc16ac1a305ab208416acba705ab09cc16ac3e905ab2f3c16ac87305ab0b545e6423986f608e62038239831a08e62008239978a08e61ea823997b208e61cc8239978608e619482388733196c1ccc64f07330e645e043e983460fa617b835687cf17e41f3c5fd07cf2f041f3c06f17ad0f96310833487c72f1c1f1c23b0639005600a8be287c30d7c1f0c19904110e3e1c78bcc87bf06341efc40706690f767c083dd87163dfa1c8cbcf072302cc1c8cb2d07210d665e383598bee0d662fc835997ae069e25782088347069c0d1c1a317850d3e5e7834f83860d3e07f834f86b20d3e642834e874b2f0c1d2c997074b19d41934017802e38f206fc0df074906d639e8bca834f069c0dacbc5036b1c4c0dac1b517a1068e38c81a383462f420f3c09903cd06560ca8bc8854f0a9c5e34085810a2f1211cc06b04710f161e28be087ab0f545e2400f801e2f021c4c7a90711058e0b18bd0873f0e7c5e5437786ee2f421d7c3af17a10c5618a8bc680cf3e1c033cf8900cf019c7c043db90b209e211cc3a1047301e411cc23917ad055e5e6815790aa055a1e2c2d307890cf619f833d98720cf20abc7b302ad09564a3825584aa28821ecc61b06690ad618782b5856a2f621ebcbd707af1ef41ebc7bb07af06bc191c2f506450f5638583d58c9e0cd2113cbb1044d090e2908243854a090a1afc35f0487090c5e843d397a20f4e42a8356879f0a441e7ca6106e90f360c883cd84da0f365bd827997c209e613c817c87932f441e4c819079321841ab418786be061e11d8172814f061c053c0a716d50f1e54c83c7939a2daa1e2c54303010f0617a8b20876f2f2c1dbc9ad076f0d0c1dbc341076f1ccc1dbc189076f19141dbc659076f0bd41dbc3b701810d16148834583322c5201bc037068b126c1bf429789ba0a5e26481da80cf3dfc033c38b052d00ee5e6803b85120d1200ccbc10033048400cc039003300ec00cc067003300645f143bd9fb2017a1dcc4c9036d0dbe052835285f32a0417cc36f05f30bd417c43a782da0e9e02f83a79fb20e9e17183a782d60e9e1c38f9c87130d7c1c4c523068f12a45e342e9965a0ed2126cae3049b265c58d423f964a03020bcc73902f108de1b78237818a08de5918b7282c72eec11f410b82162f5a0abc34702af02841a44055963e015663f8b1680a70154029c053030105466ca81519b2605461c4815182a22f3a00dcbc10037048c00dc01b02d103760ab83a680bf3f6c02fc16300bf0ba406e400f80be003e007803e82732f0c0d94119953204665ec8119951a046654e8119978e046611d81198772046609c8119877a04665ac81199736046611b811983b60466290811997c204665eb81198522046624d811983fe0466068811986de04660d58119978a046608c824d877e09361e08b18823307fc08cc4dd0233064408ccaeb02332f3408cc2c5023309f408cc119049b06cc126cbcb049b09341e2cbc3078b193c0e343c183660f065e183c190462f2a1deca8d077b2a741decbc7077b08ec1deca99077b2f641dec237077b2f5c1dec3bd077f26b408443bd978e0ef654683bd84760ef61dc83bd953a0ef629083bd85220ef609c83bd97960ef608783bd83662f0a1dcca9907730de45ec431b97960c6e39c831b8cb60c6e1dc831b98fa0cb2187c31b061f0c3c5e040dda07603721b4ce1706d30da470a43bb8e7a0eee39c83bb824a08221dccbcb07731ce41dcc65b06610ca60358328876b2f2c1dac3b501890ede5748b2086ef0b141bb436197960d865688361821e0d86411836086073a5c181ce9906070c0c1dbc7bf179d0d861b08342844b3914112ce43044b1d94112c225179d0ed60c483b58f76)) (q (ReplayFast.packedGroup 6 0x2f34044c3ef011307bc044c3b701132c84044c3c101131f5c044ca5701132974044c089018f022c063c195018f0d4c063c0c7032f08f40cbcbe5032f249c0cbc9290809055e5e08157832e055e1ca815780ae055e0b38157978e055e0378157860606ea089c02d0225021e5e6808782ae021e0e080878f66021e043823f85160312019c033035500ee5cd823e80671964019c64500672f44019c03b00672ec4019cad100670cfc019c03306b70a441adc10f06b7265c1adc0c106b70f1c5e4433f97a20cfe5d8833f98e20cfe1af833f82e61c62019c03b00672b44019cbd100672ec4019c273006709b4019c033067f191419fc659067f31c419fc313067f195419fcbc1067f0fc419fc0a7067f030419fc24d067f265c19fcb1b067f028419fc1a3067f069419fc2b3067f095419fc27b067f2f1c19fc22f07f500ee568803b97a200ee01d8bb085172f34145c8550515017e001805f81b6017a165cd5f059719e46b041f383ce044a0bec0ed02fb14fc06140498092148a071c0e30829003602e800c820313b4080c3710a450126220835a807731c401dcbd100770b5401dc273007700ec024cb27009309b4024c033009331c4024c31300932f1c024c4a500932f44024c1a30093047c024c3d3009309dc024c82b00930eb4024cbcd00930954024c30f009305f4024c4dd009310f4024c441009315cc024c049059d00ee638803b97a200ee16a803b862600ee5e8803b979200ee5e3803b894a00ee32c803b8c8a00ee1e3803b818200ee5e7803b820200ee139803b84da00ee019803b98e200ee32a803b978200ee327803b81ae00ee165803b813e00ee04c803b834600ee0d2803b833600ee08f803b82b200ee0bd803b84ee00ee5e6803b84aa00ee144803b84c200ee276803b89de00ee117803b827e00ee0de803b822600ee0f9803b80762bb2165cbc705971294165cbc10597016c165c143059704dc165c1a305970694165c1a90597047c165c277059705ec165cbcd05970a24165c13f05970954165c4ed059713bc165c22f05972f8c006c113001b003402142558a460956220833e82f72f1c0bdc4a502f70f140bdc4ed02f709d41f7413f80de04fe038813f97ae04fe0aa827a820309cc080c03302032e1408f403397a200ce63880338cb200ce322803397c200ce5d08033883600ce0198ad080b730b40bd403397a200ce5f08033974200ce638803385aa00ce5f0803380b600ce0198101894a2f1a02dcbd100b72e8402dcbcd00b7218408f4033862600ce32280338cb200ce638803397a200ce5f08033974200ce1398033820200ce32a8033978200ce5918033964e00ce592803384aa00ce1d1803387ce00ce1368033979200ce5e38033979e00ce1f78033835200ce0cd803380b600ce0a48033828600ce09f803382fe00ce13a803386e200ce29180338066118202dcbcf00b70a8c02dc25f00b7016c165c24905970a9c165c3b705950126024852087df2f1c1f7c21107df2fdc10543e797c20f9e5e883e797420f9e63883e784ee0f9e1ab871884ab2a645e44101974204061398101964a04064eb81018e2e0406080825587de095612a83e7835a0f9a20dcad1047f093411fc23f04e5052e0a58d928833087409343f195322f22160c3550583209c1a142b5965e0ad64e68b6c85172f34145c28905172be414e422184e608864158342819b2f1c066cbc1019b01bc066c043019b00c406640678516019a06ec2c101b9032e16080cb8516032e1f880ca82830b040a04075858201d206dc2c101b504ce145813280170a2c0054127856a049a009c01304430ad41104417856a3a8220ac28b1eb9005e00b8e5481bf037c7124411802e395a207c2b51d49103615a8ea888170a2c7af440985163d821dec0df1c4505d60d5817597a205d63d4817485c73e2c171cf6f05c73e9c17143a783a60e9e0ea80c2829736540a5c14b07790e165e3838597820e16037838580860e16018838581860e1607b838580a6083a198c71902c50c4e0d5831386260cc65da833198e20cc65e483318f520cc60b9871882db2f840b6c13f02d90c4e5e881aa861f06d4187c331061f31c41a1430397820c0e189830383aa00e2178cbcb05e32b44178c81707090b961bc829685c73e1c0b5c3f102d50a361508bc882d73e8c1d34147979e051e09f825e82232f14088c6210221017e06f805f8026017e00b805f856a017e145805f87e2017e72a805f8262017e754805f9d82017e0a3805f85c2017e005805f9c5a017e712805f9c72017e728805f825e017e752805f9d7a017e16d805f82be017e074805f9ec2017e179805f81e6017e71a805f9c9a017e096805f9d42017e75c805f85ae017e0a6805f81ca017e7af805f9ef2017e7c7805f978e017e146805f827a017e071805f9eba017e7ba805f9f16017e7d3805f819e017e02f816b9ede05ae1c3816b9f0e05aa146c2b50519017e06f805f802e017e009805f87e2017e145805f856a017e110805f9caa017e098805f9d52017e760805f85c2017e005805f85e2017e716805f9c4a017e71c805f9ca2017e097805f9d4a017e75e805f85b6017e0af805f81d2017e7b0805f9eee017e7c7805f85ce017e5e3805f81e6017e71a805f9c9a017e096805f9d42017e75c805f85ae017e0a6805f81ca017e7af805f9ee6) (ReplayFast.packedGroup 6 0x1104024cb8b04f100c65e88031905a00c638c8356803f15e400fc407003f169c00fcbd1003f2ec400fc249003f007c018cbcd006300c4024c2b30093056412f4031898e00c62668031978e00c65e88031978200c638c8031879200c61ab8031856600c612a80318fe600c614a8031845e00c605c8031870a2f5a00fc579003f0b4c00fc1f5003f097c00fc01f006304dc018c1590063131c018c4cd00632f1c018cbd100632f04018c71900630d5c018c1a9006300c4024c22f00930e9c024c52300931534024c4410b9d00c65e3803184fa00c60808031978200c60668031841e00c65eb803180ba00c605c803197c600c60c88031971600c62778048804f0924013cbc1004f0394013cbcd004f0704013c031004f15e4013cbc7004f2f44013cbc1004f14bc013c59d004f2ec4013c02702271c640c340278a52009e1f7802783fe009e0138113852a0aca021cbc700872f04021c2890087044c021c13f03e500c65e0803181ca00c65e68031849200c62bc8031978e00c654c8031880e00c65e880318b4e00c62668031898e00c6096803184ee00c643080318fe200c61308031828e00c614a803182fa00c60b68031829200c60bf80318062010e0e98043843e010e102804386de010e18880438e32010e021815597ae05560d2815580e205564d6827a825b2f44096cbb1023d04865e8812186be048638c83508237016c08dc00d0237050c5f140e5849203962bc80e5953203965e880e581ca046e41d811b905a046e1b7811b8e32046e02d811b8456046e1a8811b826e046e0a1811b8352046e1af817a81cb0b4c072c54301cb15e4072c14701cb097c072c14901cb05fc072c57301cb2ec4072c53101cb02fc072c16d01cb035405ec3d5018100ee568803b800200ee157803b8b4200ee2cc803b8b4a00ee189803b97a200ee32a803b978200ee638803b807602f61a180bd836a02f639d80bd8e6602f604380bd81ca02f65d880bd823e02f616a80bd979e02f65d880bd872602f629080bd97ae02f605c80bd832202f61ed8440810f31c4043cbd1010f0d0c043c73b010f2f3c043c659010f1914043cbcd010f2154043c391010f0624043c087017b2cbc05ec34b017b1de405ec351017b1a0c05ec29d017b02f41d84087810e0302072cbd101cb150c072cbb101cb15cc072c2d501cb0f2c072cbd701cb0d74072cbc701cb150c072cbcf01cb0fbc072c52901cb1484072c20901cb0e6c072c1df01cb1374072c43b01cb01c4072c1ff01cb0f6c072c20301cb0e44072c321064500ee000803b855e00ee5e7803b8b4a00ee189803b98e200ee3eb803b8076032654c80c997a203265d880c9819203961af80e58726039629480e597ae039627880e5935a039608680e5817603961b080e5845a039652e80e59532039617480e58386039600480e5924e2dd201dc2af00772f3c01dca9900772f4401dcbb10077032401dc35f00750326160811c8077168401dc2af00772f3c01dc7b300772f3401dc543007715cc01dc5a500771484228400180022b42019c2870531001e072840a800300cc000c65500032f04000cc7100031964000c64500030004003c03b000f2f84003c0c9000f2f3c003c121000f2f24003ca99000f0ad4003c0c1000f086c003409784760eba003cbc9000f2f1c003c23b000f0ebc003c997000f2f3c003ca99000f0ad4003cbb1000f025c003c273000f0d8c003c0bb000f2c6c003c26d000f0ba4003c189000f0644003c00702370d0c08dc0ed0237077c08d4121978204860648121979e04865e88121976204861398121965e04860608121932e04865e881219762048605d8121979204865e88121976204861b181218e3204860c4812184420d5a064c03b01932f84064c2ab01932f44064cbc901932ec4064c71901930764064c09d01930f1c064c35701930d7c064c0c1019309dc064cbc70193265c064cb1b01930d14064c19101930284064c181019308bc063c209018f01ac09f40018356000663880018002031e1af809d97a202765d8809d8e3205ca04bcbcd012f025c04ec73b0381025e5e68097810e025e42a80978f660e42000cbd1000300045d8408986f20ea202fc2bf00bf051402fc0dd00bf0b2c02fc3b300bd00365e3800d801a2f02025c12d082d0006019800182ce000632c80018c8a00065e48001878e0006060800181ae000632a800186260006019800197a200066388001831e0006139800184da00060ab800197ae00065e3800182aa00060e68001978200060d18001834a00060d48001833600060bb8001823e00063d380018f46000613b8001811200065c280018202000612a800189ba0006272800189e200062778001845e000606380018226000602580018242000601c800197c600062fe8001827e000606480018cda000604b8001813a0006338800197ca00064a1800180020656491832482272f1c089cbc102270b3c089c0c302272f34089c289022704fc089c1130085031e5e380c79782031e5e880c784ee031e12a80c7845e031e0d180c7854a031e22080c784f2031e2a180c7979a031e14480c7827e0822044cbd101131e8c044c7a701132f1c044c65901131914044c0c101130554044cc710113063c044ca9901131954044cbc101132f84044c3c901132c8c044cb7b0113219c044cb7f0113)))) (q (q (ReplayFast.packedGroup 6 0x10e5e680438792010e5f080438202010e117804389ca010e0d280438336010a043c13517b1019e0c7830480bb2f4402ecba902e901266af804981f63582013cbd9004f0124013c32b004f149c013c271004f0194013c319004d01262648049899e009a023cbc7008f0724023c1e9008f011c024c1fd054d000600081aa801300241aa401f979e007e13f801e80771cec177402f826600be7c6802f80ce00be7d3802e803b00745e0403186be00c60188bc6805f033c0b5401f8276007e01782a2801331b419c4001800200265e8800998e20032000cbc900032f44000c00900032f84000cba1000331c4000c65900031914000c001003f2b4400fc24d017900065e88001801200065f0800197420006638800185aa0006004800197c2000600f80018626000632a80019782000663880018c9e000606b8001800200ee290803b870600ee1b8803b807601265e780498456068a01dcbd100772e8401dc03b00932f34024c3c9034500ee5e3803b87de00ee0f2803b83d600ee0cd803b84ea00ee0de803b8286016a000c00100772f4401dc00900772f8401dcba10077195401dcbc10077133401dc4c70077009c01dcbcd00770f240d1401f8626007e000801f97a2007e004801f97c2007e5d0801f98e2007e32c801f8c8a007e157801f8b4a007e5e7801f9792007e115801f90b2007e348801f823a007e1af801f8726007e294801f97ae007e5f0801f964e007e5d0801f95a2007e176801f8182007e571801f84a2007e590801f816a007e559801f94ba0ed2004c009003f2f4400fcc71001b0a44006c18f001b0434006c9ad001b0d1c5eb4009979200265e8800998e200265e3800997620026089800997a2002632a800997820026004800d803e0036568800d861e00365d8800d801a00ee000803b862600ee638803b8cb200ee322803b807601261c980498a4201265eb804981720126024805d978e01765e8805d81e2017638c805d85da0176060805d8142031a01dcbd100772f1c01dcad100770c3c01dcbb100772f3c01dc4cd0077131c01dc1a300770f4c01dcbcd007709f4108401f97a2007e638801f803e00ee16a803b97a22ec200fc00d003f2f3c00fcbc7003f002400fc001003f0c4c00fc655003f2f0400fcc71003f00ec00fc529003f148400fc4dd003f08bc00fc01f00bb2f4402ec71900bb0f4c02ec35700bb114402ecbcd00bb0eb402ec2cf00bb14bc2b9403b979e00ee5e3803b800200ee5e8803b8caa00ee5e0803b98e200ee266803b898e00ee013803b979a00ee42a803b807601761e9805d8d0601761a4805d83c60fba01dc65500772f0401dc0010077133401dc4c70077009c01dcb5d010d009e15382ce803f2f445d8400d98e20036006801f97a2007e5d882d4801b0004006c579001b0024006c03b001b0c4c006cbd1001b1954006cbc1001b31c4006c64f001b035c006c00d003f2b4400fcbb1003f007c013c393004f1484013cbd7004f02e4024401f978e007e187801f8202007e2bc801f97a2007e266801f898e007e00f8027813e009e04c80278336009e1598027823e009e0f38027841e009e037802780ba009e5eb802797c6009e05c802789de009e5c58254803f131c00fc4cd003f040400fc579003f2f1c00fc05b003f04dc00fc143003f06a400fc1dd003f083c00fc06f003f017400fcbd7003f2f8c00fc0b9003f13bc00fc0490a450036189800d80020036004800d807600365e8800d8caa0036638800d8c9e003606b800d803e00360da800d804e0036266800d898e003600680c9859e03265d880c9979a03261e981a2804f0404013c579004f2f1c013c407004f2f04013c5a7004f14a4013c521004f14bc013c4dd004f13bc013c383004f009c064c19b0193079c064c33b0379009e02d8027826e046a006c0d7001b1954006c64f001b31c4006c313001b0004006c03b001b0024006c01f001b06d4006c579001b2f44006c4cd001b131c006c2cf001b2f34006cbb1001b0034013c1a3004f0acc013c159004f0f24013c25f004f0a8c013c02f02f90036080800d8af200365e8800d8e32003602d800d801a009e1e48027826e009e0a180278352009e159802797c6009e2778254803f0d0c56840098fb600263eb80098076002654c800980020026189800997a2002632a80099782002663880098c9e002632c80098c8a002606b8009803e00265e780098f6600263df8009819a002601380098192002654c8009819a00262cb8008806301bc018c2fd006308bc104400997a2002654c80098f6600265d88009979a00265e380098e320026115800986ae0026163800984aa00264158009904e00262788009845e00265ba800985da00261a9800987f60026104800992560026493800992520026037800980120f5a013cbcd004f009c018c52f0063167401840cd86be0336160812080632f1c018c3ef00630fac2944027978e009e5e680278a86009e20380279762009e2b980278226009e1ae80278786009e1e5802787a2009e1f7802797ae009e0ef802783da009e1fa80278b4e009e29480278aea009e38c8027845e009e0f8802785ee0df200fcbc7003f2f4400fc579003f009c00fcbb1003f00c400fc113003f007c066c59d019b0e4c066c521019b2f5c066c0b900930644024cbd100931c64024c3570093) (q (ReplayFast.packedGroup 6 0x3ae4006c2cd001b04f4006c0e3001b3dd4006c017001b3b04006c2d9001b057c006c05b001b004c006c2e1001b002c006cf79001b0b7c006c05d001b0144006c061001b00bc006c15100190206368808184d6020619980818122020604a8080819f033c14140eb978a03ae4f183d881d32f24074c3e517b103960c28bd881bf02bc19b406d97b201b6264806d80da0a0a06ec1b101bb06745f140db86d2036e5e680db86022f1a06ac2e504f901767bc805c819f013c067c2570a4903360cc8572801300245e44027978e009e2528027804e2f0a04fc3bb178d015e5e6805781ce015e1348342809b1484026c523009b013402b40879796021e043809f8522027e5e3809f894a027e254809f97ae027e568809f9042027e5d8809f962a027e4d6809f9786069203ec3f9163501be5e1806f80fa01be037809e810f2ec4043c087034902765e3809d836a027639c809d824a0c72043c1ab010f2f2c043cbc3010f0004043c81f010f0334043cbc9010f2f1c043c179010f2f04043c32d010f06d4043c087013b01bc04ec2d50411021e5e580879786021e0008087819a021e5e380879786021e40f8087865a021e5eb8087836a021e0678087810e0272067cbc3019f26b4067cbc3019f0ccc38c40cd97962b42064cbc301930c9c064cc6904d5028605080c981060302063caed018f1edc06040bd818202f632882b0806700cc0b7409f935a2f5a04ecbd1013b209404e40319c8a00c67218031844a00c2019c03317c1015e02b81ba80bf0d9c02fcbe300bf13a402f4017802e027a05bc411013d02d606f8e3881530ef471c40a381b603ca04fc13108190266097840e812f025c5e8408b87fe2f2a043c35f07f501ee19e8be080cf09dc1f4406197ae01867c08061865e0b8a02fc4e1018501767c7805d87163e0202dc0e9081101461738051819e01461c38fa480932f2c024c739008f2b44196400d80060032021c14501b900c610f80c2804f01ac013c3ef004f098c0954023978e008e030802383d608ca00fcbc7003f01ac023401984920d0a006c0db001b0384006c1d1001b10641204001835600066388001801a00065f080018002006602e8bc88003000400ccbd90033195400cc6450033196400cc64f003331c400cc0270033003400ccbe100332f4400ccba70033073c00cc2eb0033006400fc413003f2f0400fc4d1003f021c00fcbd7003f26b400fc2d5003f0c1400fc291021900665e88019974e00660948019a15a00665e0801997b2006605180199f5e0066860801995a200660b28019849a00660608019964a0066053801996e200660d6801986f600664e480198152006681a801980be00665eb80199efe00661298019935a006617f8019a10e006658a80198652006605b8019978e0066716801986f200661488019979a006612e801984e2006614180198602006602480198632006607c801981d600666ca8019979200664d68019835a0066568801997a200665d380199e5600666d780198e32006604e801985f200661508019845600660c380198f0a006606880199dea006629380199cba006603280199d6200661a18019834a00660618019811600666bc801980a200660b480199eca032a006c027001b1954006cbc1001b0004006cbd9001b31c4006c099001b068c006c173001b0d7c006c00d0033104c00cc0670033134400cc08700332b4400ccbd7003326b400ccb1500330a44182400d83460036638800d801a00660b18bc8801b009c006c099001b31c4006c0d7001b193c006c001001b1954006c00d0033196400cc64500332b4400ccbd900332f0400cc0a300332f4400cc1a3003305cc00cc35f00330d5c00cc2770033016c00cc3790033008c00ccbc700330b9400cc03700330b0c00cc1d3003301ec00ccbd7003326b400cc10f00330d1400cc3cf003300c400cc1010033148c00cc0a700332dcc00cc4ef0033030400cc26d0033006400fc0d5003f0c5c00f400d801a010e638804380862f2202fcbd900bf028c02fc40304b1003604c800d804e0036000800d8c9e003632a800d98e2003632c800d8c8a003606b800d97a200365ec800d9b5e003616a800d80be0036006830480bf069402fcd7900bf056c02fcd9300bf2f4402fc2d500bf047c02fcad100bf2f6402fc37900bf085c02fc1cf00bf3cac02fd0ad00bf2f0402fc0a300bf430402fcbc700bf0b9402fc03700bf0b0c02fc1d300bf01ec02fcbd700bf3dfc02fc9ad00bf02e402fc10f00bf02ec02fcb8b00bf00c402fca5d00bf0f3c02fc29900bf3bd402fc0a700bf2dcc02fc16500bf397402fc28d00bf030402fc3cd00bf081c02fceb100bf111402fd03500bd00c6148803195a200c65ec803186f200c65e88031978e00c65e480318e3200c604e8031830e00c61bf803186ea00c6018809f81a2027e5b9809f97ae027e59682f481332f445d8406782c62f22013cc71004f009c033c1ab00cf068c033c1631791009e32a80278002009e63880278cb2009e322802781ae009e0d5802797b2009e5e880279762009e04c802780ce009e0138bc681332f4416a402797a2009e5d8802795a2009a021c33117a1009e252802797a2009e5e0802797b2009e05180278806009e1bc8027813a009e38c802786be009e1ba8027804e010e1dc80438112010e2918043814e) (ReplayFast.packedGroup 6 0x2f2a002c0e90009004600b801180a60e9a002cbd7000b268c002cbcb000b021c002cbd7000b01b4002c993000b0044002c005004301fc010c1af0043035c010c1a300432f1c010c7a900430d7c010cbc500430244010c65b00430e64010c03500430084015c37b0057273c01540358c4200d60c6802a8043068c010c337004301b4010c0d700432f5c010c99300430044010c00500431f6c010c07f004306bc010c1a300430244010cbc700432f14010c65b00430e64010c093004303fc010c365004302bc010cbcf00430924010402d979e00b6119802d8a5200b6034802d837600b62be829e80572f04015cbc700572f64015c37900570c14015c1db0057013c015c2830057126c015c06500570e9c0614021978200863d48021978e00861af802197620086176802180ce00865ec802186f20086182802188020086027802189360086061802183a6018a008c1a30023021c008cbb100232b44008cbc5002307ec008c0a700232744008c7870023037c5b8400593260016049800581ae001603c80058092001608b8005834600165e380058f5200161af8005800a00461bd8011880e004611c8011831a00461fe801187e600462008011848e004603b8011866e00465e2801182560046073801197b200465e08011835e004607f801186ca00460578011815a00462268011979a004601d8011812200461478011809a00460ed80119506004624d801184b60046068801183a600460628011841a0046575801180d200461c780118056004613b8011820e0a7a002c993000b01e4002c049000b045c002c1a3000b1ea4002c00500232b441a1400581ae00165e3800586be00160da80058f0600163c2800598ce001604f80059782001624d800580d600160958005841a00160d88005833a00160d28005802200165e280058c9200160fd8005800a00860488021818600860e58021866e00860568021851e00860918021807a0086016802180c200860ed8021804200d601a803980be00e605f8039813600e2061cbc101872f64061c379018700b40674091978a02460d680918122030e26880c397b2030e4e7829a80db2f5c036c1a300db264c036cbcb00db021c036c06d01871e0c061c08501872b441a0406d979601b6568832c80c72f64031c0c300c701b4031c4c900c7018c14f40eb979603ae04e832c80f301e4075cbd7135901e63d48079870201e65e38079809201e603c80eb895203ae1af804c81d31ea4074c38101d32f1c074c4a901d30124074c07901d30d7c0264081978a02065e18081978e02061ae8081935a02065eb8081895202060268081861202060388081866a0206137808193a203ba024c35f00932f1c024c1a30093021c024cbc300932094024c0e9009303ac024cbcb00932f14024cbb100930124040cad101032f04040c07b010301bc040c78301030824040c335010309bc040c4a901030d14040c08101e331a45eb40eb979603ae0da80eb95a20cb2074cbc301d3021c074cbc501d3193c5e5402d807a00b6016820c806f0a5c01bc03705850136026820881b32f0c06cc0870509035632d8048812f18645e440959b2a02561b28d9280730c5c01cc0d9007100265d88008812313441d54009979a00265e88009858a002604b8009978a002664e8009836600265e18009801202460da807b979601ee41183f680132f44004cbcd00130b14004cbad001308ec004c091001306cc004cbc30013068c004c09700132f14004c00900f72f0403dc64d00f703ac03dcbd900f70de403dc03700f70354108400997a200265e68009858a00265d68009847600260488009801201ee0d9807b993a01ee5cd807b834601ee04b807b978a01ee04a807b835a01ee03d80e98a0a03a65e580e9978603a65e280e98c9e03a641180e980de03a610a80e983be03a61bf80e880f7148c03dc1a100f7110403dcbd900f701ec078c9e3061502565e88095858a025611d8095812e02565e280958a52025626e8095979602560d98095978602560d180958c9e0252004cbcd00132f44004c2c500132eb4004c23b00130ddc004c0910013025c004c01700130ab4004cbcf00132f24004cbcb0013068c004c23b00132f14004c305001306cc004cbd900132f0c004c6210013040c004c82300130cd4004c26f0013092c004c08100130424004c07100130c9c004c67900130824004cbcb0013208c004cbc900132f34004c1b5001303f4004c32d00131efc004c837001308a4004cb07001307e4004c00901e3077c078c3f501e30e9c078c24301e3099c5e0409597860256411809580de0256153820881232ec4048cbd1012308ec048cbcd01232ec4048cbd101230b14048c3af01232f14048c09501232f64048cbad01230b94048c49b012312a4048c49301232f5c048c0c301232f2c048c3bf012306cc048cbc30123068c048c8230123053c048c09101e307245e04095976202565e88095847602565e68095976202565e88095858a02561d78095834602560d98095979602565e18095978a0256327809587ca2f22048cbc301230e84048c3330123193c5e5406188c2308a028cd9500a3364c028c6b501dd005e26e8017898e14a2006c15d001b010c006c0b5001b3944006c099001b3af4006c2d1001b0534006c007001b387c006ce35001b3934006c04b001b))) (q (q (ReplayFast.packedGroup 6 0xee411803a80ff00145e84075979601d6000807480f72f0c03dcbcb00f7000403acbcb00eb1ecc0e3402f805e2f2a01cc0070073017400b402f8e7200be041832c800b2f1c002401780ea005e72e80179792005e10c80178096005e75c8017859a005e09e801781c6005e7ba8017805e005e07080178482005e0938017843a005e053801780720a82002cbc9000b005c002c00500f701ec03fcbb1071101ee4108bca80f3042c5e040199792006604b8019803201e65468079831e01fa00ccbcb00332b4400ccbc90033025c00ccbcb0033208400cc0790033006403dc32d00f7027406c407980f201ee5da807b979201ee002807b812e01ee5e5807b800201ee5e1807b813a01ee04f807b814201ee5ec807b836e2f1a03ccbc900f3001403cc09700f32f2c03cc82100f301e403dcbc300f7027403dc32d00f703d403dc08700f701ec0d9401997960066410801980322f1a04bcbcb012f208404bcbb105a90206570808195c6031203dcbd100f700140b94071812e01c201ac03500e101be037808080e701ec038405180a201c2006c071001b01cc0064095812a01c2051c0730145010e039804281af088c03840d5873e01c2068c06f07c9033e0918070817b02f403840cd80de0442065c3ed00e103261cc8070818b0d3c03840c383c201c205fc31b00e102ce0a88070816301bc1ce40ad80e6032a053c073028101d60398074810b01bc04240a1831601c204fc24500e1026e037834c81271884038409193c201c2044c9d100e1021e36b80708107196c038407f835a01fe54c80e480f301c403cc82500f31c2c03ccbc700f300645e44077978601de5e58077800201de03e805280e701bc6d64071978a01be043806f97a206aa036c815020901a672e809880cf0ee4033c08900cf1294167406595a22f2a031c19100c7150c58b406197a2018615e830680bf016406040498092017e1b6826a80b30e345e540579c5a38d2029cbcb00a700040e24025951a00965d68025804a2daa027c235009f0b24183404d9786013601182b8808f011c5e5402d978e00b6038802c8093068c024c1b3066501161bd83de80772f2c01dc001065900e605880398166036a01ac0d51795009e0468026805b084c5e3402b80d601ba013c08f004d00965e58025805600964f1802597b200964f0802593a200961bd8025835600965d68025834600960d9802597860096411802580020096012802d838e00b60da802d806a00b65eb802d86e600b60168039821200e601d80c0805b0c9c016c039005b020c016403d97ae00f65ec803d861a00f6085803d80b203da01dc35d00772f5c01dcbc30077000401dc82300772f6401dc0250077071c01dc2f1007706d401dc0850077020c01dcbcd0077029401dc26b0077176401dcbc100770c3401dc259007701cc01dc0590077093c01dc045062900e65e18039866600e61ac8039834e2f0201ac1a3006b298401ac3bf006b032401ac0a1164100b60b880c080572f140d540278296009e04a8bc48003193c0004025979600961fb8025865a00060008bc480472f0c011c81d0749006600c80238366005a00fc1b5042500660028019976205ca00bc087002f2f1400bcbc3002f005c00cc64f1795005e00b8019836a00665e18019904a0066196801995a22f2a00bcbc3002f021c00bcbc5002f005c00cc64f1795005e5e18017904a005e0438017978a005e38580179762005e0c38017800a005e0fb8017802e006600c801f8666007e038801f8022007e1f18b148033021c00ccbc500332f0c00cc70b0033209400cc01700330d7400cc997003326b400ccbd7003312a400cc309003302141a0401795a22f2a008c07100230a441044005976200160028011810e2f12002cbcb000b2084002c00500232f0406a4005979600160248005978e00163d4800586be00160358005800a00462528011809a00461bc801197b20046008801795a2088a008cbc700230124008c06b00230014008c3e100230d7c008cbcb00231ea4008c20b00231294008c8210023068c008c0170023131c008c01f00232f34008c01100330d5c0d940178092005e5e580179042005e0d18017802e00661ab81b2802f2f1c00bc049002f01ac00bc3e1002f074c00bc7a9002f0d7c00bc4a5002f075400bc231002f2f8400bc529002f06ec00bc4e1002f013400bc371002f2f2c00bc09d002f0f4400bc821002f09dc00bc861002f216400bcbcd002f2f3c00bc023002f2b4400bc0eb002f060c00bc019002f193c00bc027002f00b400bc0dd002f033400bc153002f14c402b4005809200165e3800580d600165e580059042001600280178346005e3d4801786be005e0158017813e005e02680178466005e104801786f2005e012801783aa005e5ec80178c42005e1138017806a005e5e6801783da005e00f801787ea005e00b803997c200e65688039963600e65718039807200ee043803b90b200ee5e7803b84ee00ee5e5803b904200ee196803b803200ee0fd803b840200b201cc357036500d61af80358f5200d60248035978e00d60358035809a00d61bc803597b200d61138035841200d61198035904200d60d18035802200d61ab81b2802309dc008c8610023041c008c01117c100ae5e5802b904200ae002802b85220432010c1c91799001600280219042) (ReplayFast.packedGroup 6 0x2f24001c03300072f0c001c00100070344001cbd900070de4001c1a300072f24001cbcb000700cc001cbc300070004001c0d100072f64001c02500072f84001c00500072f1c001cbd1000708ec001c083000700b4001cad1000700bc001cbc100072eb4001c037000700fc001c00500073cb4001ceb100073974001ce2d00072f1c001cbd1000708ec001c00900072f2c001c08300072eb4001c1a300072f24001c03300072f0c001c00100070344001cbd90007009c001cbaf00070094001cbe100070b94001c36b000702a4001c0b700073b04001c02d00072b44001c02f000700dc001c01d000700a4001c0430007387c001ce350007394c001c09900073af4001c2db00070084001cef50007057c001c05b00070104001cbcf000700c4001ce4d0007012c001ceb900070b5c001c14d0007001c001c05d0007004c001c1610007002c001c04900070454001c07300071cec001c053000735e4001c217000740d4001c01b00072f34001cec900070a4c001c02300070414001c0170007000c006c051001b0254006c019001b0134006c0d3001b0244006c31f001b2c64006c8f3001900860198021978e00860d1802197960086002802197a2008611d8021805a0086568802197920086017802197820086015802180f60082019c00500672f440d940278936009e26785208037430400dd0ad0037022c00dc08d0065000e00280039e5a000e009800385ba000e00580039cba000e716800397a2000e5e380038326000e5e180038526000e6bc800382ba000e0218003816a000e05b80039d82000e16c800382be000e02d80038092000e10b80039792000e08c80038476000e01380038112000e001801b96da006e051801b80ae006e057801b8156006e729801b80d2006e066801b819e006e75e801b97b2006e168801b806e006e0a6801b803a00e200ccbc300330a4c00ccd790033020c00ccbaf0033085c00cd03500332b4400ccaeb00332bb400cc0c700331fec00cc7f900332bfc00cc2a10033034c00cc0190037024400dce170037030c00dc26d00370c7c00dc00d00370aec00dc0bd003723d400dc8e70037107400dc28100373ebc00dcf7f00373d9c00dc0b30037006c05640259736020a00cc09100fd00260048bc8802300445e740099796002656880098012006600c802597a200960128035904600d65e181b2804b0024012c019004b2f44012c035004b2f04012c1a3004b06cc012cbc3004b01cc012cbc7004b06d4012c02b07c500260128009807a00265e88009801201565e58055810601565688055961e015605f80559782015602a8059978606ca02acbd100ab2b4402ac00100ab01cc02acbc700ab06d402ac3e300ab068c0eb403d807a2f2a012cb11004b2c340124009801201565f08055811601565688bca80132f1c004c00900ab0194012404f808a013e5e7804f96ba013e06a8008808b0ab4022c00517a100465e58011932e004200fc06f0665003e5e3800f9792003e39c800f9782003e0da800f8346003e007801f80560f8a008c0010023208c008c9a100bd003e0d1800f9786003e000800f978e003e5e4800f8e72003e0da800f802a003e411800f8022003e084800f9342003e060800f8372003e0cf800f801e007e5e7801f95a20162007c9a7001f26b4007cbd7001f0d74007c001001f0114007c2fb001f2f04007c02b001f0014007c2ad001f013c007cad1001f014c007c085001f0294007c093001d00465e38011800a0046008801f855a0dda008cbc30023208c008c0010023068c008c33300232f1c008c2c500232f24008c73900232f04008c02b00231cec008c1b500230054008cbcf00230994008c1c900230824008c01f0023004402ac49b00ab15d402ac06300ab2c5402ac05500cf03b4033cad700d900565e48014807f2f1c01fc02b039100565e58015807e005600a80678112020201fc00517a1005600a803f800a2f4201ecad1007b2ec40334015979e00560358015978e00561568015800a005615b801584760c1a007cbd9001f0dcc007c30d001f00f4007c00f002b005401f406b979601ae044806b95a201ae03f806b80ce01ae057806b976201ae01d806b978601ae000806b8346026a015c0c9005701ac015c2a9005502365d6806681172e6c0334087800a021e15b8087855a0c1a040c08d0103023c040c1a3010306cc040408395a2019a040cbc301030004058407f82322db203ec02300fb021403e406f802206fa036cae300db0e5c0404067804a2f22024c2df00930bcc024c3dd1eed00ee5e881b2805b2f44016c8230271009604180258092009608c802596d600960488025811200965e5802580fe009606b802597b200960d18025836600965e18025800200960338025804a00b6016803b807601b6411806d811601b65f0806d8e6601b61bc806d846e01b603780ba80cf020c033c1b300cf2f0c033c04900cf2f34033cbc700cf01fc033c0d700cf2f64033c02500cf00ec033c1b500cd01260418049823201265b58049812201260448049979601260d9804997860126000804980da012606080498046068a016cbcd005b2f1c016c025005b0b94016c1b3005b2f2c016cbc3005b00ec016c053005b068c016c001005b208c016c1b5005b00b40244083800a2f4203fc07f010708ec5e3403b9796)) (q (ReplayFast.packedGroup 3 0x601d8001800a00060018001834600060048001978e00065e580019786000641180018002001e5e880078476001e5688007838e001e0238007836a001e003800b97c2002e5cd800b801a002e0058bcc801b2f2c006cbc3001b208c006c001001b0054006c01f001b021c008400b9796002e5e1800b9046002e000800b95ca002e03b800b80fa002e58e800b8172002e1ae800b8196002e038800b8522002e03c8bd8800f2f2c003cbc3000f0004003c823000f011c003cbd1000f08ec003c00700172f34005c07500172f3c005c04500c1001e5e180079796001e5e8800786ee001e027800e80072f2c001c1a30007) (ReplayFast.packedGroup 0 0xa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000100001000000000100020002000000000110100200000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000100001000000000100020002000000000110100200000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000100001000000000100020002000000000110100200000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [33, 44, 52, 56, 97, 113, 128, 168, 188, 249, 253] 0x2200000000000000100001000000000100020002000000000110100200000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 16 ≠ false
    have hv : Q7.OrbitH7.ext p d 16 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j8.mp hpred)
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
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

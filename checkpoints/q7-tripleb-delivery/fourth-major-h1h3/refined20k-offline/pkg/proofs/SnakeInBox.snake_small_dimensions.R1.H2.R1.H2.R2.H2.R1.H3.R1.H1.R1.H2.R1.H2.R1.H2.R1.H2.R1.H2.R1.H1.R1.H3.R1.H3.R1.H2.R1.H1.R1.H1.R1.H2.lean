import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43d83d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x85)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15787e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xd619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea39452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda19416825)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842e821) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220430841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b9)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2b45582d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x11518d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1558fa)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x102159) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x173ee02a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10815f) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x4f01e)) (.fork (leaf 0x15e29c4782f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1548f8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e195) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1528f4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1161a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x63e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b62744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2c45682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1141b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(finish h)⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x172ede2a0)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10115f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be344678c7)) (.fork (leaf 0xee1d439863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x87)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1131e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e6f52a6)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578ad) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bd)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b45282d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1518f2)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842f851) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2a452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x2b5)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x181efc2a8)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61b43584b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac32863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1762744d81b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c48821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232463889)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12e25449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744681d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43685d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17def42a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69897)) (.fork (leaf 0x12622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629451883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x151872)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13625c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2b3)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1816fb2a8)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x115195) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10d18f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a6ed2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232463889)) (.fork (leaf 0xf61ac3184b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1736df2a0)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x10615f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba1540e815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x154878)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619431823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bf)) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2c45682d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x185703604)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0xf61bc3582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822e45a899) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e859) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x5b036)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b7)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c698cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457831) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ea2d452835) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153876)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10ea1b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c71863)) (.fork (leaf 0x1b22644a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2844e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10c17b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a899) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e340c684e704b50cf65c585c50f461d9219dc18d08e10ce65ca88b113310cde4d08c63133d0cd639e831486672b7c570832f842e2e32196cb5d16562b445ba43278fea0c72191c91f18c2248a190ca3b147a072a18ec92f1252074a18dcb4b17390c664ff8a0717510c5e4d489ad03a50c563908a3d0df90c4e5c6879d18961e5a187c12d025e074217fcb4b17290abe5c782af17d60aaa17ec0a7171d0bee3908b8f0aae2e6217cc3b50766072217bd04920b109861308ea085eb098474f42f384c23a72178c2611d350bbe1308e988417082c6da42ed841636ca175c20b1b610ba61058dae85cf082c6d641918322369a172c1911b490b8e0c88da285c306446d042df8322367a11cc2391b110b7611c8d8685b708e46c242d98472360a16bc2391b010b560058d7885a7097c69042d184be347a167c25f1a390b3612f8d1a858b04fc67f425584aa33ba161c25519d9095e12b8ce084c7095c66f423f99a2098c11f8cc28583098c65f42a197021c5214ccb810c4d0a565c1836685232e0c1b2419597060652024cb7f00910a365cc8b4b116a2a3a144cb8d0f3a30c43cd42878e3e1e6a142c79f0e121d8a138cb9711362a84535426b82462e22130ce9500023a5a12dc2131719094e049808a84a333dc67c80a18c4602845c942458c6a2e5211ccd7d03ca35fa0c8cd9b1b3a063e0c78723171e06445cc418f971a063c5c7420d9b162f8c6c6420b9b5207dc6d542078cba2e42089cd691ace34ec5ed8d3c820f35440838d528017002c6b18d511aa60504005824704be358c0898d111a4234cc005825f027e358c0898d651a92352c69d8d3d1a5e347c1358d0e828334945ec41139aa635446838bcf1a11002e138811304be348c1238d1504b6341412a8cf50282082c1068239048a081c005905720aa3212005c00b1925081e1038ca0848b09446554239848a32e2106c2391991082e1058cd88283094c673411384be091c09f825504ae34dc69c8d251a4234446898d071a1234046778ce1022608fc1068cc1198632f46588141195d044e6688ccb199a044c130427184be091c09f8d4d1a9e34ec69e82691a663484689826b99fe33dc5e48cf884d334f469d8d2517a9098e1318cad03aa32ba131c20d196109863568b8884bf345c0fa8d18848f04fc12d8d02827f097c1308247047e08346698cd5199a33046618cbd196204fc657426184ae338a12fc25519e1096e12d825704a6339212dc25519e5095e66d800319b9095667481dd19d5094e105824719ad082e11c820b198d08e61228239196d0916128824519510946128825320aa414c641425380163242128c207193d091e105823f1989082e11c820b196908e61228239194d0916122824720a6414464042478016323a122c207193908fe105820d1965082e11c820b194908e611c823f20a2413c63f423f8016323211cc207193508361058ca3041a08e4826904b18f508e60058c88841b081c64b420b84160834827904d18f908360058c8a84173264103cb831929002e5bf8c8680130024612800a84030024611800a83fb0024610800a83f7002460f800a83f3002460a800a800f0024604800a800b00145dc800683ef00145db800683eb00145da8006800700145d98006800300045d8800283cb00045d7800283bb00045d6800283ab00045d5800283a72e145c08ba483a32e0c5bf8ba283972e045c28ba083932dfc5c18b9e83832de400541bf96e6002a0decb57001506e65a9800a836f289c00541b1944a002a0d5c8cb000d06a64638006834f230c00341a59172001a0d1c88b000506864438002833f2214001419d9106000a0cdc87f0005066639b800683271ccc003417b8e56001a0bcc729000d05de37c800282b71bd400141598de6000a0abc6ef0005055631f800682a718ec00341518bf2001a0a7c5f7000d052e2f98006829317c400341458bde001a0a1c5ed000d05062d78002827f16b4001413d800e168c002413b800e1684002413780061674000412b8006166c000411d80061664000411b8006165c00041198006165400041178006164c00040f38b1a0022074c5870011039e2c0800881cb159400440e38ac60022070c561001103762af800881b7140400440d989fe002206bc4fd00110356207800881a7103400440cf88160022063c37b000903161bb800481870dd400240c186e6001205fc371000902f61a4800081770d1c00040b98686000205bc33d000102d619d800081670cdc00440b1866a0022057c1ab000902b60d480048157069c0024095834a0012047c1a3000902260d08004810f067c0024085833a0012041c19b000902060cc800480ff0564000407d82aa000203dc153000101de063800480eb0314002407381860012038c0c1000901be05f800480db02f4002406b81760012034c0b90009019e05a800480cb020c000405380ee0012020c075000900fe0398004807301c4002403780de001201ac06d000900ce0348004806300e4000402f806e0002016c035000100ae0188000805300b4000402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4860908b88823f047c5c443378a4a2e7216dc33717290b3e004858e84af12242478ba6808f011c2e68b8a82830b6c0a08d711ae635a46b38113059e05046b881131ace35a46b986d11aa6355c6a082571a4a081a167cb87026a2e246a88d571a82095c692866c82830ec41678d531aa205041678d510b520ec42d382571a8634a4166821704a20b0c13184e9058232ec5de8cbc8b530b3c6a883b1170e34f46a085a704ad050669d8d410282095a2d3cd2501a116967ac84b91eb507fe0ff8b8a8b470dfc1c081c88b432e340e3818704b5167e5c68181044208721b7cded0f4e37ba1b2c365172d014e21081c8806f014c01b836e824b04945c44287971a1e7c14344e98b3e333a167c2cf1ab50ede1db901c88eb0edc80d43b1859e3572128c25119f5085e10b8d0a850309f45f2828086573d644d78f5a85ab39ec1058e7885a339347148e30858b3c144988f06852b2e1c07b8bd101e909a657084e91731097e0c6847880c7018c2f28b888437086c5c6424783162e3a11ccb2b164a2ea2106c4ef036a1332105cb9104160cac4358b8c841721bc5c44191827e14120bac3e7135e2e4a0b9c475173104fe0b981751715041e5ca8b9908f211c406088b70529040e4a9894f0395037e78283b11e0d002e10685a10416064412a8d9904720b44162800b027e091c12f8d791ace35ec6928269020634946b48d6719ee33e406f8675170d040e67f8d13020e34946b48d671a0e3424081869f1711041e6908d0f1a3e34d46a481071abd0b161628d2f05aa044c6a242d185aa044c1688d491ac2002c6bd45a1838a370a106cdd71baa16846e2820d1b8d168612a8d9505ca0bb416ec1c51b81095616e85a1059e358412a82d11a9516866bb82cf1ab635446a98d751ad22f746b342cf84aa351c6a2826904af08fc6954255847e0b14698423f859e16842d1825504ae167c11f45a384a233f22d0c2171a19167e2cf8b8919961794666459f9996018c666459d9d0e001c744459b9d82001476145999d9e237476844bb9f1612ec7c4453d8a7a2e5c7f78acd1fd914f67f684d71fdd0ede1db90190a82405a1dbcb97076e406429e9016876f0edc5ce4597a072080481d42d3a082002482142d1858a34d41698217048e3442162c2d10b2e09441624597842e343a128ccf704a22e1c04f8cf8838b36dc0e28db717221d246dc41c5971636e40e28b9a8b2b2e5475988b71d690a961528b8e8b272e341128055065d085e68380a91a11084e77f8f131e2a3c147838ef918223bc2041cb8d0426020c10b43998b8e27bc1cc459183ea074224dcfd109363f4a2c6cb99082e121c23a458b8b121fdc1bc45898ff61ffc18e458780ee01c413d453d8a7a160e2a08b968a5314a45ce45818ebe2e2a2bcc749172115065988541173915de124824b039115d65968a2d163915ce45a89a284ff2f2c13f4571856a05ac14045458a8a0ae413e456f8d1e0c2c07d40638bce018c5c6456b972e135420f84548acf120c24281d08acb10dc21a81c88ac724f44a181d286fb2e4c44f89e712a22cb42b040e3800a0394071837c8ac325e45c9455f8a721074297454994ce2e5a0d5cb95134606ac4cc4535854a0aac0428527856e074228fc09d01ed142e7e88aa51fa5142662189dc8a0b09ec5e2827e8a0315341aa8a5f08ad135e26b8b9a89ff05b41b944fd8f262e3227dcb9b0992303c26144f9972e12140b6845a89ef11ec5f4847489e32e4c1f5854306aa0f42271cb8f0a42144c15244d18f821ef45d444c58f7e1f145d4434b92d60d2a260cb4b17320cfc5c744bd91aa072a1dbd01720320edc59a8b928977282c5ca44b9937a26dc0e944b197ce0862255c37b1625129e6f98e08892738f415d8e3e824f049c5c44491973610a42728458891b26045c94363883a0d8a245c8b515be0db2239cb9b0852139c22c446f89422e9a236cb8d043a2fa419743839526318454b415b82b60e0a235c74508d31c1437e44659736130460b84c488b313045cd445397322d2c1908a92888f40040fd90028357054c0d544439fa23f4c5588ab303a511065c4843d863e04a2122c1291711048e5c48bcd024502a60548245171110ee7948f3e83f33e540fc8f968827408c2094439982614aa212c41d0a490dae27b836a872b0e548164413872a40aa1ecc3d91725104654f8a9d1751103e20b83fe881b0d544518b968817102c5c5417982f22e2a1cdcb4b0735102e0cc81930eb500f601e8b91170e196a203c53f049a14a2200c7c70df90ffe5ce855706c5065e27b819687b30f5c60583d887fb2e34277832e87c31d7c1e3c7a10f4a2ea21e1cfd1090e3f4a1dbd0170a9a40621d0c9251862248a1cdc8b513310e6647c8c6511ed0e5681381fd205105e60bc817b0eb50e263e987d103950dee4b2837a853b0a745c7438591a20d5a1c1c1570eb90dee4b181ca843b08745c64379925624b45d4437797161d74626875a86eb2d0c5a48ba886e71164605845a86c72e74126836286e32e544d08c71133506ae0d581d286df0634273821e86db2474632891a86cf0d5c5ce4365913e2cb453343638a7614aa1accb9906420a321abc95d140a27721a5c96903950d260fe856682eb05d43898b96815302a45c743478a4e2e721a2c1fd07d6159a1a1cb870cb50d065cb845508ba025424181d0867f) (ReplayFast.packedGroup 6 0xcba33bc53f0a820ec220fc4c317ea132a029c41f00a5147e5c383050a3d101e2038b9c8ceb099c13281c88cd70d441a64667830e170a332c43308620722331c221044a07422a6c09d07a513de27b8b988a8315042a68b968cc30fdc4fc8b928cbf30a45c3804713e2279c07b865d813a2e4a32cca35146e072a32bca350cab22b42ee46539726279c2b0465197221cfc424858e865b2e44338420193da080442d832c8c9b2e1c07f8bc701f1192e0c584708c93026407d46479f623f0a175cfa51f020baa322cf5d1edd190e7998f4e8c833ccc7a4462b9e163c82307c2c11de918167708ef48b333b8477d42ef85de1662301ce431cb118067218e5e8bff11ac71645fd9c2e38b22e4ce171c650b9e1738e08838b07146f2459d9b9637922cdc1c51bbd16566e58dde85b30b542ce8f0c85ab0b042cd8ef68583165416082d905aa3aaa2cac5951dc50b062cb82c10c0a39c22cbc57d0c06396a2bec53d0c02391229ec46b0bfe38ba235c46b0bfa3862235c2e70b92382a173c2df05ce37d216fc1c505be3782129c1dd00260be412941c585ae07146e644038bee100a200c74b1462079439087070801111e0f28a370fa211aa198ca210c550136198804c87e315f41f8404b8afa012a11fc23f0c1d094611f8d5704a2165c6b742d7847e0b5c29e8d58876f111c1db46078c0e0eda305c4470c1518fe303860a8c7b3f3c7ef463b9f9a3f7a31ccfcf1fb918de7e68fdc8c6b3eac7de46339f563eea318cf7905e518be7ab8f6a8c5b3d547b546299eae3da2313cf551ed118967948f408c473c0478b46219e063c5a30ecf031e31186e1748eec84c3399413046199cce098230bce391c9d185671d8e508c273844711400b80163802308c00b1bfd183e6ab82d6847f183c11f8d2c8c1f34a46a142d3a0620b4a176d02f05a50b96818903485bb40bc81a4141828237a2131c1411bcd002e0a0800b1bd509561318dce8283183c16e82ed05ca050412a8d968c1f098c6e9460d84c63742169d03305a50e568128394876f40541db460ba0260eda23ad01108e918268078474888f3fac22346079fd2111a274cfe709d112ee7f284e885eb3f8c17a42f39f0e0bca178cf8505e107e67c181f909763e3a0fcc1f91f351676779859b8b2a3b7a174ceb105d10b8e75782e285c33ab417045999d520b622cac2d50b32166c75385951d6d166e2cd8ec48b33166476942619cee0982166ce7505990b0e73982c285df39bc16042d58c0a0bbc2ce8e6d05aa39f22cec59d1d15181672b86039c82180671585ff9c2a17f670385c99be20b9e6ee82df838a372216bcd6d04a107162cb81c505ce0b7c6c78d6b05ad07160e28dba8b2f355429ecd291a7d085e65e821685ef32ec10b42d385ee0b4c2cb903e85a70b4c82342f785ee14f42cb903c8a7b0b4c8224447888e3ffc29e8ff4888f111c80444e989d23ff429e8ff289d3111c80342f585ea3fec29e8ff085eb111c80242f385e612ec7c942f383f23e7a178c2f109763e42178c1f91f390bae17584bb1f190bae0fc8f9885d30ba417585951d7d0bae2cd8ecc85d3166476d42e385c60ba42ca8ebc85d3166c76542e38b323b62170c2e105c6165475d42e38b363b22170c5991dad0b6616c82e10b2a3ae2170c59b1d8d0b662cc8ed484c3098416c82d51d090b662ce8e92859b0bd416682d51d050b362ce8e9085870bcc16182d51d010b0e2ce8e8e85830bc416082d51cfd0b062ce8e8c84c7098c17581411b260b8a131c1c51b7d094612882e905c20b646c84251838a36f210bc2cd042e09441618263058213a2217c5c9008e2e1a211c42f1732108c5198b968bf73fdc1348ff88bf328dc38387cd0b7917de50b8b948ab3155c2ac8573173114d629a8b8e82bb07940e3818702b917d600088d9115e223a045c1dd0122022a2f9cb910cd1106e0f2841b02ce05722f8c1dd0196029c045427f856a05ac13f857088d3079423444ff972e121427f45758aea2e72142c285171517be5ce8b2f146a2c5218ac1e506290cd60f2833482532e240208035025117b662089dc82b7056c5c541238246049a1b9c373172d03260fa80c88bd71e5c5c6452b8a562e72291c523173914b62968b9c88e311c45cc45e9800e21f22f3c799171917963cd8b8c8bbf1d945c543d387a62e4a2eec001111d175e5348b968bab2a445cc45d395322e622e8ca93173107f60fe8b5a8b9f2a3c5cc45858402161207dc0fb170d17364d18b94832b063c0ca434d80020d3222ac455172d170e0f2815c87a30f445c943d587aa2e4a1ebc3d717250f6e1ed8b928b8307dc39d450383ba022a07ac0f5170d03fe07f8b8681ef03dc5c340f981f22e1a07ec0fd170d00ee0ea803a843308645c6445d88ba2e5a22bc457172d116e22d8b9688f711ec5cc447988f22e6223bc477173106b60fb81ac83f707ec2814215842a2e3203cc00300f1080e1018b8a840b08145c544c989922e6a261c4c31735131e2638b9a8b7b079437e42a985522e3a155c2ab171d0a9e1538b8e855b0ab45c744cb89962e6a2ddca6b172d16e65368b968b6f1d845c545b58eb62e2a2d9c763171516c63ae8b8a8b5f29bc5cb45ad84022dd22d5c999172916a658d8b9c801300245be45a796262e722c7c83f172114965328b96891f2c745ce448996322e721d8cb151739))) (q (ReplayFast.packedGroup 6 0xf1406180af03a20c3c50280fd006609ac12280cf015211fc5cc8b4b0671192e33881e50cde072c5ca895d161e2e3c32588d50fae17745cb840d0fb305a422a464b916222cc3258b988faf235433f47d5916222cc5cc824708e11f3e45984708f9b15e426347c5861609e23dec04706ed1ec63ca8b9116de141c28a851b0a3212bc3d885c317222e54338866f03ca072c0b48b9712ba1ef23e0c31f171d1ec65ca87b10f6e0e145ca47bf95be0a322b9ca050ae51ef644a88d50cae2e523dcc8b1116611ea379cb970396196437947b793e2279c1e947b58ce219bc25e47b192ba2e4403d81e5081a2e3c3a98b990ce219bc3d7c1cb064222c446a85dc8f5b196c33980408f57196c33986c301fd03e642586730d8603e23cec0550f370c7c12d47998e7e16ca3cbc66917111e565c88b6f013a2e1c4f7838517291e065a587808f2728b43c2cb4b163d1b0e32d86690d862e1a3c0cb990ea62e3a07ccb871092213c5c5804501f105fe0bf81bb0b8519b6338834a81a303443368b8886f72d2c1bd8b1e83530b147874151920205440d481d28efb2e743a18b9512ba122211dcded1bde08ec12181d08ef709e4047827c8ef304c40998ba68edb031c0e84425973a14e421243f787ee2344284476582260b5c09a8d508ec7082c15647618a7e0f4a3afc1230e4e1b664f885f713b91a7e2c78c428cc3196433f4631881a1b642ee460d95b224b435e45cb9722196a12ac5cb1bb62e345c58dc70d9e09546f18df685ef0bdc34f460785ee181a2fdc6610c610bae2fd866105d50bd617b82f483f319840fc42ef8b961832160c48105dd085e2e58481042e0b0477d42e189020b822bec5cb042e15f472f42e389020b8a30dc4810c35098e2e582628ebb172c12a41c5842e172c0e241418b96050216ac5cb0902085c16a460f842e172c240860e8bff172c10b85fe8a7b172c10b853c85b3085c2e5848105b23c822cdc2170b96166a2cbc5cb042e165a3adc2170b9615f472c42e78b96085c17342df8b96085c16f42d78b96085c16b41138b96085c089446b8b96085c2358e328c27002c309463f85ee18fa1dbc2f7076d182e17b860a89d30bdc27444bb85ee12ea31ac5fb0c6918ce2fd863285e3198417842f38cc23dec17947598bf63e9a3abc5fb1f511036450840d17251d565c3812f008a03fa3a9c18b0b851d465cb81d10ace0d4c22b474983fe00fc10247438d6e2e523a0cb990e77063415647398926392a39bcae108b11cd607e8bbb01f51b0645786c08e672e2c2ef8c470b01085610a8bf504391cc65cd84ef039a1162397cb93013a152c1e846d19ad21b446b3472d9fb23f6c2858fc11f891cae42c85b08e53085c2e582df094e0b9c1b78dda8e4f2e1c07c8bc501f91c960c6821a8d8b152c36247239df23b74772471785ee3f2c36e863d0c1612ec389c3950c12104c38a46d9919e234c0e54497954a125c5cc461190a202745c3400b8b96184436c8dd90d721c4c00546d984c6002a35cc6cf1b8917ee5cd8fa108463e8a2e5cd8b027e363217bc5fb1735085e10b86d9170e172c17b448189021ae45c946619efe3df433089fd170d1c5681b82d28e2709540a0470d86de371a37fc4e508e11bf65c5804309aa1bee0b881fe8df32b0455f81d28def0fcc1fa8ba68bdb27c42f646918d222e5a09acd69026a359a37acb87090a120c2b3830f007a1932379c8950a91069e02e86f0834b069c0d285cc8de3010c01d46ef8e0616c2028c03d00a200ea266c4e709991bb645a8a9a8dd32b3437446eb97162b2c38883768dd3135c5cb46e786a20d841a646e5818e0fb40e844c389aa130a371c0ad03a105360a689008dc30eac0e8428597161e7c38482851856177a36fc4cf174d1aa63cf81d282a716ac35485cd02a6074a36ecfd91fb60f0c7df8fc48d8b027436245479f8a3f522a1cded046e37ba1a4c36f1bb61652128c543069108fe2a38584822708fc08982508db7011c2e380f68db30bdc02382168daf3b9477c46d59bda1eec6f746d39fa22b047e9403981f600e407b46cf9bda08a46f746cd973205cc60684788d972e2c38487bb0b651b267d98fc48d8f025c2b346c582e209e2361c12f171115860b8845a82ab12340aa85608d83224c2ee46bf814a032235ec91f18be248235dc05504291ae6751840d1d491ade5a5855d17311ad61a881c88cc33df43308f7e89033a8c4508ea488ff120423f46b38b9a054c2d546b18dfe16f20a6cc2b11fd051e6b48d67028e05340e846af8b7a072a356c5791715140e7a88f64811b023428146ab89ca132a354cb95114e17340d489248d4f0c740e988a71249053e2d8814f0b651a9662285808d473f247ec46a182ea074234fc63f09760e5430482dd08260bb223fc47f174d1a7670d8e30883f107c5cd469b91ce0e822f1c5e309151a665658b8a8c3f187c4c1415191f2054448046979736135427d45838a7e0cda106c4d50419153e2a785828d2b09a4277891a8d270aa45f382aa8d231c3c56085248d1b1d343a581ca8d1706ec0e4438387062e62344c7470e8a072a343c0430a3d1a163a284688d07074c18e88a912491a065178a31039519fe44a85dc8a83150429c8488808300fc02080fc8cfb07242bb815c8cf72a8455181d28cf3108c20a8429172e2cbc1d840a181422e1a258cb8d0962) (q (ReplayFast.packedGroup 6 0x9ea432c249085a1d4a431c09d060a09e442fcbfd04ed1aae47e865f120116e64f389f10f9e030c1e9435d86ba0d3219dcb990aae0cea2c1cb9d05f2160a1b1c4290d55069e0e181a684a71fcc1294223972e175c62d85b881930d8c5ce409b844e088c5d3406d83a2149c04d806780da206c03380c890bb371c2ce8b8b1bee37e43678dd90b29040e44981030bb9216e7b08f6306563d14320485997161e7c38585b28efb22dc5ca4757813a09e2378c96717290b2671e82c91c7d1bbe3bd81d08c2b18547148e348c672e5c59785488bf71bc45c581d50076072c02386ee840f081c5cb44818bf61202179c2f309010b86179863285870b0c170426384c637ea31ac1411bf912063ab863485d31d5c7dc42e385c612041748eee8caf0b8c775455d85c63ba2178cf7705e10c2e2ae8b8e860f0c1c5c5830b10be2e1a0cdc19b0cad1afe01086be8e832e1c09787f301f912de4a884b68dcf2e4c2a5854c8d3f1a7c5c8417f8aae1df20afc15f02fd1ade5c78b4b0d6e1d020d3c0cd034d1b0646786c088331064373485792c6195a12fcb990aae097a129c00d04a506ce02d81b288a725a422940d5894a035210ac2151719213e3e387030e8a16f214cc09f05311676177859c8c9319245c3412597120294092484b83ca0722421cb4b091d2106215842d039120fe3e583b0896f2da425b483d8aca0d3241dcb2d173920e67ba82f0906f017c01d48358e0e16f22f3c7a30bcd135e38d86b0840f115c22e813f09ae16c2068c0d1040e2e1a419cb89024a2efc09348318bf618ca0d9c0cd03661bc2417c50b173120b616f82e7094e1b3c6ec482b861e03ea0a3c147172a0cac5c94829971204945e0824480cf019c034827c8eb33d840fcc7591ee207e2412c0a5171d1a4e0108019171e149c052869290472adc7e948219bda13146f7481d8d262e3a40dc07100ee09f2036c06d00e609f2354c7a30d511ff6010801f0032149c35f472d81521ff20a3cf5907da3d6a09cc021003e35a46b3814702722e1c3688b888e2b2e5c7d68fb31f9618f431f83950e2a104c304872d097520460368810902f3c144988f068c8b3c146088f0685d71914175481592c22e5225ec8d70979204e7d78fb2902301cc13d480f96de2e42406cb99090a061436647358e6a2e1a404ce311c8d1cae5c585c70e55201e2a5809d05051d965c38d3d0ec9200e61e83569003011411282088fff277461e46bf861e1afa293c2b50a4d1ff606482b7171d1fee23880c108f11fe64ad895f03951fde5c881cb0cdd095e098813304ae0c3a36fc4d30dbd15d65a585748feb19a45c8446f9fa23f4c24d846e8f0b0c843c2465d8686279c32e423d847a09045d347f3819603340e440d5890e128c5cc81d1156203523f8cf651fb21fb67ba8fc905e21fae3ab8fb68b5b213456485ac8fcf279c32e87ce86fb02741be47e583161b323f0cb9909ce11c23efcb9909ce11e2336c495154a2e6203ec7df0cda01f23efcb91170e196a3edc4d5171519ce338866f0395068e5c983530cc101f65868af900fa07945c885070a32068c5c8866e834719c433981cb03461f6c3e78509140a2e523edc09d013e194a090c11f17a204823eac0a90b551f3e4f889e707ad1ec65c886708f3b28142d5466d8a3201f45c881e50cda19c433781cb0a0e19cc3cac8d90bba22b45ca46738ce2079433781cb0cb62e1c20688930cc32e4c1ed8bc707a917464588b948a2b2e642e98c4b0ba1028602b8122813f027c05044b78f962ccc58f44618f3a2e320b0c18908e101f65c8807d16de2e545c989e70709035600181d280fb2e445b785690ada141c28a850f0a3614643ca87b100fa12dc5c8867103ca19bc0e58669171219b406a816100f6235423088d5112a195c5ca446188aa116c206846117320c843ea4161972219c40f2866f0396235433685c302c22e4433881e50cde072c46a86690ce6196c33686c30cc22e4433487cf171119863d5803900661b640918b8e82c305945c5866102c2023c3e587cc8cc3074406180bf018e2e540b9845d116219823eacb950f0322c42ee40d583ca072c46a8b8d09c2139c5cc88af0642114c360863108ba0f4c22a80c701c2035403d8095174e074411887808f9f09b41544781971a0154188821c848f2cbc58f407d8f621e545c88b6f0ad215b428385150a1e146c03e84bf048d0dee502848a848f01f446e81e517222e54123807b02d22e5c1bd4247972a2e442e18781031e091c5878b8f0ea605745cc8b8d0ce20e244588adf0b9d091e5ca88dd12ba2e44338866f048d114e51a87d686f72574338866f039619841aac8b10f9d0aa65c782ad179a0aa2123c1e50396063c12387d51732114c190837b0bba29445cb835508a91f363b186508c972e3410c8bbf043505860b085c3010a09ea1b8c6730d861cd216dc16500ff0c1413c407d80fa2e2c0dd84c680fb2e4432d8b870c9601fc42487c500fa131a03fcb910ce2079433781cb0cb619a433987cd172a25742c7820b0fb62e443e6858f041619c40f2866f03962e544ae84c7038e01fc0dd807d171a1d8c15280a905b6072c5ca895d165e19641bd8471116e235433042db88aa116c06180af03a20a1400184b9140a0dc416d87ce8fb71f6c32c87d50fad1f6e5c48b87172a25745cb816904f609e422a845b0162) (ReplayFast.packedGroup 6 0x109e09581370c6106be21381ae89af1cf426b415f885a057a148c77d05210a8609f82a0935726ac5c7491180ee2442471c8e3171d2706022812f044a015403c46039dce0b0630182c0893f127424f830e937f3f447e98a73156606aa050cb89025e02823d4cb8d10c21ea24dac53f10c523a604885f086b723a47e943378a760cda1a6c35b069926c6187826a935326a40fc475b8eb60b024c2c9851fa124f65a7893c935f391c30049ab9c52238a4d4cf61134f3d0c7a6457d8712223a161c57d0585269629c82f90a59174e33d85d2924f24bc2ed8926833306642ea49a38c4e3d444188f6510721a8e7df8b99172e3eb428586a292732e7429c852d12721152253c4a70b91180e2ff84930c0524e60b382f8882712ec2094203840a2eec101425584aa24d242ec85d1269247e7888938914f082c2c744759dca2662209c3b705ea0e5423a82e508260b4a2c8cb9708ba2f8422b458986f2247a252c8a70581110e7e88fd3088612942518590835f06bc2c449a1863e047a452c8a5171d267e251845c92cb3f2438b863d1f663ebc2858964933b20e43f5871693370ba47e448a792fe180a448cf051e0e229c44841a9835224e24cccef913211b1e5c3848504ae1b1a4cbce61059926567e888ab1fa5264e6fb893493233c3c49c498f8b2a129a4c6c25904ba07224c4c5f70a11261e5fe82a6930b254c7e947f19e26189c2c588311e7618dc7a887f0930709ec5ef827c9303129c70e497f894e17f24bec475082525ee7738ef892f33d344bbcf0f12723cda1d5cf0507563c1a3f8c7f105ed259e3f5900d12cd25ce72e82c292db129c70e8e3092d7149c14149679f9225967ec895989761c4a2cbc59705811a8e31b87eb0d460bda4a9c4a3094a0742363c727170e01143638734929f3f4437c8fd28ccf1e7c38585b68bd717ac5c6458984ca199a193c589064d25363bc88289297000433947d9972e14ec3ec491d923a2e5a4a1c6050c5525064498780927f2d141e3412182422e2249ec869001124ee0b485c2912f2d145d448659bb22e342cd88648cab225c32a44e989d21c4a499c1870391223e4a4888e90cb129c386872882cb059443249298e86155c247490b83ea074a0d6c1850359242601e89289207161431548e995522abc5d448919266074a416cb991f7e3f1444846098c12104a298cb9d0a6215442954729920623a4416471592161c5238bc90b0e2d18d648188e90e510bde48582f68c5724243154217920623a431a82168afb23a4481857c8c4b2424312443b921210ea0e2c8e903890b56474890305a9161647489030b0917fe47489030bfd14f647489030a79166e474859a8b2f23a448185968eb723a4481875a85cf23a448182e6822723a408944a79206129a235c90311d211aa309c9030c25002e481800b1c2238921cac90b0729104e48584129273242479249379206383a49ac9031c19162e4848f2688bf05c429d845e864f162c19383789253013c01d452d973a14b460283369243059c2e1491d82e214ec22a417d82fa170a16cc903121223a416a862b121a0b62389c90b0c161c4a48bc4931c4d1be645581f50df1001e0038ba6922b2cb404e8b928c0318041614913818a0f4241fcb9d165e20fa459c1691165244606380af03a11126224844d07a5243e0b888b2921b1914778490b972a242c5cc901f16a24082485d01f06164082484cf1b102a3c72483ce3705a1199e0b386669207380c1278e048e732e3c7148e350e71093e1278b8e9203149c14046199ec2186247fc7eb1f91236e46c88db03951a2e0e1868a91ef180c16042df91d22e246a9813505bd23d60e587f90bb91d960b4815c85af23a416b876491d3349406848e39c3a38c445248e18aba3bf246fc539083a1094602852c8ac32e5c26a856091af1f1c3e481ca8da305bc13d42d785ae044c3688d5291a72e4c4f3848c919b1b7c26548cb972e07441a9834091932e1c09788c2918f0b0c7238e5c918b02ac0e8461983f23eca1edc16708a901c61e9807107b5106e0c5841a858718d416142c18c6a0b02166c6350599183e31a861884c318d413042d58c6a0b522c2c6350c1d0b6631a82d88a6f14dc2c248c3970e011432648c1973610a426348bf89aa131a23ec18d08f922f65ce8b69117725742d348b9972e05bc242845a916f0cac7a248b38a9609e2455c66d092e0742211c4231735179e5c685db0bcd1ea65c6871f0f521792454cded0f8637ba453cf0512723c1a452c4931c8d228e46d85e1123522865cc85cf18ea175244ec9e711a21422231cfbf08c63f0244ccb9512c20ecc5c989e7140a23442848b9091233f547eb850b1f5e191a370cfd11fa62acc06a40df9e0a3c1c06f86e0911f2cb43c9488d8fa219ca445c5df185616ca444c84710a62ea22f5c5db0f4617aa3d0c87f03210c663d087a50631221e00281d2910b2e6437f84e5010e11ea441c09508b922065b483890f251ff604b87fc8dff1bfc5cc4469946e11a23f0cb99031a1f8243fc2b905662e9a43ec0a5105121ee13682a890f32e3c15a8185055121de42288610b1d158e78285631e0d21d65cc84f5067521ce2a785390b5118d673583071cd1050631a814110e2378a0a0c1411bf521c66f68def1bb62fec6ec40d59fa203547e9486f8cb21aba436c54f165a0f5a435c2790162)))) (q (q (ReplayFast.packedGroup 6 0x67e17e819e9557230c0ef807886072e1c0668043174e1de41814aa9915a2e523c9cb910f2625444b18b948f272e5428c85071722203c3c947e980fa072215fc5190a0e2e444078aa9057e2e543c9cb93070a196c4f88b87013a0f4a318cb2f0f2508e611c8b1e8baf1f2c0e583210f0a1fa455342bf95562aa45c985190a0e143c60e880f057e2aa45c9880f155e02745c342bf91a22e4455a83c5156e19bc5c885d6857b18c415e82bf174d2aee3e581cb0cb21c1c357479392ba1e4a55bc075172a200c06887348baf0f141a88b97165e02d420687cb000219c433985d70cb21c1c1b888ab02e622045ca4aab95522e4c555809d17222e1c32d4aaf93de0e145ca4aab95521464283851b101e2aac5c9834f13062aec5c48aaf156e2e4400c8aac956f2adc0e84aab95560f4a55dcb910cd101665c681b509de016255bc077156b2e543e78384956327bc5c38305008a0a52557c77b060a2e1c4f7838517292ab632d80d1170e0c143bd875503a12aae4f883851729175e5cb86710ce619bc32c87070bad05ce27b8173171a063c3574aa9972a29bc5c84aa78e421aba552c3050a4e019c0b58504905b2e5c0b8856a88273efc7da8fc5105a3f6c2094a87950e2e72551c80f16d214b2550cb8d09de0184528423f87ea08fa50bc2ef171a376c6f18a1687ab01dc03783d4953f1e9c1178b8c953b159c0d6c1d10a4e06b24d5c2d705de378c4c989aa8cff12ec33f4a9b973a2da44a883b095332e2c39f8284952f14fc5b78b690a551d6e714875a86b70d6c7e849a19712029c4d0420384062e2a048c09100fd29165c48d53026a166a4edc053148922be5cd841509ce1322389cedd13b519fe30587130c122dbc16e45df97161cfc1e385de83f70ebc0fd4543915e19fa11dcded1bde08ec5c5836f171a150c5204a958102022432548bd973a2d2c45e46fd846e160237dc6fb1715136e5c583050df901661128059096108fe26d823e87072bcc57c838295272774548c8d90ce52a3e69e8b871712354c09a853c8c1f3f043078b98951b09345c74a8b8b8a1cca543c557068d2a162b3835f08f529ee5ce8b2d14f52a0e09f8a3280ff05c403f4a818a9e27da53dc6590761178e5c7856d0aaa178a53cc499093a1de2441c88308a929be4a2896294db1adc5ca478784161e1a535c0cd007510be0c0842e94d306345c7448f973a0ec4247824f0d6d299e187872694cb0e241d84a638876189a525ca4b04b50eb629383ad10fd29660da8663043d295e0d381c894ab29544b18b9494ab25145ca4a5390921c442d94a51863e1682527c55507f60b3a519c307146529363d185b68bbf22242ef4a4b831e2282524c35f03a1019e293806703a1291e1248764948b07242bb8764943b28743828a7d14e10d965cb8acb0e0a28dc1b244c189820c7c5c74a43973206343ef405f93f2072402f833e948308bc0e84a3f832216c2115c22b174d28e60fc89791ec128ce42f87c48aeb2e744a4857494572e9c43f830104f9047e453811e9453087c513c13f0f4e222a30fc9450c3d289618f833e917f06d445f454797323f041e1854694471ba426549f9839a27e2510c6e9098d287e04380ad0c951e1e0c7878704b528762de8685027e116a165c8490f890b1e16582c703a1286e5c48b8f103a1104097852694332e3c18f8a08942f0d2450ac6b91325284e7f084ba9047060c3ef442f845e085212ec8231fa101262178048811709740454a11812e03fa507c6710cde1f5a506cb970e162a8c2dd4067812e019a505c30710a203da504cb8f0aae280e0c682a49403155c23e473b971e155c39d48099c3620244b943498b3a264c1a4893481eb0c1c07a49ff86421e024d8cb89010626c249dc9e7097a26220c4c1c704b2062449d487d971204b443e49fd9732060c24286cc93ef0ad44fb46b18e3a1ac24fdc4ef0e6211644fcc1c7039127de0b785048d8328ec36049f5891231e41d84125971204b409249f3987e163a4f5ce47059927a602289e5825e01e24e6c55d139909a61348b9a93c32e1c69e82de93bf3c4c2c548f9913e23e24edcef1058a250a2b1cc430b1d037e06f81f50ac51bee18286fa85cb2d7c426858e85a70b9416949d980c61a522f1c24f0f96148a246c26508350b0e50a85e282ab38a4161415182aa054424649d79ec20bc24eac6571df917c613385f08a6f0c3429b461f935a187a4e9c31d0d4e176c35e46af8d1a1aba3ebc6810fae072a0b2c1bb02c9268e21d893713451956338866f0cb219540e542ed8e0216f216ec2dd05d9274638f85d486070c0c32649cf822616524e6cefd13973c4c49b49c99e8619024e3caa3035511d623a8f36938714fc04e827c83fb2abc0fe49a59dba18924b1ca051139256602b8078922f3d4c7b2470f8efa13da312c599058a264229ece130a7a23dc48b875a8c1f0ba438a8fc907863f6431e895884a71c3c2e0419f80260054129410391aa04dc081419b833e258c0cd42e38c1e0b8a130c26105c5186e307861a872b098430d42e5872a0b9216ec39505b9162e2c586249273162c79e49378b163cea131c263126d05060a08936859b398c16649359bf224d246fc939172d22064ae8880840f1644103473d934a2e72333c667171519564a386548d7f237c5ce436386c62e6a1b8c65b06e22e1a318c01f0d7d) (q (ReplayFast.packedGroup 6 0x3d347b3883905e61d5c0ca85f9170e13e44078c1d0ada15a45c8851b0a0e2e5404e86db171e01b425484df09ca2e643ab830f01a201bc5c5884904ea126407d41959c260b643208f6303f20ba47e4863d08260bac0a383a30be901ee50283f707a6030c5c3830f0a922e445ca8a0507ee027403785190a0e143c28d85690ada30745c7807b11d21fcc0e480fd01f600940148047007a009c183826d04ea048c0e882a9019e100c34983e908122e34515819706ee065426e8a2080f7143c28d807d00f601dc154475781860f7c06383e508ba28ac3e5863080db17e428c8b87013a2e54283880f00da16e41c2406d873213e42fc86db01a2146c28c8b87171e23a404e806f1716141c2878b91183a0c3c3ab8499060e2124326806d103600f43f44757970e0c3c07e80fb008e0c1c13682a900f607242d1803d004e074451086930ead12665c8806f1716146c287839909f214642fc8b87171e23a406887930e7e0c3c36d866f0ce214d42a4880f09322e440378b8b0e7e146c27c8519170e23a429a83990a92143c4078019014201f436c81c911aa00f444686af0c9a1a7c0c7826d0ec5126629381d10552126403d820b0392163c02e87d1024612f436c4793971e2e34550869313f207242d1890903a11d5e1bb8b8c8db717e45c3809d172a0d9428c8507101e0f5c4f883848d8f00f43d545f99722196a2b9c573172917d6187807d03a207240278123171d175e040808f055116365c8865a8a9b020404482148a6b2e4433444f997222e243344499803201ac29a436586ca2e4424c83890ce10d961b28499879a152440788d90bba25d41ab8b94879b22b45ca436580de2e2c287851b1722196c06886690cde19cc5c486890b7a063c1b2827305510d962de818f03ca2e245c383990a9201bc5c585190a0e143c28d8b910ad215b460e880f06ca23a45c7436583920d9413682a886cb2e1c04e8b890ef60d9424c8353079912665c3809d04fa1dec5c484f9170e02742de818f17122e3c2a2854d06ca04cc0988a2b0dbe126422e8b2d113e2b2c58f8a1d173213743fd454d81fe009409185f7113913e618780ff007a149c5c743cd879a20aa1ccc399172229bc5ca4399800201bc5c585190a0e143c28d8b91101e13e457e854d081a0d441a78b97159616341cc8669170e2e2448a8ab5078a207c33880d10cde201443785b1031e21ec36d458d965e2e4432d80d10cde2e1c34489150b1e0c1c5c7877b00da00e41e28ab48a9b14642838b910cb62e1c2a6880f0b19153604e83d289f301bc5c584f90a9214642838b910bae2e5450283f70a99175e5c88b870cb516364f88385172915264ae8b9489f310341a8854909832b2c5cb43a786a211521acc0850c950d2e1d3887e865b027416d8a5680df203c196880f1722196c5c385190a0e0d2c037880f1722196c5c3809d060a19a45c4851b0a0e270c28c8077155a2e542dc838486972e5404e87cf07090cb65c98b9513ce0e1215fc3050ead01be0378b948473018c48d42038ce219bc0cfc32103960d2c2fa406f865a1e4c2068b91057e146428d880f12ba2814338806f171a06d43348b890cb603443378b8712c60e144688b9313e2067c5cb84d506a6080c3c9895d1722203c28d82bf0ce201bc5c686691712258c5c9840d036a23440cf895d1722203c3c986691712196c0688963170e0e144f88b93060a08e2101cb990f5e0c840f284c104062e6445a8b4b04d20d64492871d09f1080e32585d7031e016c02a884f0392080c046858c8baf12c45c7458d952a074227cc6b3063913065c382210cc60c3c20dc0990e69067e32d8b870cde2e344ae87cb05fa215c260819f0ce6016c425406f80de172c1968b910ce228144ae8793081a1f2c283850f183a203c3348963070a23444f689e317122e4c4f8866f01a2106c09b874b0d3e0c1c42285d7173208e459782fd0cb22aec3838b4916860dd40c7837915860e8453886330efa163220dc0d111a22e1c20686730f5e215c5cc8b9709aa0d4c27c830f013a1cd211ccb870a0e30745cb84d506a613e41878649118501be2e58b87065a2e44338895d0f26103415f85070ad215b460e880f0416219c5c4806f0fe6258c1c288d113da278c5c989f10cde106c4688867171221a44308c51170e25743e582390bf22e5c26a83530d8e28f45cc84f9061e027439a46c798a21f2c4ae886110d2234411c85f9172e04dc4338b890d5e04fc22d87ef12ba1e143638b98883719cc3d7885717322e5c26a835309f20c3c04e873484731e0c0bb860d06ea08e2037cb8f140a25745c885190a0e143c28d880f03ca01f454980a5055601dc03787ce865b1e4c20682bf0a32146c4078ab7172a2b245c48acd17262b4c19682bf01260264560432d865a106c5c887cb0c622e640c58b8e8837295c2f88b8e865b2e5c56b868b14ae07945c7841b17322e4419687af0cdd2b4e2878c1d101e2e443e58b95057e146c28c8ab715922e245668b9315a61a2c52b8921172e18c437f877d03ca114c33947af92ba1eba56bc5f1171d230e18782bf00fa07443f988c295a7024c2f88b8e959f0fcc23f4acd972a2e444ae8962959319a45c84ac180fa295e2d18a56955f08845574ab7970e2e4432d4aaf8302086a051c74f098d0236051808c87b72e5c26a83db172d0bf65978659163d) (ReplayFast.packedGroup 6 0x1464287851b059609bc0cb806b00ee20720cbcb910a0e14642a48c1d011a04fc19c8b950cb62e1c0cb867284df09bc3ca42cb972219ca15ccb91013a0d0a0cbcb8d032e22b4256842708a90a764688a05070a22b434d85dc84271fcc0e4805b1361065e53780d10ce6000445681c9084e014422a84570cc212a450f876c81633d8c0fc408d972201ec5c4866880f70e645c3809d172201ec5378b9480f7141c407851907aa307428785070a3201bc5c58549032e12a414e8b910f960e645c3807b11a21ba4257866f01a206e428d806d0596084c5cb80b1171a0d4421f808d081a2e44337854900de2e2c2878c1d101e082c5df858f05721a24101870f084d02361ee805500b60b1c34486730b6607942de81c9031e02341d3864a87bb12a425780d11722146c283806f171601b41658b8d0a9214642878c1d101e0ae44d886730db20f4c206843f0bba1ee45ca43d587a627c41c28b94874f2a7c0e842c78a920f3421342b997221d142de87870d3d065e2838b910a3601bc5c5806d07322e1c1658213183a11542a482c70a32141c15c87cf138a279c4f88b910a3601bc5c5806d07322e1c1658213172e307422a835308b6034414e87cb01622e3428787450b7a1a7c0c7820b032e015448882a8832f08540568041032e0742163c673079a109a15cc80f070a2e5214ec50700da146c4358399170e14145c8806f17160b2c1098b9701622e342a485190a1e15a42b68c1d101e03443348b8f0d2617c415c833906b2115426786df0ef20fcc1ee829d058d0d665c782b5171a0c7c34983530a4e0c3c02a812311a206c219ccb97095e0e9c4fc429d971a015433480d1095e12a436f83f3019e1eb4419826b053a192a163cb971222115c22d8353095e12a40e880ab06b109be20688930cc1084e5c8866f172201bc5c5819b0d122aa422941b9972219a20d8cb8d0db226243e785b901ca033c5d384e1065e020c3d681d0829b114c3be80010fe62e3413581b1004605345cc825709ed06c6135812f171a26c416384e10ef1066e0378b8b159602c45c68399170e1524283850f0a362e442b4856d183a16c402385bf03622bf43e587d30fa20e243798b8f00021d944fb87f3033506c634f820b1722203c068806f01622e341cc806d0a921464283851b03622e2c56585b1170e011c5c78b87056a2e54502838507ee16e453341b184f6091c35b8b948337114c3be88d5170e05345cc84f704ae03f44f88509140a2e520a6c895026e1ebc5ca40b187322e1c036854900de2e2c28c85070a362e44407873f010e2e3c2f882b701622b2c0a68b8b15962e4439f87cb109208043288b2f048e1ec406885b310d219bc3b5886f11aa225453881b9078e09bc4f186ab036214220a6c7c5056a1fd42d983770b7e05341c4869f0cde1dac43740b183362e5c1cc8b870a32203c28d850700de2e2c0368b8f0be2021c5c8850f0ad215b460e807d06721f2c42486510f6203443378413039202c41f488790ea102c622d85670dea02c419a419b810e0e645c3854900de2e2c28c85071732084c5c8819b026e04ac08d88d5172a1ebc4a0840d07a9066e0cd86708427084c2f88b8e8427141c0378b8b00da2e641098b910002066c3384213810e307403e81c904260754057819b08ae04dc095840d0f5e2e52109c07d173201bc5c5839900da07240ea819b04262d2c5ca421380fa07245c387f30a92141c60e880f11aa084c5cc8b97003a0d4c22b89530ba21452109c1d1061e00f407e85ed093105362a4806f171614642838b9111aa2254229821303a216e428489050299104e5cb8b8b0e7e00041a886af08aa1dac37485b286732e5c5c3886b13ee0ae43a88335172a2e5c1a884550dbe29bc1f983d2866b2e5c5c381c9007a0fa43a08acf08b5084e00e807d170e1524407800111aa1fcc0e485f5007a1b643a0419b97220e2419a8672810f2e440378b8b07322e1c03685490a32141c287851b183a203c13d819504261f2c3d88669015203443e68b8f0cde063c2f886af172a000446a808707322e1c28c806f171601b428d850704f62e3c2f8880f0a1e084c03e8b910f961ec43e6818f0cde1abc00081c911aa2e5406886690a9230745a58b99030a0ce40cd845286731d4400e812f007a104c2fa4087848e12dc58f8b97010e2e1c28c85f100fa15242838c1d101e06143a88365003a1262043cb9913fe0ce420685010bee198404380c70be9126636c85f488271b6407e43e9807a013c25784ad14d50e8e5c382b506c9091e3e5824687332e4432d407b80f6198405f83e7018e11ec5ca8b4b0ae50d962f883d707a6072406181d1069300f43a042d1863e21f2109c8250329065e5c38099172215240378b8b0a32141c287851b101e0fdc1eb806b00ee065440e8b8c832b2e443e5865104160aaa03dc40d06a61304319406d8a1e146c27c806d0102023c154406d972a14d427c83650732152428c8507172217e45c3809d0db601ec729806f1b8a1d740a08b8b0a6a354c08983491c4213e42fc8b87026a34f431a8e1d1c6e0b444cb8e2911c625cc32b851b0a322e3c47484930db6002c30a82e3013a3d0c5ca83651e5e0e642838b911eda15a42b68c1d101e034476e8ee504263bfc49b861d1ea210ec317806d095213bc26f84e51fc22e346ec8b991f7e0dbc16086251e6e))) (q (q (ReplayFast.packedGroup 6 0x21940d844dd8e8605fc63b85a689af29945ce44c1843600d446244b793ea2e7217fc2ff0b9912b638d87010d5d12665cb854b172e0d44416447b9faa402c2744467973211ec5f58476889721843c68588854f02240e840778f861602035c07700d60a9a213c3530b21104e0b8854b10be243a1f4cf5b028e1a821eec7490dc50f5638284470ed616ca088c1e103be03da086cb97082a11fc1b9410b825a0434088810f0216066a1e6c12d0c910e9e1a7835c8747089437e439b86a2115a13dc27b17310ac603b806b056100d610d803504b50e660c7825a86cb093c3e58571171d0d6650b885c868b2e2c39f8858866b19645ce4317965a2a6a18ac83d0391024e04985f085972e545028b4b116a257435942b9a016183c174857510261c5a155cb6f172109ee1af887484af3d4c31788310c6e18fc16986090976084e7ec8fc90fd620e4108c9a71ecd083e4c9836f10b906e63a78b90836337645c68b8b1b8a0dbc4c741a18b4612420cdc083065e04a40e84195936626ec5d4414d9732155c3f240b5912a1e02036cb9100da2e24334408d88ce1172043c32b1e5d02065cc8a8503a101f65c7852703a2141404082a880eb2e6456f88a080df1f4418a406d80ea01b45c6808715be2e44338866f064201bc5c5873f0a9201f43e886b10e42179c5ca8a05116a2d2c18b85cc80fb19cc449820280eb203c03a88d113e20d5c5ca4075832a01f428d850700de2e2c5c8865b170e19c4337808706422e4c15c808d171e14641e9840d00ea080c1b287050e0627dc5cb408f8e0a1f5a043cb95016a2e4c5c8865b170e152450283f7010e02740474087816a2e4c2a48b910cb62e1c50283f7032a01f428c8507013a0f4c043807507462e3a043cb910cb62e1c5c9809d032a01f4337867100da2e342a485190a0e143c28d819104f6021c2eb8659172e2e3c0a68364811f01bc5c5806d171a2e3c5c88849032a01f45c98b990cb62e1c33786710e7e1464283850f0a3630741e9807506ca061415480af08f212a404786590e22066a03ac06f17162e4400083510ce62e5c03a8446832b2e4c5c8865b170e03440378b8b00da2e3439f85190a0e143c28d880f025a026432483d7060e01dc03582ab032a0644043820b161e1a7a0bbc8db0ca9023e5cb8b8f090a061422d808f055105665c887cb0ca102d65c88a6f172901ee4d5897280db2e440368b9314de2e52036cb9100da146432d8b87012617c45c7407582ee055c046406d972201d4338866f00da146c60e815d171d01d65c88075013a0d0a036c13f00da05a432c8b9680eb01d403d8549172216345c385190a0e143c28d85690ada30743348159016a2c0c5ca8a050ce219bc06883210cb22e645cb814d0392016c5c7831f0fc2097c39d877d015e068205ac80f00de2e2c2a48b910b1a056403d85190a0e143c28d8c1d172a2e3c18f8b87140a0e141fb87cf07a6103405a8a0511a22b7c45a8b4b0406249c2b987d109ae12e205acb990fc2097c39d8a09016a02bc03483648343095c19c41598a92143c28d84e7041e08445cc82a5172a02a4059ca05073501ee2a48b91113a28145ca40758a922e4403a889d140a2e5203acb91066a056403d8b9100ea139c5cc8a3b147a19ca03ac549101e2e4432d8c1d0a1e141c28c815900f606840d88b9700ea2e5450283850ce20fdc33785b901a20f4c19080b7039200a43a080fd025a0b1a03ac80f183a15b42b48b910a1e141c28c85490166056403d81b9034206c41658b950cb62e5c50283850ce20fdc33785b901a20f4c1908351098e084c225831100e90cd65c3865a85972e5c4fc835107a60fdc5028b9483632e4451b8a350ce5068604e8342832f02741a1415982b228145ca4159827e02cc2a485190a0e143c5c885690ada3074338865b01a219a43378b870362065c5818159064219cc25e8001034214240e4805b0596027403acb99172e1f3c2dc8335058e01d40358832858f2e640e88567104506c65c8806f17161c1433983cd08a502ce2a4806f17162e442fb80b3113a2e4c0d88b910a9217dc44e8b930166196c5c385190a0e28dc5cb809d029a072402d8b910cde19c41908b99039a28945c741b1811a1c140cb414d97260d441fb83d281672e442a4880f0bee196c5c3866f0cd2034428c85070a1e15a42b68c1d0ce612f449d80010db226245c981c913f2016c0a68b03146a28ec0d08b971732139c1a2805b1726196c5c3809d03620c44059832e83631b64068865b07ae01dc06780e503621b7c08782c7098d0d16165839903061f9c067847f08f602fc2e683ed068a074436f803d06b211721cccb99170e1f7c23f80cf0fcd05365c885490ce600044fc866f127605345c9435987921d0219cc7d504890b2e18881310faa0912163c02901f90536283808d057201bc5c581970e0a152428c8b91101e23440a685f70db222741e982c70ce50536046806f1716065c3828b91029a016c0e480010ce505360cb8b910cb62e1c0dc8507011a04fc15c851b00de2e2c38887050a1e2e442b4856d183a1f040a6426f807a1c9a0a6c27b0ce219bc0a68672832f3074283808d027e0ce428d8549101e2e4432d8b8700de2e2c0cb870303220ae443580d1172e146428785690ada2e4432d8b870cd22e545028a6f07ee0d6437341978a922e4432d8b870a0e) (ReplayFast.packedGroup 6 0x27416d4499815e1412194cb8b172e126426d81c886230c4419486de8f6f23f447d840d0f6d1f663398203000210343ec81c891f303141ee485b8c86216a398c68b03161cc247ac68b0e610e6e1cd8b9690ab2d2c5ca40c5818a1152027cb8903a20c3c02781228bd321542f44237971a08dc35dcb8d063e1aea474cb8b0d521cfc424828503a6171419e8581027e1ba422a48a5914a2e72471c58f1885208e2e285808d8b3cbc32186c48f67208c48d478f91a2274a19fc5790e7e0cfa336cfd11fa62afc3368ded1bde146c3c7894f17161ecc46dc6cf1719231646889690a8518165ce853b082e0934543452f8a7e14a403684290a5d13ce4c8891f121a1812167c3fb09e60b3a461cb8d00c213d43cd46e597320d8443a408981120dca25cc4b900061b923e2c7c50b6d12e625c8b948d070c741918adf0bb61a0a10ec3e507be026a10dcb8d043a276410d43fd80c20ff2029c0530d2d151604e8544917f2e2c08d8117159616fc34f48bb86162d2c21c42bb85762e3a40ecb9d16de093440e842917352296214881c87530ea41a54101808a04020f1c1e30c79228e5c68dd906de210a446c739132d21ee4a28961172614fc294c529183a0d1a1d2c063074a0db20d8c1b10bf91cee39d8b8c89bf137c1ac4877916a2b7c45140c1971a2e6412f833b018200d23f2c7e51eb11e765ca88b50f39091e5168246817702ec05b87b690df2e641af848308cd21964ae8b948c4317dc36c87ff0e69187630e8621121a3bf22cac2d70b291e6e5c6818d0f351fc62ae86231dfa10ec3f8485d849a2e3a422c8a512e5210e6f189928b5f16bc5cb483d8c9e34f2256c119023a04dc3e884ac906719a45c846ad84d21ab23c3ca2d11791ade2a589f68d5719bc3388a910f0d0df65c986b70dcd0a3e0108023003a2e5c29c86aa85170a3c145821e813f027c1be482d9696252458f482b9c6a392a412cef1058a26623c7c8a90f1d165e70984930b2d1f9e76e855d1f5a3bc41628efd0c461f9a3c9c54f122a0f4a39dc18104421e4a0c1c4390a462e4c4aa889c80d319bc0cf4035971e063401a873b141201a40c1419580c60cfc5cd40079eb23d6c1f180070329208e0a58924903f2e6438f8074903b2e742ab843890370d3c1a642ed8e3a0bb227bc4f71715204e11487bb17151d960e584bd0ec91c067ac83e31eb516ee38085ba8f9b2e743e888bc8f23018c134879104b516be2d78c490b751d9e38887668c03108c5ce88bd16d225743e645ff8bfe124c30047e9854a0ab40348662873320d420083988fcf3c4c4d147e5832a3d6a3d5cb990f561c7c03a845c8fc309a4264472b95961c4439547df91de23b42d8453584622e9a0bec3210a69058e0b1817c8a4b2b2c29246eb9716212437546ad89961ab422c416d972e14e44a987df06e605b40e847df972e0d4c4cf47d78e221a7a3eac06d0ca91f3e45e8b988f9b19e45cc47c5989e16d23e1c9f115251f065c681cd00b617423dccb9d08f22e5418588ba8f5f13fc213802108351eae55989d080bb018c02e805b06f62e323cbcb9b0b4611623cac8b50ba91e4e5c6821b178608723c7c6d5121608ea24fc49f0ef11e1e0e588ad11e913062d2800306b1060e260818303a11e06374826909911d4e3a98b9c8edb196441f44fb8dd213ea3b2c7f901691d8e19088bc8eaf2e744ab8a7a8ea71964597830c884f13fc213474989aa22ba01bc22500aa04bc022803700f11d0e27084ed174d173e32a84c904d2173a398c1c900a624822b5cb9706a215aa394cb9d12a229ea392c9e711f11c6e1a9817507a11c3e5ce8539082e2a1a17bcb990aae105c40642139e6e3d4c31788310c6e084c17b46fd930e0a9229acb4b0a6a31542d346f58ce22e42371cf3704ad1b6e0fc86c593923d8a360c5e109151ade1a889da8d5f093c3e585f88d572e5c20b84268d431ffc4ee80d113e2106a213cb9703a2159c213469f97161a242d8469b861603245c7469397360e0439846559736139c21484c88c7b0c7c030821e89bb155c26e4635972e135427f441b970e0c3c20d81d08c672e44334460f971a139c39245f9860a1b12133c26504ce168a266c1b5099906c616b81b08beb18d43948b8a866f0cdc5ce430b86162e645a88b948be3124c5c745ed863a0c8a059c0a901662e52131c2631bda05043ae8dc71b8a2fe46f7457b973a2e445b4857a809301245c5444b8f1e112a26ec4dd1739042e08c8aa680bf017c5c64105820a042a173c2e7135517765cc8b8f030a0aa405786cc80f70b9c03d45d793f62e6a2e8ca2517190b461688b888b732abc5c64543945e150a05aca2f016916ce45f8b9a8b5329445c6442f885e2e3229bc65b172110ce32d8b90831310cc0c443f587ea14da172c2e51721163656e893c8b13251c4a04575886609943a94439973a10e4291430d973a16a463883b081270ed4049406f8e9601ba11fc30d047d10862108a468ae327cc5c8454992ae1b021f4c24b11d1069e1c081a68207046c081435987d23d62107c20f06b114d64218b9c8957046c09b8b9d169612aa28dc01d003208ea28cc023003e08ea05ec0b9017a11c2287c04701ed141e18f879687bb116c1ee82048a0321dc5c844cb973611645f884ca89f30bc47b08f6306563cbc32044f790a20d12274ca2d1085137e0fb85a48363)) (q (ReplayFast.packedGroup 6 0x195e0fc84c11ec118ae4c986b90225187617489650e2917fe4bf86b9090d08be33181d1045e02ea215c42b06c21bfa2fecb9909ca119a2facb8f0cea286227ec06109f917ae5178a31172219ca2f3cb9d04ce1c3a123cb8b1596091a1d7c2f90b9d0eb65298b8a86970d2c1d7852686970d2c1d645d789c61ce22e7c557049a14ba123c5bf048d1726502878e8b830aec2e045bb9c4e25fa20bc4e714b10d064c286390c7e0b4c30484bb1fb23f247df8417068116b65c78e29092616ae71889ea8b3b394c5c58dc506de1d74421820c8227044c4c9893510e2273a2c5c1b71bc624d44518dc7139d161623589811b8e0dbc46d8dc48407184c101420d899a138c30a873904190e665188398838b06dc0e2457d9e2a24da2b1cf151271157678a858a8a87161448f42d585aa18aa294c6570c39147632b8efe8a23157430e44f18aba3bfa166ce49059913b6724897284c7098c70f44e984c63882005c263001505060a08e1e89c7050471044cd8282002a256c5f50b91121e2fa85fc88d717d470e42d785ae1672177c2d705dd044e089859c889721a422540c181822e3a01ac03517190b9e17385fe88b7073c2b1417d82fa2e72029c0531735103643d8b9c87fb1d8c5ce43cd8e362e4a0d0cb6f0f8505560d08b9a826f0b9c0aa410b826e042a1d2c3fd17190e0e2748b9c86731e1c5ce4317862e2e72199c7d517350c46596879285ff2cec2d6412b82561d5a176c26907490b6e2948b9c851b28dc256428794620bb2138c8cf0a85083e5378b928327394c16b82ef028205dc1078192837f2e246a9813508d502d646a895b0169064e0c981be848f2e2c42487d68407185410141bf84c206fc4cb420d932e0982101c88d04c106fe7108738837b2e3c71484930c2d06de08982ee83572e3c71484931055064e0058e210c2905de5c48d53026a0712093c2631c26002c70f8614823f1f145c5410f973210544374105972a22d417f40f396de1a4c39e40bb91162e2a018c0310cb62e1a048c37917522b54492408b8e42111a037c8e511e61422019c24d13ed00c65ca885500de00c45b4895d140a15cc1018a9313e2043c0688b9500de02ec32d895d10aa15cc3348b890062080c2068b69140a2a4c4f8896f020a02445c981a50ce6000454882cb173622d404580f3048e0274019410f92de1034373403392de2e4c29c840d1712107438d84f107a20f8c1f680331106134c26788e711d22e344fc8311021e018c0308922821f2e345c48259010613b43bc403397120744187800301fa074c0198a9904b22e3418f8b8e81e71484289806f172a257442a85730062080c5b48a05152625bc5c9853913e210343ce80a90cd22e2432d8b9b083a22d404580d1013a1cbc38d84f107c60fb4079801b00f903ce0e8830f00721c9c180803d0066283c3ec812704b203cc36f4105972614e418388490c220f3438d83d3007214843774091812225745ca40bb972a25745c5809180de2e6c26a8031083a2e5445a806d011621545b486690cde19c450286731522080c5c483210002103434587e10122093c3e585f911262e4a048c0910f0a297c1ed8a57124a239c1c24031973601bc20e8b95116a022c42a80d10232047409b87d1147a2da4334895d140a02443c28193172a25743ce80a90fa2046408e8b690f0a15cc5028a3d03ca107445a806d11a20d5c4f889710176168c0d581e516d22e544ae8a050ae61e74054841d00da23444f887d1023204743c28971036e06fc05d85a3172606f45c48a3d059622d43a286b102a60c743418ad515b60c8c4448063023e05dc082803113f20be41a886e6820b043c56d82690fc21e0426a810506660014262882303a506ae5c584d5036a1f840a9871d0b9d064e5c68adf0d1a042c39087bf027e29843768487032606ac22d85e70fb505de453825881772e543e88119023a1e1451e8091083a22d403680bb02ee2e4c20e806d067222641a886e682ef054c1068b8b0e8a175c5c48061172622641a8866b07a60e74308811e82a71ecc0a940bb947a1f4420e806d0e3a02ec0e786ad08e60a3205dc71d147a107403686b10b7a2e2c0c984d5099a0e0a037cb6900dd023e5c68adf0bd60a1c0e9406f972e2e5445a8b9b01162154068808f0cd225742b9879d015201bc1268b8e80df283c5c48a0512ba19c4036813703ca15f44408b930a9e245452d83f700de2e3405d851d0a2215941eb805b02ea286a05dca050dd222d420f88dd0b460d5c47680bb124a27e43f0408f972e2e54047888f0fa61f440bb408f97260b6c04e853f10aa2e544ae879d015219a45c482cb0ce219bc5cb8a2d116a2314468808f141e1a241c485bd04e21ac40378b8f031e074c18e8b8d063e171427187b686731cdc56f89f917190b6e5c58b93172e28b45ca80d105b6046409b81e50cb6257444082cb140a23442a7891507ee147c021804705f21edc3c9892f063a103433d85ba85b72e5c5ca88b512ba283a0eec09d0a7e077212cc26b0bee0ce20eec25905b502462a78873105a2e4a045cb95140a2e540458b9312922da442a81dd0ce223442848573012225bc3c287d104050afe5c48061134102462b989710a11022e5ca8a05172a22d45ca895d001a004c17c885501a216ac054808a802b0054006898d0121040615f830502d60744187810091f7) (ReplayFast.packedGroup 6 0x19a21d5ce53171e38a4198ce3105e3124c46342d5827e02ea15cc79303f10a865c88a6f17290a765c8865a8533205438740ed9722196c0768b94823b04745c740ed971e070c6e2875d1716073445184e3171a0dbc6ec8d3d0b2a2604483800b0c2a394c4cb82e3170e013c0168027037217cc5c48d53026a2e642ab8d3d170e2e445cb841d17160dbc7298dc500f614a4076886717120474773851d087a0a64406810f061e2da41c289f10e4d0a666e28b8b06de34f4729807b1722219c08e8ee71eda2da45cb8b9907863f047d78ef11df20b14537838513221e3c2b18f531fc218bc1088831107218dc3f58fc91fb212ec1db82d312fa0bd42a38fb303f21c4c36240ed92ba2e445b48b970f8603b42c78a0505e229bc5c9419d940a0fda076cb87049a14ec4fb895d17222da40ea8389161e03b45c8866881db2e2407689f111b20d5a076cb870e4e0c3c087829c809f070c0e68b8d173a2e445b482b90372013c2c780ed0ce606745c88b9d16d2013c72981c3171607346e2875d1146138c5c68739132e08346ec87f51aa60dbc29b8d3d17122e1c09a807b0a522e3c08e8ee70a3a10f480581d51fc20a643ec8b9485332e445ca8b9717320f0c7d78f6d14de3cbc76e8780833b2e2c56583d482ff05fc40641038efa0e82076ce5303862e2c0e68dc50eba228c2718b8d173a2e4439c8997041a37643fa8d5306de14dc69e8b89170e04d403d8529171e0474773851d087a03b451d8a35172e3ebc7f08b9907862e745b4900b172a3db45378f2f1dba1e02076ce5303862e2c0e68dc50eba228c2718b8d0e72265c1068dd90fea354c1b7804f0a6e34f45c48b87026a01ec2948b8f023a3b9c28e843d03aa2e745c887f51aa60dbc29b8d3d1ca62e245c3813500f63b9c8058b950fb222b45cc8b6908a6040c5cb8faf1fc23cbc1e18edd1eda1e02027cb91173a0754027838911b2073c5ca40eb97162b2c42c86a91516074a027cfaf172e394c0e18b8b039a37143ae88a309c62e345ce8b9116d20ae439c8997041a1f2c6ec81b90fea354c4e7836f1302384c3738529171e124c714897f11ee3b9c28e843d03aa0e244b4824f1712402c016802b004e235432d8b871a7a04d410b875f0d8604b42a18549009e06747f080eb01da24041d589910ac60a6451d88d50b122e5214ccf2f1e6e3db476e8f5304220b5431782e1100106765c88b9d16d21fd45c48b8f049e07541c487cb172e196c5c38027005600b44b488d50ebe28ec30885891729013e5c38b970f9607541c489690fa21f4c1278b6917162e6408784e5172a013c32b81f702de1adc57b819d0e2a2e4c32988d3017626b4150829906621c62308cb930d6e0c3c1a9872f172a05d45a585728a9323544b48b690bee1b645ca850913ce19745c9854b0d6e0c3c08783cd169622c42e645439ca62e445ce87cb039a37640e18dc516d22e343fa8d53139e2e2c1b7875d1146260470986e7171e124c714897f11ee3b9c5c4865b170e04d469e821709c61ce44cb851d1de2150c2b1820d0a5210f416289031e723d4c31781d51fc23ebc5cb838920161b0c09689851eda1d8c41885491e5e2002087cb9909ca043a15ccb911016070c5c58b91005a009c0ea82b9173a2da45ca895d140a0bc45c9866f0e510bc6428882b170d0ae6013802d03862e2c5c88b9d16d218440e18b8b172221445c38b9d005a009c4a88b95140a0ae44158f2c85732e541958f431046394c5c881c31716212470981cd1b8a1d744518e1b171a0dbc6ec88511a7a165437384e30e72265c2f98a8f1dce147479b8f4d1ec21d5c7d78e53038637143ae8b8b039a228c2718b911092384c39c89970406386c5c6836f1bb2214469e85950dce14a45ce8b690be62a3c773851d087a2e541958f430c4e0b8417882b91eda07e2308cb930c22282c4f88385172920ae30883f71415208e7298b9103862e2c4248e13039a37143ae88a31c362e341b78dd910a234f42ca86e70be62a3c77389a485732e5c7f082b890033ebc5cb87930c8607e47b38fb313391f865c3812d14211f3e21184150f9d1f6e45c88ca8fb32e441fe866e8ec32e443344625813a1d82029cedd0b3218942be821280272e6c009800f0376014a300c41d0c011f5e4248a328edb1db45ce40678042007c00c8307109221440338b86827304e411d44f19dca13c227ec06309f91f56182817109aa1f160da8800823b2e1c5c481351a7a354c7298b8b06de371471482c08217047408c8681021514962928b968f872e445b481588f7f2e2c4248a988f731ba4457415d801e19d40ae47b79dce166238dc71b17291ece26a891c8a4725544a885228f27216c362478f9e6e279c797447d89ce11f20e7c89510ad06e60e781b917191e1e7e88abd1fa510f64ef843d0ab91e1616b88a31b8d1b461b789cf12fd0ad615a86d08f031664312857d1e6e1d8a38ac71503a1162e6ec858a8ec73f0412b47579eca3d4439bc9cb0afa10f64868ef881972e240538061061e032c21e46e38afa1b8a38ec73f0af21e6a32bcb99082a043c2b381d1030a0bdc40687b91252093c3e58a8085af0b5c4c9893510e2165224bc4970cad1c6e50281528e2b2a7c54e40778b8a01da377c8f7047625fa373c4a7118e13b4356c4930b751a367a8862f106208447a6825710723f447e9861d1566))))) (q (q (q (ReplayFast.packedGroup 6 0x4a42118f43173216248068271116a28145c58fe110922b2c38881430afa22fc69e8b8700c60c2c109814b04d212cc21e803b12be011c34f414b85de13346e282d709c6185423589071dba186c6ed85951eda2e64258814b0b4a16ac3f34129880e20541fb850913da278c2d58129173222d45c585a3074a084c41b8b4f168a011c11241298fce3d6426f83bd069102a669e82ef1b8a0b5c2718b87171204d46a9846b120e0c7c0498b8b10922e647a18589201a22d450288d11bb61654266861515963db445d817704aa0ecc40a89f90a121e7405481791dba16ac30d8b891fc212c42d487f30fce04a426f42558a7e14b211fc4d3039d089626285b48427018c2778919149505e613485c302a623bc0bc4177954216242778177039a160a0bbcaa101261e5a0a5cb8b10921b2c4098a0d0e8a16d43fc806e805f2e540da86cf171e3db47978b93015e2e6469e82ef099a2e1c0318589201a0b144688a05116a3f84729802f0006052c2ed85d90b86376c2588b8902ee291411080930b52264c4c0835909c6241c30a899704c2084c20e84350be63d0c3f34213836a12c47f0900d09921e5c26a81ef04a900be5c38b8f1ca602bc5cc8fe104e20b142c4900d0d9e3db47978b930a163efc69e82ef099a00bc20e8435086e3eb43348b891aa605dc09a80930be6264c2b28ef109c6075430a88d71dba0e54311843b0bae265c47089cb0426264477c8ee5066227842cd8dc71bb621243c6877f11c500be0578b991fc222d41628589201a06d43678b8f1eda3cbc5c98d3d05de13345c38063117610e42a885551e8619a45c4817701260c7c4c98e5309c61854223826909de13844508ef10f1206646ed859f044a29141ac8981120e265c13086230876189c19889d513963d447b2883905e61a8c11f8425094a0d0c3bc8815005e0962223c31f1fc22e6445a81b50a163efc2648edd09aa3eb42238ef10b32169426f881f0b25111e26481e30f2d0aa64248acb0d121d9a0e7c77904b102be5cd8b8f0aae2e1c2148523171e22945ca88d116d21f2c21484e7171e06342ab806306ae19a431881cf0ce627c45c48a430ff62864154831f014a02bc0e884171716027422387ad0331148e5c98523113a28145ca462f8dd21952253c4a705e118ae2798f368c23378c3154215958e16020ccc063031e1e2410a417b82f606622e1c26909de2492138c95b04e109567788edd17322e5c2858fad1e863efc6e382550eba166472941e3830e078c2e145f38126295a2e9c7cb17390cc67148331171d16b623586b9130116ae0db85d70ac61b3c6e2846b0b5916662eb820d132e1fc2252c41d094916263e58b690c6115f65c587750f31158e4c085ac8383070444b446d9c620bc2205cf2f13950cbe4c8856282f32e2c3848179081616d4409846d065e2e6413487948a9327f4040454785e211ac71843d593aa0f522a1cf5907d63d6a1ffcee507fd14d67ac8f5b09be0fac1f185348663260419844db9302129a261c3e7047512960d7873c887b2e6435985d28293386c2d541438292050c2da43ff8a3a1cda109cf2f04250d0e5cd841d09850a5e14b82da85eb25f47f082f4868328c441a427594621a12122cb89014a04b412241c393e227720cbc2b10ff903b65c7852714d9014e46781ce809f2e2c0e4868b09b500b65c7831f140500ae5c78e2909261292008c1c3171607345c680ed087a00ac7f0804f1722019c80687611ca637143ae88a309c61ce44cb8dd9001618541718547053a14a42a48f2f08762e5c2a185391e862e5420e8faf1eda0d040088edd0cb63b9408e851d134a166479b85631ea608447a6862f05c220e43f587171f6607e47b08f591eb60f144db89bd11d100462a1843d009e07345c68b9103862e2c0158a8d172e03b40338f6d032e3f8480687611712394c6e2875d1146138c39c89971bb2002c30a82e30a8e0a7429485491e5e10ec20e8faf005a009c008800f0cb6047439382950e823b9c0968275130a14740298edd134a3efc2cc86e286832e441a1406780622e42029cb8f172e14e42ab88790ea100ae5c78b910cd22e442a181c31716065c5cb804f0a72093415a81b9004e00ac01681cd171a37647298dc50eba228c2718739132e3ebc076843d0a8e0a742a48f2f00161854171852908762e547a1857d00ce0b1408e8ee70a3a272c7a8862f17122e1c20e8031201a3f847b688310b121b0c187898506b20d4c7b288390fd60d0425783ff1f7e014a2c4cfaf049a3db48068b8701fa048c2fb89a51e6e1a347df8557081a0fda033cb911716065c29c824d056a2e1c00c802103ea019c15b883303222e2408e80bb067a0c3c3fe8ee70f3e110c07e851d11220ee44e58f6d134a173c79b8fbf006240347f082568afb2e4432d4549972229bc5ca45438a862e422a3c9cf0fea354a2a1cb9514de2e4a21ecb9118850f56391857c8543124c404429d86de26041d540ed9eda3f841508f2f1ca6070c6e2875d1716073445184e3171a0dbc6ec829d1a7a16544c08907132e002c30a82e3075614a421d80ed201a3f045cc8f43172e0b147298dc50eba2e2c45184e3171a0dbc6ec8d3d0b2a2604483899707863ebc5c883d50a3a3b7477243d593963d4431788310c6e19fc7ec8fc90fd620e41088f3707aa3b7477243d5971a2e446ec89a5023a) (q (ReplayFast.packedGroup 6 0x12b2095c11b025504f616b846a81ff2e2c26f85c517162e5c20a8f591eb6051c26f83591366159c09e80ff0b0205bc0f6c6e906e50176198805c83d7049412285f7047107a66a98dc5022634f42a341e78c0620920f1c12900f507161f4837c83330c140b88097812e06620d9cb89025e015412c4199849a14ec4b54177973213d42a4415186a219d207fcf591eb616944dd84d081c707144c940b7973210c4372405986461e444924037836a0c7c01b402f973601645ca802f080202d433940af89de06bc2d185b2805f19a401780b7171e038c5c780b7005e02bc5ca8b9d0f962cbc4ae830d0bde28dc33940e39732139c0c681b5171218f4110831f00c2069c214887504f61b9420b80cb0cea029452b812103c60e4446040af9732139c0da8b9516d22dbc5ce874908e618bc057842911ba2e4c12f8b3d113e25144f3869102a102de5cc84e700b200bc5ca8a0511a219a40688c430ce219bc5c484c508522e3c0c6855704be0cec18f87fb0efa0e8449882ff138202dc4688b95140a2e6421484e706761df41d0818d0aae1fec5c4831f04be29bc5c981b501b21e2c3bb8ae5064e094c18e81f5082e074402d80950aea0eba05bc91b00c6091420b405980b22e24334405d9dca09ca02ccb9b172a0e0401781b5171e0c7c5ca81990b122e74049805d00b21cec27781a715420e942d18a570aca0be440d81d1061e026432d84c703d6079c07f80d080bb00bc5c78b95033216245ce8e530126403405a850b036a0c7c6218ddb0d9e3db477882c50cb6281453788d1116a34f47978fe105de378c4c985d7041a265c311843b044a3efc33480d10ce629140f2833104e2017434a82ed0b86111c2cf8245126212d44e081770366074441282f903920d3c79b831504ae02fc7d685390cc101760178b8f172a06642c48b9d1ca61b3c6ed8c430cb634f41778de3132619a45228331016a19cc0f288d10cde19c434088d71aa6034404982251f7e29bc79788b5140a40340da831f026a3db42dc859306b207e46e38acb0d121ac413a8399031e018c02e864b06460db40ca8565039208a411381ef03da07a44988a7703ea0aa426384c90c9a198c47580b7017215b42b487790b5e08742a8849d01c609420fccef1058a0bbc3678ddb1bc6264c10686230876175c4cb82710c5238a47f082c11dce209479b8f53042220e4240861d087a07e21c0ca6f17250d0650289dc850f19a4068887c84e7209479b4225972a16245ce831f0f8210a41394199972a310c5c78b990cde1f0418f8671098a024c2148272832b281446885ec805f2e2c4248711117e2e54621802f032a1cfc05d87a70332100405a8672833306645cd8a5517262e3c1178b890ec10666262866e832b2e54112828717162e540ca80b503321d14339419997162e6c0178a5517262e3c0498aa10b46310c4248711117e2e540ca80b511ae141c56580bb0b62011c0a1856505f2072440d81990ce50a1e5c48668844b2e744ae8224845f2e6421486e5031a13bc04989f90c790666030842f01a213bc1a0818f046e15c416881d0832b2e6c0178a5517262e3c2528b890cd1050e03081cd070229aa017cc4317362e2c4248711117e2b2c5ca8a0511a219bc262802f0e7e15f424580bb17321ddc273842912361df419d8b8e805f310c5ca866f1716212438888bf096602d446b86890ae22e2c424871118862e54468866f096602d434480bb117e235c5cd8acb0cb6072c1a08b8f1ca6141c50288b502860a1c2d28dc51a7a0b5c3ae84e30e7238a40f28589201a376c2ca84cd0c2a29bc7978b93058a3bc47f08f6d1712354c09a80930b560b8c311843b09b2063c5ca88b50e222124273842915121f0411b891b0d4e0be40e4802f032a06640fa84bf074e08ba26ccfbf029609c43148edd1dca209479b8f53042220e424089a90c3913165ce87cb0ea512ce3348b8f17322e6c5c487c1172a29bc5c98093063e10a41394143925e050c49140af973a2e6c5cc8429114a1a4c05744a597321f0455080931732199437281c888db118450f81d0888f196c017443d9ec23d0c7a64273971e155c2e783b3171e093417c867d030e09cc1564437972e0d4c53c845c837b002c0de415d886e057221ccedd1de20b144e6443583961a242df83a314821602212c3f511ed101e69e8a4487eb2e2409a8d53148a17fa1a4cb6f0ca90d0e4f0865a85ff24c449789c10df103665b080d8857713641fa414b85de378c0a5859b0b5a11b2094c6d5115204a212ec25d0f0e2ea2138cef113aa05e20d4cee71df206a2130c2c51205095671f82bb1c7908fe09d813d112108965ce8b2f0f962da41d885ef146e19ca109cb99173a122433c830b0ff505e616289ca82ef3b74772414b942a0b5a094c887047500be017824d171d03664f682fe815f1b9433a40a989ce06d410f402f97362e545378b95005e2e2c0578b9911a2212456587110afa22fc5c78b93170e018c2c48a05116a09c446b86691712024c18f80a90c02109429888bb087205dc1d988150aaa27e42848179096216a426487f301b208fa054cd3d05de00bc6e282d709c62e1c3348b89026a354c2358907171e0c7c5c9809317161c4442480af17322b2c0a18f430b1240345028fe111a215f46ed8595099a18547b68f2f00c602a421a84370aca27e43f98edd0c36) (ReplayFast.packedGroup 6 0x2fe5c4831f04ca19d43f9805b048902b649883a0811309cc25d8fd911fe20e428184390bae265a038c13d0755016645a835909be0604497805880bb2e24044812d005e2e5c5c98b9d0a722e6c5c78b9511a20c7c0498a05007e22d402e83510ce20344122805b039219d40f282db0ff20c2c1fb825880bb3d0c5c9808903ea006476e8f2f1de20b145cd8b9d171e00bc5cb8539083a2a8c5ca865b1a7a064c311843b1aa62e2409a80e311a2394c18f808d1f7e281401f8f6d1f5e01c41fb895b0ce2034446b82451fc208bc0318ddb06460654522892f0daa110c0e289970872017421740899dba3cbc77882c517362e745c7802f172e2e4c29c841d0a5a2a8c32d8d3d0326188c21d8d53036e2e2409a80e309c6394c2b4856d012602347df803f1eda3ebc7a180bf1fc2022426784a909aa1ba46e2813d120e265c21c80ad1fa21b844c2849f00aa0a2c5ce8b950cde281442480c701c226f4067824f0f8e0b6c2ac895b0ff210d443b84b0815b04f4797842f1e6e20941d58ee4811300bc5c98b9b007e02345c78b89172e2e7429c841d1fc23cbc7df808900020d44330845d1106031c07081d1061e015406787c70ce502260178b93173602345c78b89063e2e5c5ce8539083a2a8c049852d0ada3f847a18edd1e5e3bc4162865b1a7a064c311843b1aa604d40718e530ad23efc7b68faf01a2034c5ca8b89005e2e5c5c98b9d0a722e6c20e8b8f154614b401f8093063e02342b680bf0ce203447f0865b1f7e22d4797826b06a60f141e4821b049e1f1c16d830b02a2234450288b503ee02243608adf015905460a881d08437234418f8b95140a22d4017822f01a202240e8830f008203f410d803d126509ae5ce802f172e10745ca8b89063e22d422e8883018e03840e8830f00aa033c12787c705b60c2c33880d102a1034e7ac86610c4e20c40e289970872140c41c88ff0c7609ec169827309763f6436e8fd11fa6126c4c28fb3088a128424f80550eb205741358f4d03923cdc71488251dca07a44e080d306050a2e21f8660815b1fe438d40898302086c0568088838b06dc2eb41518ff206ca067c23b1e863b7477882c5173a00bc5cb841d0a5a2a8c5ca865b1a7a064c311843b1aa606dc5c4813501c6138c729856d063e3db47d7822f1bb629142c28907132e10e4068826b019e100c19884051dca0fc441283ef1e6e26f4370842e817f2e245c98b97039a12fc25789f906a219ac3308883017e0a440e8830f06d6015420481c507e6100c068812281731ae4421408d972a00fc5c48b9d005e2e6c5c98849171e024c0468815076602e412786750f821cfc158837a817327e42ab818d063e139c5ca8a05116a212446880590a1223b447388ef01721cfc1bd8775005a0ab4031858105160a3c3f440b9940a22d43e085d10392018c0f2815106d902365ce8b8f0aae2e245c98093173600bc5cb841d007e14e4387852d049e099405c8b9713f212fc257808c81732a8c3d8818d063e2e5450288b511a219bc02c822f0f82174405c81c900c607d4000836d063a1a240e58a7f0d6102e60c6831f09ce2e5c23087c10c1e159c0e4847d073602e41a8835d054d0ac63c6821c845f0dec3c68650845709cc169415194fe1aaa046c351011a19aa01fcb89173a00bc5cb8b9b083a2e4c29c8b951732139c01f87450e8e15e439f87f9171e0c7c0c6855704be11843e08567140a0fdc04c815107660be433a815d056211141e8415197262e7429c870f02a201c205bc535000608aa01fcb9917122e740178b9717362e4c4248b8f086202dc252822f0f4e111c01f8b89014a0b4406685f4807f08bc03080b71732139c0c6841d0aae1fec18f8177082e00fc05d8143027e057417c4447973a024c05b89f91732155c18f841d0e1e179c33a80d1050e111a218cb9b173a2e245c98b8f012611ac1d989f91e8620545ca8a051de200bc5cb8b9909ce107412f848506761df40c685570ff6394c1e18fc11aa606dc09a8f6d10923cbc7d7865b11a20b1469e84310a12138c17f8edd072a188c21d8fe1074600640a383490c4e3714418813d0c6e241c13d89970872140c41c88ff1fb212ec13982dd16de0b4a1d1cb9909ce06343fd831f058e11b402a83a1043e23b447783a288d700bc5cb8b8f0c0a2e621a4c4d506921a82223c90902ed10be1a78f4d10620df4217443d972e159c0e880830a9a12bc1b9443181c634f432d40e382261ae4071442f8c6e20e44b34259972617343598259036610bc5c9809907da0f62217c06312460c740fb81d107ce068a206c63b08190ede1db842b8c760e641e18fbe87d73ecc1c043e99de20b14311422b9eb23d6c1ac83eb07c608aa1a5c34f1e9a20c41a5863710720bb447f82d31fb20fa2206c2ed1fb20b741f4c4bb05510ea63238fd685d30ba431c43a785d23f2a1ccc7eb0c710e063f58fca86fb3d4c7b3434f9ea218b21a5cf511ecd0c9e309861685ff133430a400b80161852176d00b0c7d0aee805860a8553402c304427ba01a18fa13ad00d0c1509ce806860884af2da45ce4213896e084a079cb6901e507ae43e81ea84a706d43a442518f662e5a123c41d0f9d08e63128b9280ef01dc5c54117822e091a114c3a90695089e32d8b90844b257420642218ad20aea10ec8e31721084637e8b8e83f310ac5cc41ef827a))) (q (q (ReplayFast.packedGroup 6 0x1245cc8fe11eda28144ae84e71e860f0c7e08f2f1de20b1432d8d3d0326188c21d8e53026a354c0718faf0a82122459280510ace119c3be85cd0d6607144cb8439069e20c431b82ed05a60aa425d8fd911fe20e42818f5906b20eec4db86351106115c47484af1529012e7298d53036e2e2409a8005172a196c69e80e309c62e6c5cc8b8f005e2e5c42487cb048e2da4283803f0092094c6e2813d120e265c7f08f6d1e860f0c7e08f2f1de20b140c9862308763ebc038827106963cdc4128edd1dc901265cc818d09ce28145c4895d16d22344068865b17260fdc04988990a260cec12f89f9070a1fec083877d090a0da4187804b009a006404c8245069203f402d8048809b2e64273818d0ff611b439f83a2807f00145b487b1172a257401f804d0cde05f2026c03f1ca600143e58b69171e141c5c481351aa62e5432d8d3d01c628144ae8b9307ee00bc5cb8b9b048e08040db8f2f17323f040c68f6d070a278c7f0804d06162d245a18a43104238a42eb89971e86020c035404d80b22e4c0028b8917362e3c01f8b990f962da42838b95140a2574068865b07ee122459280510112007c0108099024a04b43248245083603f407480e700b601242bd804d0afd02263e58b69172a25740178b97172615045cc84e71712281446880d107ee091c2b3846714861df42a9855b04b204cc09886df0fb501ae2b3809900d60f62041c4e7005e2e5c1e18ef1058a34f40c986230876394c4688b95140a2e2409a8d5310923ebc01b80551b8a07a438e8271043a0d2c2258f371bb6079a028c4e7171200dc02840599ca6354c0db8b89026a001432d8d3d01c6138c5cd8b99005e2e5c5c7803f04a6371409e8907132e3f847b68ef1058a064c3118f2f1c5207a41388b69005e2e5c5cc83c31f823cbc21d8faf1e860d2c79b88251dba3b92028c18d0f9621242838b95140a2e244ae88d101a2080402a81b30e3a22b410e867308961c0c11b80ba807f00145c78b93173600c42e78b98800b19a45c48059171e0c7c143808d005e2e5c5c98849173a2e6c5c48059171e024c04484ef007e107429c8b95016e1f1c3e484bd010620541d980d30e7e02bc07087a70c7a06040c3834105f2168c3f989e313da050c0288a21140a011c0e8858d06ee00141a983c70fba1f8c4748207168a26e40fe4083816e1f243e3824f011a00bc5cb8b9310922e745cd8b8900b22e3c049803f083a14e429685e305b615a418585510106026c0008672813700bc5cb841d015e1cfc3e487c717120c7c03084ef10922e5404d81871452057204dcb890b4607243f98a21098e07542fd84cf0ff222c40e7408397120c7c03084ef1726168404183a504b6168c1518a2102420fe404d80ad0002206c21a40ad8fe602b45c4831f088210dc0cd40b7811a2e745c48b93171e024c5cd8059005e2e5c20e8849016e034c39f80af01c21dcc10e40b7811a00bc5cb8b9310922e745cd8b8900b22e3c049808909de107405b873f0ca21dcc05780bb027e1c0c339800102ba168c06781c8816f00bc5cb8b93173a14e45cd805909de2e240308b8f063e023420e852d1ca615a42b68849012602247a18d53036e3db47978faf172a376c2e885a101060e940de8fbf0b4628847f080af098e371476e84cf02260d0c1ca80b70bae265c288843b0c4e20c4056881b061e08ec0e8833104620ffc281883911fe18ec13d82d304e612ec7ec846f07f2048c06840e18766024c27780bb027e057417c85a3019d034e5ce8b93076602340178b9710922e6c5c48059171e024c0448f43063e01842778d53036e04d47b68f2f1f5e2e542e885a101063efc17c85a30fe617cc0288dc51dba0d644c281130cb6138c69e82ff027a241c30d8fe11ca6265c288843b0c4e20c431b827b05a609cc25d8fd911fe20e428183ff1c5207a2067ca210286011c2c040ad8b462e4c5cb87f30392050c028804703a20d4c0d180c707ca0f7c22b86df027e08cc08f408d805e2e5c5c98b9d17362e2402c8b8f01260c7c20e8539039a071c4fc82f90e7a168c1a884af1036220c0468b9b037221240da802f17262e5c5ce8b89171e024c4fc8351083a14e40e681c70e7a12bc22a813f0176220c02c82f90b46206c187800100c213bc05687c70ce502b65c4845b01a21dcc220823705460a5a046c1d1050d022618f806109de107407980af002e071c0c38aa102ba087c39f8a2680bb0e0436e84bb04e60edc169405997362e745c48b93171e024c02e83b313f22e54502881507ee0c7c01f88b5005e2e5c20e865b11a2142402c8019003e00840fa8099025a02fc0448b9316de22ec2b983ed0ff9022606886a103d6091407e826915be018c02d80470646065417c88ed0e12061c067811e80b32e2401f8b95116a28145c7805d11a220542848edd1aa606dc09a802f0cb634f407184e305fe0b147a1831f011a3efc7788f6d1e5e3ebc62180d11fc201640d98e290bae186c311843b1ca6265c21c808911a2281445a8a7514e629f4492884f11ce1aaa044cfd3085e3cdc4128ee503d2052c4e080ad1bb501664688c43172a00fc0178b97173a2e6c5c78b891726024c18f805d076627e47f08a051aa604d432d8d3d01c60b147a1808d1f7e3bc40db8f6d1e5e3ebc4c280591ca6064c311843b0c4e20c431b827b01120b4a067c7bb0c95) (ReplayFast.packedGroup 6 0x3d340ea8087064104960418dd9171a166c0924333940a23444f3894513b90c8e6a9858b1bb22e345228125824a1c344b643218d9206e47ea82f505a50c762e28a4c860720540ce42ed967a279c44f861e85ab0b1423a42cd8106162c69e864f1aa50afe2c58dd9171a2e2c6e2836f139e25b215dc6f5064104a61aa8452807f0b147978979007d016e6e2875d1716140c1188f591eb6051c36b89bd0252016a116c22d03a10ac61b08a5684b33bc44ea8258854f266c31d81bf05a60aa414cc1d503fa026c36442979faa026c1d442919e9a0df441c82f30eb20ba44cd822a851723fc0ea409b81363eba005c26300150a16274800a84f701742744275842613a2135c4db05e216ec27642619e860602118c50301c20cac1184181830203847a684f884bf281c2c6425b940a21da12cc2c5035108de778897b046d094e0d68a6307fe3d647ad814709860cc20d7c7b70c55066e0cd88b7035d02de77880b6848b0f0c7df86c8847f23fc31d81c505a609cc0ea81fd1fa61b4c24b86c882cb05941d7422b83aa079c1154237858a0cba119c2c512ed08c67978976845f1b240fe421b9e8606ba10bc2ef01c6138c09e899707fe140c0708f591eb6051c4bb89bd025214f43db40b989b602e20f1c2ef01c6138c17f813d0c36265c2888a63035a3d647ad814707fe26f40f140899c26022210ac1370eb63b9c10b40d38036007c069405d85de017404142138b1606dc30842079fb60aea100cfdb04e907f67ed8a1283df3f6415d41e79fb209d20eacfd91425073e7da8fc4838f3b9c28e41c59fc209ea0dfcfe105d906e67f086068367277c1a741af8aba0d3a0d6c43b069d06a64ef862683371574314413d827a241a0cac981120d061e2798f388303264479c41558a1e2e1a065c0cb171502260aa80888093006402440078a86001a0becb4b0d3505760df8b891aa604d409e41178236045a00bc01702b90556071858482a30b8c1f4414b84060fa20a1cb2116862c7a052c5cf173501ce5c48b8f014a20a403982ae81c7038c0414139970e2e4432d4133973a169c63b848882630e7c2634125827a38c2043c759010e039a083c57502a903fe11f85a481e714cc2a882da81d31cac5c5409b81363eb2073c6430db503864d3837c80a3384c5c78e290926014447b40d380462a7c0d640cf9c2637140f785f1118d00de4078faf1fc200dc7b6861881970f1c10a8ba8817f103c5ce40bd858a272a05cc9eb0d5a0b3205bc1a91e6d01c67ec807081633ed41d34089971e0224253870d03dd02be7788260815b0e6431d850b1f81026e1e1882e811b0d4c1ee408985e22e3a041c2ef0f0901de274873880e30e6423d406b9712354c09a81ee80bb02e416b405b9086202202cc95d102a1c3a028c97f027217fa026c2f90629012e1ef83e5174d00fe7978b930eb202c47ac8f5b028e19041f386ef0e2500de7d7805d172d00160028a6f172900be5b78696800b19a401b8b95000a2da44ae86f5009500160028b89005e2e5c5c98b8b173606d45ce8b8f035e024c19440378cd22e640178b97006e10545cd4037806e00140178b9717322e2c01f8b9b0faa2e245b48b9512ba28140028b8b005e03445c983f70f96196c31a8b9709aa139c3d7841b0a9e29a41094049803e0084350403f806e2e640028b8b005e2e5c5cd81b509aa0cca01bcb9d173200145c58b9b036a00bc5cb84d5172618d42738b95140a0a3c5c488d1098e2e3c0c68557006e02f41638349017e0a62002c669000a00fc5ca87b112ba2da43378048807f354c5cd802f172e2e5400287cb048e00fc2778b8f10de2e640c68b8900c22da442485070e3a034443e8a591b8a044c7a183c31f82080409a8f2f17263ebc729821d086634f40c981c500e2265c294843b00b200bc5cb884917122e543e5824709de01845cc871d0a0e034443e886f031a29643d8821d0cde01444fc80cb009a006c242843d095e1dcc16a837280b3230c142886900b201b47f08edd07fe0d3c7b688310c6e0bb416982a909763f6447f88390a06016c07f4059973206342778b8910921f2c337802f172e2e54123886f00c2141c38e80d110fa296410e88c30ee602ec09f82850c7a1ec40288e531aa604d46e28113086634f40e28997032601c4294843b1e860f0c7e08faf0f72013476e858100ee0ffc02385a5069e050c28181c905c205747f080590819016e00d84c080b33db43f640519732063400083610396119c381856701761dcc11b404d8f962e545c48b9909de03440178b97048e21bc28382bf0196029c1fd83f9101a1214414855308ce04c41c888cc809719bc024c03102f900fe5ca800512ba2da43d8803f006219bc0be403f807e3cbc77882c5000a2e5432d8d3d16d2064c311843b1ca61f2c4248b8f0a0e354c0db8b89026a038c2718a0512ba03445c983f7005e2e5c5cd82471f5e2e647e083c31e8601247b68fe10096006400f8021028e106c3138dc5106204f431b890705da265c16982a909763f6447f88390a0601c4138404b800a2e245cd8b8f172a00bc5cb88490f96091c5b48507007e01245cc8fe1070a278c7b68f431f82394c09a8d530cb634f40718201036e3cbc025830b16922d0c52188211c52175c2b389970105012e0258b93000a2e245cd8b8f172a00bc5cb88490f96091c5b48507007e)) (q (ReplayFast.packedGroup 6 0x1efc5c588490196298c4188b970306019c08e81791f7e0f0c76e83ff035e140c7a6839a81972e2c7ac8f5b0b4a26cc4dd831d0b8a2b440654179838e2e440028b8d058a234456f8a05116a05e40d9892710621694281883911fe10ac0e282d304e607f436487591e9a3b740d7401380261cf20e0c1c1002109762b684eb149d07ae12e83b305f21a2c24641c1972200145c68401016a19ca040c0811729025e6ec82f1171902065c8808114de2e4a040cb91000a2e34008886115be22d41bd878311a228141d0892b125a020404b8b9710d2019c0e082211f5e3db41628e531bb2219c6a9858b00ee265c778876f1bde196c69e8a45066227540de81511e8629bc7978271036620c429c8093083a3efc49885db00c6096c10581f30a1220543fc852d03ca15b406881eb04ca2e5c26a83510ad616443308883018e0c3c0e88045155509960e480431dba1b5c4bb82311e9a20e401b87010a86137c11e89e48383234450288b5074224b4495837b0ede096c56f886118a22e2c3df884901761c0c3fc850902a627b40e041f3925a24ac1628ef113da0d6c3f28edd074903265cb84d50a721074468852d11be1cf440a83c1077e0d4c13281bb02c60dc4350409781b207044504081972200145c6886110d2004456f837b0f06234450288b5074224ac496809708520204064828f0c6a07cc18780cd0086196c182864c83e72e440028b8d0022059404040c9972229bc5c940978bd6036420883aa8103234450288b5074224b4495837b0ede096c56f886118a22e2c3df884901761c0c3fc815303822d844f68a92802300445ca404d809a0ecc29082dc809b155c2af826703e500465c8801114de2e4a008c093012e03245cb8f4305ee3ebc5cc8b91000a060c1588b91000a2e34433806d172e2e6427284290aae082c0688287010202841ce83970bfa1bfc24883630316004421f804c85630b3c0d382b104ba0ecc28b82dd8e620be2167cf6d1ca62e345c88dd910ce354c2c58077132e06dc10687bf057e047426080df0a52071c0d48831073e20e428189cb14de3cba158c093034e2e642148557114a0994133867505f20ac418a881b0a5a22141e783cb061e0db20c1cb910cb5055e2728429114a099c26540c997222e6404b8a6f172603240d3816481932e440028b8d1732025c06481570cb60aac5378f2f0c8a3d0c7b68fc11ca637644338d530b1601dc4cb81b7041a2e2c3df86eb057e04742e28529038e16944e58a631dba060a12ec70f0bce07ce20c867483071edc1d44157940a10a42ab824d030503265c88a6f1726025c5cc8557000a2e3462880530ce219bc55d8673100a063c3b5815703ca07e42f980ba812f3d0c5c88097172229bc5c88b99172609745b4881c812f29bc5cc8b971722155c04b82ab16d2032204bcb91000a04d45c688671c522e4c167865b1a7a0c8c6ec8f6d140a20541fb88d1172e14e47978b9907863ebc16281bd1ca6354c2c58077132e054477884291f82034440282dd09aa0a3c31a884506761ebc1a083d51dba1cd402281ad0dae0f0441884550c6e07cc04b832085bb3db45cb83c31f5e0b146ec8b8d172206f472988671aa6162c03b899702a23bc43df82bf023a07b41ea897b14c620c431b8edd06410b3e5c985cf173109765c98f2f172200145c68b99059e03647a188d1140a0b146ec81bd1ca6219c6a9858b00ee265c0a88ef11f8238a44348861026a3db432d8d3d064621141ea81ad05ba0d5c40a89dd07ee278c12e8edd074a3d643f283bd0c1a0dc42ed84de86af2e642e78b9285bb234433780d910c2014c4ae835706d2278c30687cb0ce20dd417e422b8c760b7411542cf91a22814214855718a22e2c3df8acb10921c441d687710ede172435e82ed0fbe2e4c2e7824d102a2a5c4ee40979b8e025a160c325059d07665c88b9d0f961ec433783fc83af2e445ce8b690f621db433740978df62e440028dd91ca60b046f6851b047607640eb8096874b0ffc1d243a78a063d341db8036874b1b5c281897710723d341d2439f97323f041e1839e86ef140c41c88ff06ee02b436b81c5074e01ea1dbc9d71e863d321d2c75907490b760e2809b05b90ea631583a887570704376439b90721d641cd43a9922e20e4179837701360a421d3c66d05b90e6e1f5839a84bf2d9c12f43a585e6266c1cdc2e907350e8e4188839073f18dc47f839b838a0b7217aca05128a14220dcc1b905e9021e0438b9485eb0bd41694381929619d216ec1d504e60b4e16e82ab05a50df61f5842b038a0b7413981d503fa3f4423186c883332e440028dd9171204d46a98e5300f6146c0cc823a86ef140c41c822b1e9a0b144bb436d81a2196c39a436b9e9a0aac148850b006d0aee45e866f057508fe7a18b951f5a2e5c0708f4d107208ae11f88ff1fa202b411543698bc21e0c55d435d9dba06ba079c0f3173903fe28180ff046106165cc86cd0bfa061452440998132192407e83070f790d565c58ac50f4a16da1a7c89b0a490bc65c58dc50da10afe7148b8f057e0bc21a5c1d503fa142c7e086c8863b2e2c2e287a30d4a0c721a4c9cf04d50d0e5cb84d502e223e42b041ed972e2e2c39f85a5098217143d1816f0b0212140f64081901a02021a0c8c90d410c6655c8318867704bc0968426863b0c745c543218462250c41c818711fe) (ReplayFast.packedGroup 6 0x1d840508b9709aa14e404981a70aca08743288307011a0ecc1bf881b06a215ac3358883061e193409181db026102365cb84d50a72024c0d38565044217cc345867507b6059c0b1835306e608140ff841b03a2036c07780ca80932e5c26a85390ce2024c0d385650ff219cc02480010be61a2c1ed81670119004e0098b9680f32e440028b8d002219bc338809101b22e5c29c803101a21d840c180930102013c0d3856511a22b7c45a80c9124e03a412787c711ae1fe40d080010be61a2c47a83db02c6063c1a9828909fa0c3c1a0841b02462eec121838d00f103a60278081034e2e440028b8d002219bc338809101b229bc76e8f2f01262e5c0268fbf1f5e00c43b081831a7a064c6ec827b1aa603442b28f6d1e8604d4729821d0ca20c1c6e388c9027a110c26f89970a22298c418863701d20ffc281883911fe079c16981d504e503a65cb819906a60942026c1eb00da0132065c3f3078a0af2048c081009e069c0b28b98809f2e446218b91000a2e3402782c31aa6162c4688a05116a0e841bd85db15be096c12f8a6f1e5e0b147788f6d1e86020400881351bb2394c0c1866f1a7a00c40c98a450c4603645cb841d09aa02440408b91000a2e34027825b11a219bc06c8b9709aa14e420e803101a2060c50288b5074224c41bd806305860a3c31a833b0246032c12780590e1e1a841a08621008a01e41e081df08a9032e5c88005171a013c0c188d1140a020412d866f01b20a3c5cb841d0c6a0044068821d060e0d0440a85ce81233efc04887c71c5201dc3fc8a93024a265c47388451dba1aac12989bf03e60e943d485a481232e4406888d1171a281445a83a112562b7c12d825f043a1404183884d012223245a280cb0ff21c842f285d502f605b40fa868281972b7c024815302da2742027cb911732013c5b4881c809f2e6402788150b9d013e5c88a0511a20fdc5cc80e9078600440408557030619bc0658ef1058a00145c687611a7a064c3118dd9148a020c6a986711f8229bc7978f6d1e86024c09a8e53009e093c46b870f1c5201dc00088ad024a265c34583a11dba2114129848d125e0e9417c8f5901f2137a027c08117222e6407480110aae19bc0658005171a024c32880eb0ce6079442e870f0766013a07cc043077a1d02075cb9900021a2c246804e81d32e4400280110cde02045cc85570306032c77882c50ec234f40c986231bb229147e08a6f1e5e3db409a8fad01061d846a982c51de23d0c6ec8e531dba38a403b8125132e211421c82530dae20c44bb823e81972e443388b99085228144688005171a1f2c4ae82e5043a14041fb804901f203a429c84d50ace109c029865905fa032c3fb40e997221f2c28082e512ba19c450288d1172e014c597865905fa1fdc0a18b490e0e0de411183a111561df40b940d988021d92065c707028605cc5a4837902050206008808117262e440028b8d17161cfc424821d0f8e1f2425e89e705e902060748b91000a2e345c5873f0022212410e87c90f8e12f40408f2f13ce0bd2040cb91000a2e345c5873f0022212410e87c90f8e19c43b28faf1bb216747298dc50eba0dbc4218077132e02040c181351c521fd40f48529023a1efc12f80cb049e1f2c06c8f6d1e8605e45318fbf1062229476e83ff035e0e9a065cb8b171a1694065833d0f461f7418981450bd103a65c88005171a37645c5873f0022212410e824f0f961f1c3e4808101b23d0c25e8e290f7e04d47298b991f820bdc1e188a50982037c15587f5030607a45c88005171a37642ce8e53171637143ae836f108601dc4cb852903061fd408e81c7035203a479789e705e903a67b689cb05223b740d740d99e8612f47298b8b1b8a1d741b7884300ee265c5c8873f0b3a1efc5cb86eb01d2045c2e28d3d0eca1fe42d2859517323f0414e85570852229429485dd0556037c3fa811d038e06a40de8b9717161cfc56583ad0e22036442489e705da2cf428480eb06320d3a0decf2f1eda3eb441889cb047e3b740d74081972200145c68b8b0e7e212410e87c70f9212f40e08a051e862e440028b8d17161cfc424821d0f8e1f2425e87bf0102097c12d8adf116a1fe438d83a10a122d1449588ef11da27b41f04081972200145c68b8b0e7e212410e8f6d0f8e1f240408faf14de3cbc6ec81bd1ca637143ae836f108601dc4cb8151172e196c69e8595053a09c40d68831083a1f2c3df8b9903da140c41c839e83832e4c4f382f48103281425e8b8b10921cfc08b87110ff2072c28488ad0fbe0e82008cb9500222e4c5378b9080cf0f5448689ca80232e547a18b9114de02047978067034e07045cb80930022099c7df826503d5099e7298b91000a2e346ec88671aa6162c03b89971e5e02040c18d3d00ce04d47148323108a070476e83ff036e08342948b971f5e3db4049820b04ba0044132826714c620c4281883911fe10ac0e282d304e607544688b91000a2e340088adf140a22d4493806703822e5c11080810416097424d8443008a0c141268171013a201c14a83f310fd099e5cb85430e02135411081a7083a2e440028b8d11a22b7c50288b5124e137c02b812f008a08f403c8387071e0e2c26381bb0d160be41a8831484cb2e440184067838200447b68faf172200145c688671aa606dc729858b041a376403b8997057e14a4628886110d2)))) (q (q (ReplayFast.packedGroup 6 0x34404c803117161cfc074806d0aae0b0404e8429172a1394044812f014200e439383f9060e0c241808047007a16c40e4813f0f4207940c5814d01ae19cc094810c81331ff409682b70772064404c4089830a0744063891280bf2e34550831f00bd01e65c88a6f1729009e003813880132e445ca88d116d204246ec8139000e384c131824d1eda2e3477888030cd234f45c48d53148a00c409a8fc10e72394c044814b132e27540808a050cde19c432c807904162da4068895d0a12042409c8007171a10a40368a6f013e004c4f689e3172607943e8874b0a7e0ebc0a1858f060e28cc05c865f027e010c014802706aa177c06d8b49001104065cb8faf07863b741628a6f0dae0cbc5c9821b0bf220c47a1811d0c6e0c8203cc111020209a40848139000e384c6ec826316d2200c69e873900623f043348b89026a0344502895d0a1227c45228d5300163db45c68ef11dba0b1453780130c36188c5c98f2f03ca0a341d785c91e8604ec72985a50112265c12c86d704e208c44bb88391e9a0bcc3ac899b0c7601e417586410e261a1c08e411196d200c47e08109027219a45c481351aa6200c69e8007049a384c7b68dd9171a3bc45cb8faf07863b741628a6f17263cbc2fc8f4317163714048811d0262394c10b81e3087225ec09b82e107320c82080c10902722e342ab8429140a19bc3388659006203444ae850913e219a45c48007049a29bc04f801317261f443a5853f0202063c2de8469027e26d45c54101832e11c423c87fb02021df4040830f17160e842b787050fbd04262ab8429000a139c0c6824d172a04245cb813917222da453786690cb6004c1c28b931712034401881e513e214fc18f819714861fec1d78081061e09bc0e84109827210a446880050842155c126853b140a25740c684e7172200cc5b486690a12200c5c489f101a200c418f87fb061e1c9c0cb82c7007a0ebc10740a9800a093c1268bfd0492092c5ce83391ca625745b48b99027204cc0c684dd16862d240b08135063e08447a180d10292051433486710cb229ec2478b930a9e2454593803b033a047c002814501a20c7c0c6886306da044408480a8823f2e745b4838513c60b1477884931c52384c6a98d3d01c61a744638f6d1f822e2c6e2882113c200ac4bd8f2f05de05040718739132e080c34e88c70a5209c40d6823110720bcc01f82a680770c7c5cc818d09ce04e400285a300c207e40af89f90392295c10f803b17161e9c023871d15961ccc541811e82c32e24334415f973207e402f41578e5e05d42e6415387122e720a4c66f1721051632d8b90826f1c4c162826082632e2c5c6836f1bb237140988e550cd2196c5c48d531a7a04d409b413197162e341b78dc50eba228c6ec80cb04d6354c41e8594822f0c140b583650cee218a07bc0f7173903165cb84d502e203142b041079712354c09a80e2818721b406183108207030c11c40f992ba2e7207bc95d070503be3348b8881d719ec35481d30e3e1702074cb8f0aae21e206dc26908b103265c784931c52384c0db81410356032206cc2c51395001600281388197044c5c68dd906de0d22064c113029102e63ff81c301ed028e5cc84e7085a058204ac5f113d5024670981b70282162c39c8dd9171a2e2c6e2836f139e02e2046c2d70d3a25b4709808d0b2901ee5c4813505be354c044807b011b00146ec40158a760052040c095093101e60e781fd052e06e2034c235045900160028b9080c7107419b404f95be1eaa008c9cb12ee0042026c1d5048a07f2024c7f31191001e0038b8e805f071c4e587b7035e004610d80e10745001e5cd800717122e443344007972a001c5c98a6f1721001e5028b91000a2e34008874b0e9e001c0498081034e15940268b97005e1cfc33784bd060a0122026cb91000a2e34008874b009a02d4339404d8102001c5c88005171a00443a5874d0ff21d3c5cc804d02ae0aac3348a05173213942ab8093034e15945c88005171a1d2c3a780d10cb619bc33984bd070200042f9818b02be15d437f87fb0d420d0405081f10722028a026c1a701262e640268565172201b459784fb020e04fc379866e800f2e440028b8d00221cfc6e3874b0e9a1fe43a78f6d1e86020411081351bb2394c77882c511a2281453783f7059a142479784e9050a27b44f78d3d00f20b0c12f837b116a354c03187690bb60e8409e8def125a24c4473899700f601a476e843902a21b5c0d6897704623d3441c82f3009e02342b68037000e137c12089e8811b2e5c26a8539083a3ebc35f84c907660df43ac8f5909be0ef41dd804507b61d0203ccb91000a2e34008873f0e9e024c0408b9900f23f045c88005171a004439f8dc71bb21d2c3a687f911a2281428489ef1a7a0b342748a6f1e5e0fdc1628ef11eda3d0c0498081026a394c009808d055619a406881930ce6354c31188ad027a0e844cb892f08723b740d6809109be011428f40918a0620e4179837701d63eb2046cb91000a2e34008874b00262e6412688a480f32e5c2468328809f22d43a5874d0ff2283a009c0530ce500465c88c430126020402781a70aca2e440028b8d03061d84068866f0ce2024401880d9172e14e4009856d00f217dc0508011049e235c00085f30d1623d41ed816306a6106c0e883bf10fa0a7c16d4011972200440688005171a) (q (ReplayFast.packedGroup 6 0x50417f8edd072a196c69e8739132e14444868669171204d46a980cf09e205ac41880d11e863cbc50284e50ada2f141808309171e38a4074849300b2121c47b83f70f6e06bc03b8f4d107200dc380854306b211fc5d386df008207ea004c13917222e6c008856d1ca6009c1828dc50eba384c0a082ff1dba0e5418083091f5e2e5c7b68b991f7e196c3348d3d1712354c4f0806b026a04f406780950a5213c45ca8a6f17263cbc03381cf1e86013c7e88fd308de128c3808503107200240d780510239013e7b68a6f1b8a1d740138e1302820bfc76e8395019e14a42788f2f00ce073c4188fbf121a2e2c017863702ce075447f8839042e21c40154011833e04e40138b970a76394c1828dc50eba384c0a082ff1dba0e545c88b9b083a2e540a2881517261ce44cb8511017e2e6402780111fa202047e98ab302520c2c5e28a05116a1e742b9819d0d6612e406a872f088a2044396404f9dba009c1828dc51ca62e44709865b01ae34f44cb82d7038a13c2008cb9702722e445cd841d028a067c5c98f2f017e3efc5cc853b02520c2c40a8f43172a3b745e28faf1eda0044486865b0ae606740b589cb1a7a0f34418863702ce075447f88390a0603847ac81470e02150c04681af077608ec5cc88b506162e5c09c8b9b083a009c1828dc51ca60c0429d8e13171e00ac01985550b2a130436f804f1bb500460cf8f2f017e3efc7a18edd1f5e3db4008808d14c620c431b816703aa23fc41c80bd0a0502360cf8b93172e04e45cd841d172a05147298bc50a763d647ad814707720f3411d808d04aa231a046c027172e04e45cd841d028a067c5c983b507660c146e28e531c26032c5cb8139173610740a2819f17260ed41d983051b8a1d745c581a10d26276c713808d0c9d068672980271c26228c0e240cb9aa6044c065869d0d260682046cd3d011900467b686d7058a00420cfcb9114de2e5205fcb97017e2e3a0bdc8390135032e0658b8a81fb011c2e380fc809b3ebc5cb83eb085601340b34175838a11d20b5cb951e8606a203fc171060a217c03f415182721f545cb411d971a376408e41259f5a0fac0ea8162823304e408c82ab01c72e440b580071c26124c714832717262e545c8865b1a7a031c729899702a23cbc21c81cf1de23b7447082c51e863efc5cc824d1eda04d4092850b0cd2354c07181c50dae25dc03b81b91e9a20e47d684810bf205ec6e2899b05be00fa092cb93000e384c2498e29064e2e4432d8d3d018e394c4cb81511e5e10e40e78ef11dba23841628f431f7e09347b68b971f5e17e44188dc505ae071436b8077107223fc31d8b910cb634f47df8e531eda001c7098669024905ae5c48668824b0b7c01f86c903fa05aa08dcfbf17322e5c7d6850b033d04665c88a6f1729026e36b89771e9a1d64240899b02ea18ec04d822f02cd020e41c848103ad01de197818e800f001c5c8825700ee0ccc5ca4077972a04647d78f6d000a172c69e8083000e18cc5cb81d917323f041e18076823304640038b9104ae174c5ca866f0ea5046608c811b024906a60d481b30656102a092cb910ce501de1628ef11ca6354c0db820d0c4600146ec8077132e38a409c8b89026a3cbc69e8125108a09c40e788310c6e059c0ea88ff1072074c07041d99722174c0b941d79f5e2e5c5cc8fc10786067a0e9cef11e5e3b7416a41cf9e5e3d0c0d641c5971e38a415041bf8d3a06fa0e1c0df098228e200ac1dd002a1ad20e0c35f09ea120c50041bf918e394a0dec005063e218c0c681db03c2087a0ddc91108bd06e67978010833f18dc0cf41a193b6389a0cfc28b02cd066606c8a551e5d045e04e81171739025e5c380cd012d065e01381d88307009c0eb4007800e04e20b5c18302d6081a0b1c18302c607ba0b3c18302ce06fa07dc3070d1e03ea02dc05b17290026240800906d501460028050826f1a1c5c340c3826e030c5ce4193864a09720c7c2311729040608087cc823f047c255415982b22e72065cdc50195060e0c182d2824f376c5c68005024d06166ed8b8d000a384c13141838552002413940638012018a0bdc009045505e600483a88027004c5ce417580120e92008c009002100be004802e82e70aec5ce40f3801203ca0b6c009052105ae004820082cf00240e241638012079a01bc009006d02fe00480be81db03b45ce405380a62e72045c08b173905863578b9c820b04145ce415f801218120a6c00905b5027e04f8b9c82970a345ce414990ca2e720a2c009066d02ce0598b9c8287067c5ce413b80121cf209bc915173904c6004852c825b0e145ce4129801214aa08fca3b173904465a48b9c821b1f4c5ce4109946e2e72081c009068d040651e8b9c81b71f445ce406380c62e7206bc75d028206aa063c2ef0bae06ac0418141000a384a004c0091735028608183d6812f0c3c0e8803d01f900260048b8e80632e2c0dd80308113070c3da407993c200aa018c13917160c141a1400980122e645c8803080db37140898e131bb2273c26d89af1c52025a01ccb99138e1452004cb910cd22e4409c80791726173c1da824d001213942ab8429171203a401c85a30316034401887fb0dfe0c3c1c98391024500e60a28b9100da10a400484e500f22e4c2e7813914461bc45ca819d004e093403c8b930b9e14fc09c8b8900120ed444c805f065a) (ReplayFast.packedGroup 6 0x13540138171083a2e4c29d8003171a04e404e83050f8a005433081bb04ed01d60358b9b09aa009c0b88003171a06d420e8b930a7604e404e830504ee1f141048b9100ee04e41828b9100ea2e2433440778cc60d4c22f8911172a068c18183d080eb034432d87e080d729545c840638a2213c40b540579e860202023c19b039d011617980588073384c5c78e29092606fa019c407170d000e0018b9080572e2c39f81f70cce0d1427b830f008e03d2001cc43027200ac5c9800317362e545c78669171200cc0b285cf0086033440a819d0cb6147a019c02b17262e3c09c8027013a000c1828413049a09fc4e180391f5a3db45cd8f431e5e3b747298e291c26124c19383950066265c28881ad106219a45c4854504422e5408d883901c6140c0c9870106b208a4022823d025e256201cce530066265c09c802700563cbc76e8e1307fe071432d8d3d020e19a2019c0c71a7a089a015ca6f172900667e0828a80072e3c03a8669049a2e6c5ca800900c619c400188150ff2089405282fb0616015c5cc40038ce22e5450288d10cde0024001830b0aae2e6456f88b50d02249c01c4003973604e40318019000600cc4688b95140a27744f189ed01a206747b680271e863b747098dc50eba050439c8e53132e13c4486865b13c22e2c1b7802b0f6e01dc41c82ff0c3614440358f2f07fe073c17981af1e9a002433786711de2027429f824d15961cfc0a68099132a01f4011835902f21d647df8fc105d210a412f8adf0eca0494382872102160f340e088190ae624fc2f24075971219a202bc8b500e900667298dc51aa6044c0138e130389000e09c8b8b00063714729836f0cb634f403d8078800704e4097801d003600640318093013a09345cd8b951732155c214852f044a0ecc0018ef10cb6067402b80d1012e048c0e4839d03161bfa001cb951736009c1268b990aae08947e08139025e0b140018e131b8a1d740a082ff1dba1ce430d80631ca6265c2888f43013a00245c58acb0e7e0dbc7b688e102d629bc32d819d1e5e034469e80fd139601ec33386d701fe16940bd407980c6009c1268b9b1e8604e40498e5300d63cbc7098dc50eba050417f8edd0e72186c4cb851107fe073c03c85570a5e0ecc5ca8225003a006c00c8139013a19bc5ca80090ce2196c0ce8765012e212a03cc0271c2637143ae81410e72265c76e83ff00122e2c565836f02723db45cc8fbf0a1602340b681af0cb601e2046c01b00062e2c5ca8009004e3d647ad84c1136e26f4385834501d60c1c4e14033858a3db45ca8063004e3d0c7098dc50eba050439c81391ca6265c76e806b1e5e0ffc36b808110720bfc30d8511039e0bcc29f8033004e3d0c76e86d700d63cbc16289771e9a3db45ca8e131b8a1d740a087391ca6265c1ff808110720bfc30d8511039e0bcc126800917160dbc07483590eb2026c7e0850b05d2059c0ea80b105d619044a1802b13c2196a019cfbf023600cc1ac809a81030b140c7406b94de2e52031cb9314de2e5202cc99b0c760a640b3404f94c606b41ac83ff0592231a020cef11dba0b1436b8076806f0fac056834b02cd00265c88009172629bc5ca400980122e445378b9480132e445ca8b8f0cb634f43348d53172e04e401380410bf237145c481351c26002404e8281173614ec027814d1c52121c177810709c60bfc39c806b012a0b8c76e85111ca6033c06e80630ada09e47978faf1eda124c159815f11ee00dc40b8fbf005d013e32d8d3d05de04e4334810709c60bfc0138e130e722e5c02085f91b8a01ac04a82e3013a0024459853b0ef62e2409a8d531e5e3ebc7b682f91e861b1c76e83590a22298c418804f1e9a1d6472980cf07fe140c41c804c809f394c3348b89172e196c09c80271dba17e409a8d531a7a3cbc01380cf035e37147098e29090e23dc2498b8e808309345c7403782722e5c7e8849b088a1bdc11c40119dba06bc52a8f2e801300241268b8e801304e47298027060a01045c48d53026a002406780371a7900260048ef11dba04e472980271c260c146e2875d02821ce44cb88e100221c4c17f8395058a188c5c88f6d0dae08dc0c38b9514de098479781cf0902039c0264011972e04e4013853b002227dc5c74011802200dc09c8027060a2e2c4198e530daa371470989e1005500460048ef10272394c01383051b8a1d74709814105fe3b741ca82c50c4623445cb8b91173610747d78f6d0022013c0a28b951e8620545028a6f0982142479789ef14c634f441882d70e72265c21c850310722e445ca8a6f1e5e3d0c1628e53004e384c7b6804d0eb205d47a6404f80822e340048b9117362e5c5c48b8f023210843e083af041e2e52020cb910cd100de5c8865a802304e40138305171620cc5c8836f1b8a394c709865b13c200aa004c011006e04e47298027060a37147098edd00122e445c78e2909260b144a188f700822e4433440419712354c09a84870cb634f2008c0111e5e002409c8b911dba009c1828dc51ca6384c16289770dae071416b865b1a7900de0088f6d1e5e039c09c8e53004e0c146e2875d1c26050417f8edd072a00dc4cb8511001223847d780bd039e03844188839009900de0138e130eba050439c4011972a29bc5c84009972a00447d78f6d004e2e5c09c8b91173600245378b931ca60c146e2875d1c26))) (q (q (ReplayFast.packedGroup 6 0x9b4068865b0cde209c006880b097a022405c8155037a1a642d8403f90c6371452a80c90226394c79785110d3a071402783ff0a060b8431b801d172e004401089951f823eb47b6883911fe07540b1403b8fe600ea01ec139171e0c7c0028527154a029413e819101660c1c45f80530069007609c8b8f17120c7c00880051736108400e84ef007a2e4c04e854b007e018c01e8b930a96015402840639732043c0c684150ace149c0e8817708ee05bc4fb85530ab60d8413b8a9d05361fcc18480691299015609c8b95011a2e3c002801513ee093c03e867280a3007401f803d0022074409c8b9306a62e54001802f140a067445a8156807f04e45c48b8f063e0a1a01ecb95002a279c01e401d972a29bc09c8b931e863b747788005171e124c7098d53036e05040d58e29172a196c69e81070d3a27ac470854b013a01fc6e289e10072010436b82c5064e186c31181a9002a3db441c82f3003a04e44688b95002a032c0028b8f1726152c04e807f005e06745028011011a027c05e805b079a093c405882711e201bc2938a3e803b3f04729803f018d00465ca81390022026c00a80530cd200f4338866f0ce62e244f880d5006a03443618043171603ec07e86851596056a008c669027200145c78b9b171204bc02a8b95005e05446e28d53022603247148e1309260c9c76e875d028206ac30d801d058a196c0688d3d13c2110401c807509e206640318e5300a2004407080d79eda020a06ac9f11561016e338866f00b5033e11981c700ce0382022cf2f06ba25ec07082b904c20112066c6f500b5000e001831a8197000c1b340c780060a9a009c0030025030e00181168183000c07b40bf8006030a05ec00302e502ce001813280e3000c03840b180061312055c0030ed9029600180ec80a7000c029408b8006022a050c00302c1027e00181048137000c04f40998006052a04bc0030291025600183388127000c18b408d80060402042c00302550206001872880fb000c08f407b8006135a03cc003061901de00182cb173901d600180b280d7000c0ac405b8006050a025c003107d010e0018334807b000c09640358006054a017c00301f100b600181108053000c086402780060422012c0030bdd005e001883a802b000c12b400f80060ec2006c00301b500262e98003801e2e4c5c88b9b171e09340018b8d0052003c5c98b911736009c5c7824d0006376c5c68e13002a139c2e78557076a0ecc72989f9004a084c0e28009118619a45c44009802a04e400b8e5300122e4432d40099a7a00347d68f6d001e000c0938027030a06ac4cb82e307d23cbc13881cf106200242858b91171e3d0c2498e291bb62e34709850310720e640b381d507d61d647a680b711ee19a41fa4029973210a427385cf076a0ecc4fc80c1063e19a45c44025971e2e346a98d51005a04543cd401797222e6c0078b93171e173c1da8003171a0ecc4fc824d09ce3d647ad83e7006a0c7c3348b88802b00347d68f6d001e000c0938027030a06ac5c784931c52384c6ed80151aa6084c34e89eb05c6005c1f48f2f1ca6071413881cf10623bc44ea8f430236010441c40178006049c013818503562e3c2498e291c26376c00a8d5304261a744f582e302723b74288800f1722002472981c50c8a3efc2858f2f001a3eb45c68f6d0cb634f4212802e802b2e44334400f972a29bc5c8400d8272003c006806b1726005417c8029171d00560018b9b171a05a400b8b8e801f000c5c88b8d00d62e6c2778b93004e0274006841d0a7603443348b8900c2003c17c8b8f049a04ec4fb82d10326024c07981030ad207242d18351069a08e40e8830f07e6110451582a3046a1aea007cb91173600240018b8d03ca06243398b99016a2e52006cb9b00062e3400a81cd004a003400785a3106e034200ac0151b8a2e6c0018ddb1722394c5c784930cb634f402e8595007a1f04077403d80d60b147788003024e3b741ca86231e5e009c70981850e72265c21c81cf1e8600546ed8f6d1f7e38a40e2805b0dae20e4179803f00b100a65cd841d0a76057c08c8130804b2e540358b9302722e440218025033a01d45c7402580862e6c20e8139004a00f40148003171a0734025807709ce107c08c8b8e80ef2e6c0018b8d039a00a401e80250272107402584c680eb20545cd841d0a7604c40af8118809701ac5c9809d0a760024226844907a22054025824d171d012e0358b9b099e134c004844f1726009c04e853b00062e34282886b0b0e039402584e709521d0c5cc83e302fa15ca025c06b17362e4c001807503a2012c2b68464808701ac5cd8027172604e45c8809d007a00a40018b8d039a14ec00480430ad215b403b85170a1a19a45c4807900f6113c22684cf10d60f44025858700f901ee5cd8003171a0734014841d09de131a03cc51700062e340358b9b09de04e45c98027013a107429d800901e209e422784c680ef2e6c0018b8d039a009401e802900ee09345c7407780062e340358b9b09de2e4c0138139013a14ec004807700062e340358b9b09de04e45c98027013a002420e853b01e209e422784c680ef0f4c1eb80a108a2161c28281d100eb02ac04282188087000c5c68b9b09de10740e6800f001a1e5a00ac075008601ac0138b930a7600541d982f9131a23ec09c4043808604e200ac06b1736) (ReplayFast.packedGroup 6 0x2747978f6d000e3eb46ec8b8d0ce602642608f430a0620e447f80ad02ce00dc0ea87591fa23f4c3368f4d092a08cc187821506da3712006cb99012a2e52004c003172e0054338866f01622e52003c00700062e5c00a86710cde025c0554007800e00bc5ca400780062e5c0028015000e2e4c0498085004e19ca003c13900023764709826300062e5c0028015035638a45c7800b0592007c00d89950a323eb432d86690ce219bc7b68d3d00662e246a98081008601742b18039026a3cbc06182e30a5237142cb81c71ca6036410a81cf019e20c441c8399172a059c04a8018800b000c5cb800d00262e52001c00314de2e52001cb8f172a00140008b8d002a000c003808b012a03040148a5f0199001e003800d00062e5400940078272000c5ca802f002a02cc00380011bb219a46a98213050a09d45c6800506de003c6e289cf032a060c04882e309262e2409a806d0a5238a47098f4317260274797800910a234f41628597038e019c0b58e53042a0d740c78f4d002e0042004c0031f82124c00780050cd23cbc00440178272214c423802d005e00045c680151eb23d6c26087e507ce262c04c8ac5011200aa008cfc113ae0bcc02c8f6d0eb1002609c80011bb2354c109828504ea2e341b78dc5139e06545ca802f030602441718b89026a01b42948e291c263d0c39f80151ca614dc08e8d3d038e19c4337821500ce3db4021804706ba015c03c8f4d1072297453082f3029e21642d2875900b1001e09c80011bb219a46a98213050a09d45c6800506de003c6e289cf032a2e540178003030602441718493171204d403685291c52384c5c9854b013a3cbc00a8b9b056a093c12380950166394c29b811d1f820c2c69e81c71eda203410a80671de202bc02388170089000e09c8b951726152c04e80150006001c0468197056a093c03e8672800f04e45c9854b000a0274001816f0fae003c0008b8d0e7e00545cd8b99082a121406980bb0022001c00487ef02fd004609c8b95001e2e4c0008b8d17362e6420a854b000a0274001816f0fae07dc0f68f431e5e37643348d5304260a1413a836f1b8a273c0ca8edd0c36124c39f848501a6007c00d87db0dd216042e38d3d02ba27ac2888a631f5e2e2409a8e2905ce0ffc28182e11c26165c0d78e5305b20072001c65b027200046ec86691aa6084c1428275171a00141b7800f1b8a273c0ca856305c638a45c481351e5e34f41738529000600046ec86691aa6084c1428275171a00141b7800f1b8a273c0ca82e30a523ebc7a18b951e5e005400381970f7e04745cc8fc10982037c0e383c31eda298c4e588310a063b7441c87b711fe070c00840038b2e071c03381cf0042005c5ca808d000600bc0008b8d000a1cfc5028077011e069402d4021804204e409a859705ce0d72010c0e101ad00767a18f4d172a13e40eb4017827219a45c4813500022e34002836f001e371469e8d531bb2165c70982e71f5e124c7a18f2f0416005c7b68831003a04e45ca8003005e19a45c48b930a9602740ce857300ea0f34187882901a1007605b80e11e9a20e472980af010e013200bcd3d0272124c0078dc500022e34002836f0cd22e2409a8d531bb2394c7b6821500ae020a008c6c900e1003e09c8b95005e00045c680050cd22e245c9854b013a00545cd830502e213540508247171e01fc00381970306172c03580d1034e2e64087856b04161d542bb84ff00e60742002cb8f02722e6c5c98b8b01422e54123802f0cd205c45c4854b013a005403f80070b96069c002804b004a009c339400582722e2c182809d0ad603142bb8283056e149c0188048800319a45ca801d172e000404a80b50dea00d2000c01d172e003c00e8b970002153c002400f9726005c002cb95005e005402986710cde010c03d400182722e3c5cc818d1736139c5ca801d172e02a404d8b89063e00bc0088015007a196c0ce805301a2000409b8673001a04e400a8b9b09ba1fec21188410422003c03280be800304e45ca80010cb600bc0ce8b89002a23440688005003a2e5c04d8b9900a600fc0108139027e2e3c0c68b95173600745cb80a917120c7c0178015060e0c1413688bf055a00d426e402182aa2e6c0088b8f015200f41628f431c52384c24983271dba354c0db81410356186c77886231a7a041c34e89eb11c206a4010899500460d647e08fad17162b2c39280391e5e1b5c020897705c23d3431b89d7007500fe09c8b9517360054008802f171200745cb800501362e3c054803d058a3d0c7148e1309260c9c76e8d53036e05040d5861b00023bc4311865b1a7a041c34e89eb11c206a401089951f823eb409a88631b8a121c729803911ee066436b80410e260b840c08637007723fc0ea8162800304e400e8b9700222e6c00a8b95005e2e24002809b171e02a401e8021132a008c1ac8f431f823eb47148e1309260c9c76e8d53036e05040d5861b007e04e45c48061171e2e640c68b9b09ce2e5400e8b970152026c18f802f002a04fc027813917322e6c00a8011172a00bc5c4801d172e026c5c780a9007a0d7c0c680a700020a4c0fc80a30075000609c8b8900c22e3c0c68b9b09ce2e5400e8b970152001404d831f005e00544c182ad04fa2e2c26e8307067e00a400688bf0176072c00089f900be1e9c31e404f82420a9415785f709ba)) (q (ReplayFast.packedGroup 2 0x2470984931c52196c69e805d037e098c0d5869d13d6002c17185290272000c5cb866917122e54004865b1a7a384c0008d53026a06c479784931bb201740df8f6d1f5a394c47b81c701b2073c418805302720024249865b1a7a384c00086691aa62e2409a8e5300062e5c0028b93172a02547e08097033a) (ReplayFast.packedGroup 0 0x2e445c78671000a000c5cb80150cde020400680011bb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000004000000800000000000000044010000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000004000000800000000000000044010000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000004000000800000000000000044010000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 76, 86, 90, 155, 182, 205, 207, 219, 234] 0x4000800a000004000000800000000000000044010000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15e23c4580f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x107145) (leaf 0xf1ddc3b6)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc1d7c23c)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11fe38270)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1021f43c875)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x132834)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdb5af35c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x10a20c02803)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xfb5ef3dc)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x122894)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12ce524a2)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x11b806)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13583a)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe5dc4386)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19226444885) (leaf 0x14785e)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x64048)) (.fork (leaf 0x13225c49817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12d8aa)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x120890)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x13b8c6)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x10c611420)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdfdb836e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x145e84286)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x620b414825)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1308b0)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xd4da2342)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13e8cc)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xbc571238)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x11862926c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xecdd2254)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x19626c4788b) (leaf 0x14a8e4)) (leaf 0x1fa3b46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 42 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 10 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x4e01c)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf45e13c0)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xc4d82302)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13a844)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3dc5f8b7)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10a60d264)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12681c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x142854)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11e22c0780b)) (.fork (leaf 0x17626c4981b) (leaf 0x2bb))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12f8ae)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd2d9e244)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12fe584ae)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb9d6c2d6)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xd219424829) (leaf 0x114e2226a)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xe95cb252)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x10e189) (leaf 0x156ea6290)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 2 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 28 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(bitC h 3 1 0 (by decide)),(inc h 47 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16e2644b817) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf8dea25a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x121892)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x12a64d276)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb3d60234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xea19431845) (leaf 0x10e615428)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe25bd24e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x14c69128a)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xfa1b42e84d)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x1318b2)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x13f84e)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xbed7623a)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11c63126e)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xefdd8256)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x14c8e8)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 1 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 44 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 18 2 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1a22c44888f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae12423807) (leaf 0xf35df258)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc3d8023c)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x121e3c272)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1622b4548a5)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10960b264)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdc5b1360)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13be704de)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a05406805)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfc5f13e0)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd1d9c244)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12de544a6)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0xb8569236)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x113e2026a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xe7dc8250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x153ea053e)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(prev h 46 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xf3)) (.fork (leaf 0x16e2644b887) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf7de825a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xcad8e240)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x12964b276)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10d613424)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe0dba372)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x14968b288)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xa213424845)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x102dfe260)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd65a5348)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x13466127c)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbdd742e6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15a24446885) (leaf 0x14b8e6)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(inc h 43 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x5d03a)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf55e33c4)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x105177) (leaf 0x125e44274)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b4688cd)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x133836)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xdedb636a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x142e7e284)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x19e23c2780f)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xff5f725e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd3da0246)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x130e5a4b2)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbad6e238)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13683c)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xeb5cf252)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x157ea854e)) (leaf 0x1fa3ec7687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 19 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 13 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 3 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(prev h 47 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfa5ed25c)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xce595242)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12be50278)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xb55632c4)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x110619268)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xe45c124e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15226444887) (leaf 0x1468dc)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1fe37c3f85f)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x105e04262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x12581a)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x137e6827e)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc0d7a2f2)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11ee36270)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf0dda3b2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14d8ea)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 27 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 18 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1a22444788d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12c828)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc2d7e23c)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x139842)) (leaf 0x3d03e0748e61c832054068)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15a29446885)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x108e0a264)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xdbdb035e)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x13b66f280)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x9211404805)) (.fork (leaf 0x13a26c4981b) (leaf 0x158900))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfbdf03de)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0xd0d9a244)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d6534a4)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb7567236)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11361f26a)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15226448889) (leaf 0x15369f28e)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 2 1 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 46 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x78070)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x128e4a276)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x10ce12422)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe05b9370)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x12621441803) (leaf 0x1448d8)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x7e0ec1b833)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x133e6027c)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xbcd722e2)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13783e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x15eeb6294)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x5a034)) (.fork (leaf 0x1a62cc4d893) (leaf 0x151872))) (.fork (.fork (leaf 0xb214424845) (leaf 0xf4de23c2)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc6585308)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x124e42274)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e23a4688c9)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x10ae0e264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde5b524c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x141e7c284)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfe5f525e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x123816)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1306594b0)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x11c808)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x11562326a)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xea5cd252)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x113189) (leaf 0x1576a754c)) (leaf 0x1fa3ec7a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(prev h 19 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 36 5 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 28 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(prev h 47 6 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf95eb3d4)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xcd593242)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13c848)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb45612c0)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10f617268)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe35bf24e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x14d69328a)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ae34c2b853)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x105603262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd95ab248)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x136e6627e)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbfd7823a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x11de34270)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xf05d93b0)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x165ec4298)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 20 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 1 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(inc h 44 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 18 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x42004)) (.fork (leaf 0x1a626c4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xce12423807) (leaf 0xf3de03be)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xc458123c)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x122e3e272)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23b4588ad)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x109e0c264)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdcdb2362)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13ee764ea)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x11e21c07807)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfcdf23e2)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xd259d244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13d8ca)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb8d6a2d2)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11462126a)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x1298a2)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1546a1540)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 5 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 46 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x7e07c)) (.fork (leaf 0x13225c43817) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf85e925a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xcbd90240)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x129e4c276)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11a804)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xda19431845) (leaf 0x10de14426)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x12789e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x14585a)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xf21a42c849)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x103e00260)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd75a7248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x134e6227c)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x11d88a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11b62f26e)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x12b826)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd296)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 7 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 11 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x43)) (.fork (leaf 0x13225c49887) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf5de43c6)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x126e46274)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x119882)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10be10266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdf5b736c)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1438d6)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13a26c0e81b)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1005f925e)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xd45a1340)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13165b4b4)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbbd70238)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11762726c)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x15b6af55c)) (leaf 0x1fa3d4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 48 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1201c02803)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfadee3da)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xcf597242)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x12c6514a0)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xb65652c8)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11161b268)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe55c3250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x13224444885) (leaf 0x15069928c)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce38c33863)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x106e06262)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xdadae24a)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x140850)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e80c)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11f637270)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf15db3b4)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x11518d) (leaf 0x1696cb29a)) (leaf 0x1fe3dc6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 1 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [66, 72, 76] (by decide)),(inc h 45 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 12 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(bitC h 5 1 4 (by decide)),(inc h 52 7 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x12223c46889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf25dd3b8)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc257d23c)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11fe3846e)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1021fc3e87b)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x108609264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdbdb024a)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13ae6e280)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x5209404805)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xfbdf025c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd0599244)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12d653278)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11b886)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1358ba)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13222442809) (leaf 0x1478de)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 9 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x153876))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf6de625a)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xc958b240)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x128649276)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xb155b2b4)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ce12266)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe05b924c)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x146685286)) (leaf 0x1181f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15229c14827)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1015fb260)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd55a3344)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x10817b) (leaf 0x13365f27c)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbc5712e0)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x118e2a26c)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xecdd23a2)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x15e6b5294)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 7 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(inc h 49 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x54028)) (.fork (leaf 0x1a626c49883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf4de2258)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xc5d84306)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13a8c4)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3ec5f8bb)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x10a60d418)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12689c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1428d4)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x12223c0880f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfddf425e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xd2d9e33a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13065927a)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xba56d2d8)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x114e22442)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xe9dcc252)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x110189) (leaf 0x1576a7290)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 19 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 6 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 2 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(bitC h 3 1 1 (by decide)),(inc h 47 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ae2644b817) (leaf 0x15587a))) (.fork (.fork (leaf 0xba13425845) (leaf 0xf8dea3d2)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xccd92242)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x12a64d498)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb4561234)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1348b8)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe2dbe24e)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x14ce9228a)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1aa34c2a853)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x105159) (leaf 0x104e02262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd8daa248)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13f8ce)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbf57723a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1388c0)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xf05d9256)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x1656c3298)) (leaf 0x1fe3ec778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 8 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 44 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(bitC h 43 0 2 (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x340580a012223044010) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf3de0258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc3d802fe)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x12263d272)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e23a4588a9)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10960b414)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xdcdb224a)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13e6754e8)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x9a11406805)) (.fork (leaf 0x1762744d81b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfcdf225c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xd1d9c336)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13d84a)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0xb85692d0)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x113e2043e)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x129822)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1546a128e)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 28 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x7c078)) (.fork (leaf 0x1ae2644b887) (leaf 0x154878))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf7de83ce)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xcb58f240)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x12964b494)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xb355f2bc)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x10de14266)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12781e)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x149e8c288)) (leaf 0x1f23d474879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19231c24847)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1035ff260)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x124818)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1346614c0)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11d80a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x161ebc296)) (leaf 0x4007e8fa1e83b06e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 20 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 43 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x60040)) (.fork (leaf 0x13e2644b893) (leaf 0x152874))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf5de4258)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xc7d8830e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x106a0b) (leaf 0x126645274)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x119802)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1338b6)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdf5b724c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x143856)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1a624c29813)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xea15429815) (leaf 0xffdf825e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd45a1246)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13165b27a)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbb56f238)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x116e2626c)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x12a824)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x15aeae55a)) (leaf 0x1fa3ec6e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 3 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(prev h 48 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfadee25c)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xced96242)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x12c651278)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xb5d642c6)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x110e1a268)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19226444887) (leaf 0x14fe9828c)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ca38c32863)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x106605262)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x12589a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x13866927e)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc157b2f4)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x11ee3646a)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf15db256)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x11218d) (leaf 0x168eca29a)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 1 5 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(inc h 45 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(inc h 52 6 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1a224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12c8a8)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xc357f2fc)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12163b272)) (leaf 0x1161e9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ba3344e88d)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x108e0a412)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x13be70280)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11221404805)) (.fork (leaf 0x1762744d88b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfc5f125c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xd159b244)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12de54278)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb7d68236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11361f43c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xe75c7250)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19226448889) (leaf 0x153ea028e)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 28 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(inc h 46 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x73)) (.fork (leaf 0x13e2644b817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf75e73cc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xca58d240)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x128e4a492)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xb255d2b8)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10d613266)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe0dba24c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x14621441803) (leaf 0x148e8a288)) (leaf 0x1f23dc7a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1021fc2083f)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1025fd260)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd65a5246)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x133e604be)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbd5732e4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1378be)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14b866)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 43 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x5b036)) (.fork (leaf 0x1a62cc49883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf55e3258)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc6d8630a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x125643274)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c2374688cd)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x10ae0e41a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdedb624c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14267d284)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x63e))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfedf625e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x123896)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x130e5a27a)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11c888)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x115623444)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xeadce252)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x157ea8290)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 6 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 28 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 47 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12e82c)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xcdd94242)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13c8c8)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb4d622c2)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10fe18268)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x13222443885) (leaf 0x14685c)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b634c2d853)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x105603404)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd9dac248)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x13766727e)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc057923a)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x11e635270)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xf0dda256)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14d86a)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 4 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x4c018)) (.fork (leaf 0x1a625c49883) (leaf 0x150870))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf45e1258)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc4581300)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12363f272)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec5b8b3)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x109e0c416)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x13f6774ec)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd212414809)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12f82e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xd259d338)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12fe5827a)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xb956b2d4)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x114621440)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe8dca252)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3103205409011221842008) (leaf 0x148860)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 36 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x7f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf85e93d0)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x121812)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x129e4c496)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11a884)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xda19431825) (leaf 0x10e615266)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe1dbc24e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1458da)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x19a32c2684b)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x131832)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xd7da8248)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x134e624c2)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbe57523a)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11be3026e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12b8a6)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x14c868)) (leaf 0x1fe3ec7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 26 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0xc3)) (.fork (leaf 0x16e2644b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12d82a)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x120810)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13b846)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb0559232)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10c611266)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdfdb824c)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x145683286)) (leaf 0x10d1f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c628c31823)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x130830)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd4da2246)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13e84c)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbbd702de)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x117e2826c)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xec5d1254)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x14a864)) (leaf 0x1fa3d46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 0 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 10 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x2a04c02803)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x15787e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfb5ef25c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x122814)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x12ce52278)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xb6d662ca)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x111e1c268)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x15226444885) (leaf 0x150e9a28c)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1d638c35863)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x107607262)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdb5af24a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1408d0)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11e88c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x11f63746c)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf1ddc256)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x14e86c)) (leaf 0x1fe3bc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 1 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 45 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38047028e169c13381470489649c03250470089469c0b3804702894a9c2f258c4b589729c0338046fd89369c03380463189269c0337f470089169bfb38546fe89049c2b23f447f8e139c260fdc4084e1380a60fcc4064e0b9c22382c4ec4e11939637744e64e0b9c1626ec4e44e0b9c1e382c4dc4e0f935637544d64e0b9c16381470489a7135226444c9894112922594703898b1c1b25e442e897a9c0f25ac4ba4e099c0a38244a74e059c0a37ec49c4e059c0a318c4944e059c02381448c4e0b9bfa382a700cdfd1c02241a6fecdfd1bfe23ca6fecdfd1c0637e446e88df11aa235c46388b3115a211c4574e0b9c1638047028e091bf6318c4c7896b12ea241c48c89291272253c4b28941129138267048dfb127538267048c63125538267028e09123538167008e05121538067008dff11e938066fe8e0111c537f67018dfd1191380e4608dcf1185382e705896b12ed382e7058e051c1237ec6318dff12ce25a44ab8e0311ea242c48d892b127625044a64e039c0237f447088e311ae232468888c29c17382c6fd8c631c1238146ff8e011bfa37e44a88953127e24ec495891b1212242c47e88f511c2238c46a88cb003a22b44594e059bfe381447b4dff91d637444764e0b9bf6382c49e4dfb925e376c4984e0b98c6382c4964c63923e374c4904e0b9c12382c48e4e099c123814486890f11fa23dc4758c6311d9382e7058e091221382e7058dfb11f5382e7058dff11d1382e7058e0311a5382e7058e07117d382e62a8c53115538266fd8e0511f137ee6ff8dfb11cd37fe7018dff11a1380e7038e031179381e6298c51115138166fd8e0111c937ee6ff8dfb119d37fe7018dff1175380e6288c4f114d38066fd8dfd119937ee6ff8dfb117137fe6278c4d114937f66fd8df9116d37ee6268c4b114537e66258c49114137d66fa8c189bef305c6fac827182937ae6f58b0e9be737ac5864df19bd62c2a6f7cdeb161137b65838deb903a2c126f4c00910fe002a6f3c00910fa002a6f2c00910f6002a6f1c00510ee001a6f0c00510ea001a6efc00510e6001a6eec00910be002a6edc00510b6001a6ecc00110b2000a6ebc00110ae000a6eac00110aa000a6e9c00110a6000a6e8c00110a2000a6e7c001109a000a6e6c829103e20ea6e5c827103a20e26e4c81f105220da6e3c81d104e20d26e2c7150015370e389800a9b831c440054dbf8e1e002a6dec70d001536ee385800a9b731c240054db78dce002a6dac6e5001536ce371800a9b631b840054daf8dbe002a6d6c6dd001536ae36d800a9b531b640054da78daa002a6d2c6d30015368e368800a9b431b3c0054d9f8d9a002a6cec6cb0015366e00586c90011366600586c70011365e00586c50011365600586c30011364e00586c10011364600586bf0011363e33d80069b1b19e40034d8b8cee001a6c4c675000d361e33980069b0b19c40034d838cde001a6c0c66b000d35fe33480069afb199c0034d7b8cc6001a6bcc661000d35de003865f000935d6003865d000935ce003865b000935c60038659000935be0038657000935b60038655000935ae31c80029ad318dc0014d678c6a000a6b2c6330005358e31880029ac314c40014d5f8a5e000a6aec52d0005356e29580029ab314a40014d578a4e000a6aac4810015354e23f800a9aa311f40054d4f88f6002a6a6c4790015352e23b800a9a9311d40054d4788e6002a6a2c46f0005350e23680029a8311ac0014d3f88d2000a69ec467000534ee23280029a73105c0034d37882a001a69ac413000d34ce20880069a63103c0034d2f881a001a696c409000534ae20380029a5310140014d278806000a692c00308020002691c00307fe0002690c3e10005347e1ef80029a3b0f740014d1b87b6000a68cc3d90005345e1eb80029a2b0ed40014d138766000a688c3b10005343e17280089a1b0b8c0044d0b85c20022684c2df0011341e16e80089a0b0b6c0044d0385b20022680c2d7001133fe162800899fb0b0c0044cfb8582002267cc2bf001133de15e800899eb0aec0044cf385720022678c2b7001133be159800899db0ac40044ceb855e0022674c2ad0011339e155800899cb0aa40044ce3854e0022670c009054a002a66fc0090546002a66ec0090542002a66dc009053e002a66cc009053a002a66bc2810009335613f800499a709f40024cd184f60012667c2790009333613b8004999709d40024cc984d60012663c269000933161338004998709940024cc184c6001265fc261000932f612f80049977096c0024cb984b2001265bc257000932d612a80049967094c0024cb184a20012657c005049e001a656c005049a001a655c0050496001a654c0050492001a653c243000132961208000994705840004ca182be000264fc15d000132760ad80009937037c0044c9981ba002264bc0db0011325606c80089927035c0044c9181aa0022647c0d30011323606880089917033c0044c89819a0022643c0c10001321605f8000990702f40004c818176000263fc0b9000131f6035800498f701a40024c7980ce001263bc065000931d6031800498e701840024c7180be0012637c05d000931b602d800498d701640004c69809a0002633c04b00013196024800098c7011c0004c61808a000262fc03500013176019800098b700c40004c59805e) (ReplayFast.packedGroup 6 0x324464c8f3f18da00927f1c7b310553f86763831110553f7e4068c6f18f20092665c0b510213f6e4118fdb0c9620840f68235199608ea7eec43d101d3f6e327824710413f6640b8fd30aae05dc40c4fd78f5a20aa7eacf9f1efa3aba7e9c191102d3f462e985cb102e20640bb81909f9f1c0c37d8fcd868620aa7e5c81718e231b40c84fc9892214627e3c54b0aa23f160d188189dcf3b9c4164fc3904607e411a4fc1852e0a443598fbf8c8e208a7dec3bf09a13eee29e86049d1b0bfc746882a9f7307b411a4fb79922372a7dac82f036a0c1c74f4fb388be20427d8c82b0df21eb27d7c0af1021370e411871f1b8618ba7d6c8170a9617842ca4fab836a06a40db882f10321ef44044fa987462094394882c9f4f091c3b14fa5843220827d1c81108be221c2304fa1874607727cfc73b0e6637327cec6b30d6a1a243518dc89f370bfc2b24f99831e205a7cbc7490e9a37327cac441088e20ca7c9c8111b92110c22f4ed189563b427c8c3e507d620ca7c7c3f50e6214627c6c81b1f1714f42fe4f898a7620927c3cec70f0e205c0d48f6a9f0b20b41cf83511f070e1c43883849f03128c2b74f7f873e06b40f04f7d8e821ce46e64f7b89d216fa7bcc54b10313dde09388129eeb03b42b24f738e5614f428c4ed3902e3b4c2ca4f718ef215927a4c82d050a3d227b7c82b0ee21eb27b6c4990add3dae0c688169e4b1bec79288129c4338844154f69901a212c7b24f67871220b27b2c02710193d767ae8b9e9eb73d6c5f54f639eba2e827b0cf5d17453d7e7ad8bec9ebb2e6c6f08b9c9eb72f9c6f38be89eb3205c0da818c9eaf20b41ac83849eab37242a7856e9dd713a47754f53836a205c0da81ad037a20642a585929e273c4c5d84f519e262eca7a7cf1317693d3677b85431c553d2e22e88109e930d3c1c14f479026059c7154f459bca0ad27a1c5430ec13d062de88189e7f065440b4f3d8d361a64416829310453cee6ef82fd04b936f628c85231b7a3baa79cc6530c9608844104f219e4214ec4094f378252204a79ac44b012e2062799c5fd10353cc63b887791e5f0dfc4164f2d843e2082795c6430d653ca610e88209e4f17143014f258df61bf40944f239d221eb46d586f11b993c860b8853b025932f64178cbd19820e5a712ce2510553c7e1c2882c9e3b1dc43bc8f1b870220b278cc4b30216205a78bcde505e20ad278ac67f0d0e3722789cbad1bc62eba788c813077e122426b4f0f8efe2052756c4f31d593c3616682b49e1706d40f34f0985aa1c0c4094f078f6220aa782c8250986126c2438f038ec61d846d88db91b993c06416868b0e621f8a77fc4a30ac93bf63538dc89df71a0c3498dc89df3204c07280f71c553bde0b4854510253bd640a87710ad53bce4178809100e35746b588329de336042178d7f1ddf205c0da8eed900e20ba775c4e11b993ba62a5856c9dcf0bf41bf4edd905e200c6c588089dc706b40d48ee31db93b9667c8dca9dc720bc3b888170f0e209437887b69dbb06bc0d481ad1db93b863b188249dbb205c4178edd1dc237343b887870f6e1ba44124ee1905e1dc440b87870a9a16546a385709dbf1cec4124edd905e205c3c387b910121ccc4124edb9afe372276cc69d1b913b5e40b854d096e165276acdc90a9e107c2c94ed39d3a3b462588dcc9d9f1eec4034ecd8352205a765c4e309da3732764c69d0d021ae2763c7910f12205c18a882e9d8b2094380864b0ec13b0e1e484d09d830a4c347837e9d7f0fd44114ebd8942122c6e64ebb905a1dc43f44eb98fd220b275bc3530f9a20ba75ac131026e372a759c8110d221a2c059805710453ac6407841f08713abe1cc882e9d5b13d40998dcd1d57379c6e54ea9904a1cec753c6e90ed13a96272848b0a413a8e407804308693a8640787890f0e205c0c8808108713a7e1cb882e9d3b205c255854d0b293a6e16a83429d33192c70e826d10413a5e40a84990ac93a5640b810303253a4e2fe881a9d231ec44154e8f84462082746c77910293a2e6238c569bb337645bd4e899bb22de2743cdd916ed3a166ec8b749c0f381c52e4e839c0e296a740ce0714b139fe7038a569cfb381c52a4e7b9c0e294a705ce0b13d5384670889d69cf338444ea4e779c22274a73ace1113a139ce70889ce9c1f383c4db4e719c1e26d2737ce0f136539b670789b09cd7383c4d74e099c122692734ce091345381670289889ccf38144c34e019c022582732ce0112bd398e4a089449cc325044a14dfb9bf624d272fcdfb1265318e63189249cbb318c4914dfd9bfa245270ace151205396e70a89009bff37fc4784e599bfe23ba701ce03118d395e70188c49bf337e445a4e559bf222ca729cc49113d3946414879c9c9f207c30a4e4d903e184a725c8290abd392641383609c8f209c18b4e45903a07fa721c80d004620f40124e41805a203271fc54b1c7238f618388169c7720641a8813102f6069271cc54b0aae38de0c988169c6b2054719c4910ac938c640a81b5035a205c40c854b0ad538be0d481929c5b209432587629c5704b44094e2987822032713c82b1c4b1dc43d64e23905638863c387ae9c3f12b425a8dcc9c3b20843238653104607b410c4e1b905a1a3c3f14e19904a191c39587609c2f1ef43f24dd996e237645b94e07949e375c5284e099c0a26347048e069c0b)) (q (ReplayFast.packedGroup 6 0x20943b090f10ec945fe6ef8664a2fb06a40da88190f7a20ba8bdc1a9036a206470b882ea2f31d0c3a28832a2ef209432586ff0ec145d641583a1060e449a880cdb3220142464098ed109a93b1e7639090a2e7152c7ec4e039c06236a85fd0bf14c545c685f8a64a2df42fc533516d95662ada8b5cab3157145a65598ab4a2cf2b6456d516595b22b7285ed0bd15d1458e85e8aeaa17342e45ca50bba1762eea85bd0b717c542d685a8bf2a16742cc5fd5085a10a307a843d087184d458685f8a68a2bf42fc535515d95662aea8adcab3157945665598abea2af2b6456f515595b22b828a9cad915c5454685e8aeca29f42f4577514da1722e5a8a5d0b91731452685d8bbca28f42ec5df5145a16e2f928a1d0b517e945068598bfca27f42fc536513da17a2bc2857d0af186d384670889e8a27742146105139a10e30a2705ce0b14053b0e7618812a26f13bc2728dcca26b0b24081812aa267159440a4ec786123b1c41551318f6220aa897c2f505ee372a896d033034544ae41287290a7a1d82894d1211049449e1a3882aa24b12a42478dcc9e133c2441251239026134c6a384d0a2431ca486787609e871bec7a14ef7904a3bdc0b3905b0ec1447e40986fb223b150c268511b8f0e3f8a88cc7611049445e2b28814a22b146428e8d4921e9444e7cf906aa2230f141dc8832a21f1e1c417510d8a761d82885cdb31b99442670983ef220f437c4064e2f9c5e205a882c30b0695440e0d481af105e205c3c38806a203353c6e650ff902a153c2b750fd8ef6159287dc815092215ba87cc8151f3e436487bc54d0add43d66e08dcca1e715342b450f18dea3e7a877c82f06a22062719ce33102943b640a854f0ad53f867f08391101543ae1c7882f21a64172874cd2f1a663d02873c49307de1462872c6471046014486f50e38a9615ba870c38f105e3f848698806a1bf191c7fd90dd83da208a86dc4430892372286cc49b090e3e7a86bc5490a86078a86ac3af1019434e0db85ed102d434641582d30681433e2a08824a19b1a2c82050cb844a08ac41850c98ade2052863c8150ade15942a687751f3d43164068023107e00a2861cec51041430627085209cd310d44074e098c8e209272ac435101d37e60498dc69c1f25ac4b84e0b9c1638467088e0f1376271a701ce031bf2394c44e889b1caa22b442088ae9c1f383c7048e6712f625e4734899110ba264a85fc82514c2150452f50bda17a206485f881b15ce06bc57250bda17a20bc57385e715c942fe573901d15c942f6573901915c942e65c88ddf172542ee85d8823217220b43458bb8a17342e44088bb7052e2ee285dd0b910222ee414a8bb6a1732ee479e8bb6a16f2f7c6f28be0a16b2fc44128f0917dd42ce5fb8de917f142be8578819216620b461a8eb7186542ce6198c35215e42c63e28818a15f30d47f58c32a10b306c842882d1e1e3072843cc23184a421c848cfe1105d421e84390911055426e746909aa15b00a44248026a157041c07f8830a1532c443048b12a14f2c7c590861f0c3620ca852c49109a1428e3c38f06a14340a47bb509f8b26205a84ec81908a215547a0509b8fbe0dfa84cc5391f91422640c85c52111425e6f18dc8a12b0d24183905ca12715440bb8816a123308c1848c24a11f15bc40a508d9882310a845c307069142262a58f409eeb3dd440a508798463b1c612508598363a3460e50838a9640b2840c82b061a0d1283fc77f06f63ae283ec1a5103141ee21b880ea0f303e407a8830a0ef08344185075903206fc0bb81a4a0e703ec0848dcaa0e3410c445876aa0df0bbc6e5506d9b9e20ca835c8250df6415282fd05f105d41a64aa843112ad419e4f684b313dd41964128f0920a9418e1d5880ca0c306b40d481af105e205c82fc78720a541764178fe120a5416e37d8812a0b31fac41650578f4a414a747c21b108a3a3a784c6fd1e1220aa70ac203041220c26ffcdff1c2941563b48824a0a7202441750519622183c589504f963e2c84103821110613fd67fa8824a09b330c7e9504b883e10bc6e45049901620ba823c7851e0d3bde0b68ef71035411641788051122202a821c765104941063f2882ca02f2014417501da03a405a81fc7e7105940f632586b2a077208c11c884b047d40e62a0853d03c540de2ca8816a06b1aa435b50338112023c6e3503190563b1c3d8502f8e56191c3b2502d902e17142ca502b9032068463d81a4a053040c07b8dcaa04f147428c8dc11d794096394872d20470e0c416502182ee15ba80fc6290c5620ca80ec1c10b9a206280dc4351d460f344105019837a070c40d90178baa205a80ac057015d404e41587850f69404639487e2a01f025479a8dc6a01b176c2e9881701ee402e0b98f3e98c3208c11a8c61047d402607e81011061401e2aa85669fc33f843cc8816a00b1dac4468762a007204402880b0a003205c0bb81929fff20947cf87630eca1ba47fec71d1b993fee32386531ff308d44114ff7901a00a47968c9519fe372a7fac769112a1d9262cce3310293ace3478eb2990f20346438831007631640144ff3821e372a7f8c46110213fbe40783c908693c3617d81f51e193fb639682f31f7e1d827bccf79102d3fae7f4835f105d3fa63df87cd105a0d6c40c4fe7905a1ee438c87e89fcb08dc4114fdf9fbe21147204c99901a) (ReplayFast.packedGroup 6 0x42d670190b4a287380c8a150b39c0642ca8a0ce03228139d67018e74a10b380c84250879c06421a6ffce031bfd383e7018e0ea48b17e43d152438d5e0ff2920c74f07a948fe3d08618a47b1f4430b523b8fa2158291cc7d109f148de17c8146a46b0be4100523386360c62918c31b04e538163e7879e9c0338047024dfb9c02260a732ce651bf537fe6ff897e9bfb37f44bf4dfb9bfa2612707cdfd1c1d42be8578c3c9cf739ec61e4df5981a37d28a2d145180945c68b88c04a297452c6fd516fa2de37ea917d14b179548b68b78bca9bb32d746ec516196ba4582915cb5b22c1394e5998b469cb32cc45a3515396662d226f5cdeb163942f685e8b1ca2b345648a9514fa2b2453a7b0cf61229d396e53f8a94a27729fc54b4e07946a381a8a3ca35228d382e7058a1c9ce3382c50d4e679cce39c2702ce05227537fe6ff896e9bfb37f44b74c63987e310a72bc8ad1cad397e4578e56a27322b489c4e63915e44e285bd0b7180545368a68e629bf745345e64e61a29a2f1a85cd0b91789398e85c8bc89bfb37f44ad4e019bfa38026ffcdfd1bfd42be61890ae9cf730bc8574df5982637d26fbcc111bed45165ec9144a2e32f5c8a2514b9712452a8b7cb87229537665b78dd8a2c32db46ec4e8996d63a228afcb691d113a1e5b38e86a27f2d947434e8596c63a126f5cb031bd542f65808dea9be72bfc6f9516395fa37ca6f8cafb1be1454657c8df09bdf2bdc6f74ded95ea37b28a9cad722a5453e56a9152a2ab2b4c8aa513d95a245528abcacf22ad3d765669156a2cb2b2c8b251679592459272ece5d22cd3d8e56291669cbb39745635159956245627b0caaf22b1456e556915a9e272aac8ad515d955245727a8caa722b945ae552916aa2db2a8c8b54f4f9e9e45b28b4ca9f22d9397672e91689e9f2a8472ece5d150542ee5438e5d9cba29ca8a4ce5d14ed381e5258e06a28f29347034e8394923a0a7adca471d053a065228e809ebf290c7404e7f948239fa73eca3f1cfd42d685a8e7ca17f28ec73e4e5d9cba42fa85aca3d1cbb39745115143944e397672e8a08a167283472ece5d13e145064fa8e5d9cba277a73ace5d13c539e64e28e789cef270c73b5085a10a39d2739c9bf1ce9397672e8e72a10b39744e04e71934239c289dc99f1ce139be4ce8e6e9cdb266c7375087a10e39b2735c9971cd9397672e8e6aa10f266472ece5d12f9383e72e89809c0338047074e659cca383a72ec96d1cba25626ffce5d12b9380e7018dfe9d1731147454e579136395a89cc89d1cad37d66fa91389bef37dc8434df59bea44ea6fbcdf7210945168a29140a16f42dc8595145a28a450a85bd0b7216945168a28f5ea16f42dc7ad514597ba451285bcbdb216d452e8a59146a29b45348a450b9a17242ea8a5d14b1e9d45368a68f50a17342e4789514ba2962eaa8a6d14d175142e685c8ba6a297452c7b0514da29a3d8a85cd0b91eb9452e5c7914aa29b2e348a650b9971642e28a9d153227945568aa914ea2af455c8a85165a2ca458a8b3d167217945a654e91689c0f381c89f4e839d06457a740ce8122c139fe73f916e9cfb39f48b850bfa17e28e473d4e73937a39ca735c9951cd537f66fe8e629cbb39747304dfd9bfa37ea72ece5d1cbd37f66fe8c629cbb39744898e5b11b2396272bce571ca622c2858cfeb216148a63b992279d1a20b284ad0951055489622e88109933322c64c4f559eaa20528bdd17b105944868908824a037406c4074f039e0620927cecec91f393c8e791882a9e0b131c7825135a26a204a881c1ad22054336866882c9e873d0c4125007a00e2052786cde51e1940be81788249fa340747e84f6d9eda20527d0cfa110353a6e74d882a9dd33ba440a52238f6220aa910ce17105938763258e1ca43f3c24382521d9c260fe2856d0ad10193f861a0882a9fd33fa47f05005a00a209290dc60310353dfe7bf881a9ed33da472052199bc60a0a90bcddb00d948560d38818a427068440c52119bba0382907c393105d48362e08818a417180440d4dd79bae14ca904c76b1049481e2ff881a9bab375423852058b6e2062901c5b9103148062dd8818a3ff08ec41151fd843620828fdc341105547e6401882ea3ef117c40851f5805220328f9c025101947c60958812a3df049440951ed8b1e205a8f5c7af105547a63da882aa3cf16fc40c51e58ad220528f1c58d102d47862cb8816a3bf165440b51dd8b22205a8edc56d102947662b58814a3af1f8c4164e479d8e391a8eacde90e2d474e6ee8482a3a3376c20c51cf9bc219b28e6cdd50185472e1ca882ea393067c40c51c78c4e20828e2cde50dad470e1d6880c9ca33b1c72851c183be206a8dfc1e5103546f60f1881aa377135440951b9868a20aa8dbc349105546d63d6882aa367077440d51b183c2206a8d7c387105946b62698812a357135c40951a989a2204a8d3c45d102146960598810a34710d440751a18876203a8cfc567102946762b28814a33708e441151999bbe09728cbc23d104546560588810a32710e44075191805620328c7c023101946363b388249ba7374c205518b8c4a2082880cdc122013ab609d8eaca31320646a78d510b7d461e1e1880ea30b20ac3ba86f11fc535766ae873d1065460e1cf83a3105e20ac3c187ae9d6f3fac75b8818a30320b43b887e2a1e3))) (q (q (ReplayFast.packedGroup 6 0x1fdc802527da4fa20ba9d5c97b08a225e29d4d2011a6e479a69ccd351a723d028f6c82f23da4c5a8c1c825074620ac3749182a74b4e9440c53a780ae05629d2ceeb23cd4e8e3968824a1d73adc87553a18522208a869d01921a54e7e8728820a73b07bc410539b861a38da9ccc55523b14e5e1f7849f0a314d9e1679366a0e31adc3f99070a72b45e482953938aa63e7a690cb4d26d23484836539190220fbc8d3538f90220fbc8d3512fa25e3aba9c6d0430fe61ada9c5c5ab233d48be5978b4322c24c8c5e78b2b26e62cfc5a68b4b16b208bc8af8dcb170a4a7491751df8f4e477a9b9cbcf26e54e2609b907ca5ef07bc8e24fad9f5a4bda9c3cb2110d62c7a9c2cb1103fa2c4a9c1c81b07424e060da91b0a6ff06a48d852e1890e423a917cb25245e2cec8b88b5525c14df676c9044a6f725ec2258978a5e3459c51492f122d94de653c8a88a5e34bc45444ead94423ab450f537797822f0c9bac29b0532371a9b9d32324b141c68388824a6e32d344378b4aa6df20bc6e68f9f0f2a414a9b6c73320b94dae588860d16253ca64128dcd1f3e1bac90451fda3fa21a47944e179c2e20b29b4cb4d169608c41138830a6cf0b246e55365a6ca405a941d28310314d966d88eeca6c71ac482453618dda1bd46e6535f93de387c4f6535d836a205a9adcdb11f594d667cf879320914d5e590820b163d4d5699e903323494d4e416917d207d4d4670b882ca69f1ac4822534da2720e9c72b534ba64214649a4c45b1f5d4d1e7559136a68b3ebc42e80b6a68737347cf86ed20a94d067cf9054a67f1aac6ea50158d221a2c347901510454cf6143828d1b8d4cee3e087b925f14ce60d6882ea66f126c2438dcca66b07dc8c75333969a08bc5a553318bbe1e1c8ef532b889a4caa997ce1f1bd24a9a996d32100a2127c406532ba01e1114994cde11b914c9e374878d1fc54c9641687bd1d714c8e5e086ad178534166829196a643384c0a98518a63f46ec8808520a63b20b48be8eb8a6373bac9848dcca6331bbc8f553179db23bb298ad00f1f894c4e390872f1b994c467759200a61f1e0c8f450d3a1a620ba981c4b926054c365a6822d169549162fb92451ca14c2640c90db26123722985d1cd21954c262ae920ca60320bc221930121b54c1e9808dc8a60b27bc83989ec9db7363476d5303896e3732980ced90f0a3bb297fd1790bc6414a97ecc09225e301a97dc81121b63fc297cc82f25ef06b440c4d7da3d635f435c52f59a6e47da979c44d088a3722978ce7d14f147b68f68d3323bd4bbe8df886723654bb66fa8e7aa5d74af46fa52e9962207bc58952e7944204e450f52e5904a151c3289118a05b07b402a918ea497205c40c924b0a96440481652e390422cdc0f48b4316222d5c58b915f16562e1459f922f16a645c4970d13f17a62e0c73052df9c72400440c52dd81d6038c81492751eed4b6e0f58f44a5b313d42798dcca5af07a48cc4e8f9d1e208296aced925354b4e40883ef234d4b4632086b2a59f3b6435c52cd8796468a965cf2d197e3e9295dc6fb2575483e4179019241d3f467ec8fd1203220ba964ca21226e287a850c84301de4282963d187077e3dda962c1d71d254b0e46a918711ad4b06537909314e14afe20d84251b914af66048f7d180d4aee78486f923de3a8c41052b98b92176487752b793de04144f652b581da4672959c819026205cc90a52b1860207c47a25077840a41da957c3c123453b663518ed8a55b464c955c08100f6371a954c6410d6a35ac3b652a79e323fca93bc813093249da952c82300aa3ee2933c5212182499a951c82b0eea1bdc7eb52a187ce3b2c28f529f92f602444bc529d9642083c58f529b8d72225c35a4fb99f72208a889c495090a444a94ccd4b1a8e477a938d27120a93b6e6978edaa52f35448f65295a0523daa949c787213d4a4676891aca51f324c772518b90420f04303918aa51b1e047cf528b9f3e482282bc75720ad4a2639a8dcca50f0c347e64f9798123e5c603521181ca4842942d029102d4a0e6e6855309c2479a940cfd71b563c1a93ecdcd1f3e49f293fc7310fd949f63c19052a4f7354c290527983de470a664ccc91e7d49de40983bf223d49d616882cb1b9549ce6048747180d49c644c8ee0a4df0bb4936c1fb1e8949ae3228822a4d33e7c82150ab9f3e405a83cd0792156372a933c4e91b99492e40c8eb724ae492a932c16703cd498e65a8dc6a4c310746e45259965e2cac9159258a4bf10b4419525d8dd21e0c7f1525b8dd21e0c3db525996862cfc5ab8b5322be44fc5c28b83245e39845e99170a4af17142e990eea4ab209437490551b6247aa929cf9f105d49461a68357249f20bc2e58818a49b175c2e390eea497152c8f3524986a220bc7cf9052a48f00f44064e299c5220828c3c03f230e20326fec06f00e2371a842cb3916a145ae58a8b229bdb2c545934e5d9cba37b27b1cf631bd942ee85d916aa2832a148b55169950a45a285fd0bf14e942ce5058a24a16b282c515514993c227ca739c9e113f1421e8438e729cd739ac7394e5d9cba3d3e7a790bba176452485a9143a28642cc73ace752281326664b8c989ceb39d484290879c1e421a808d0111059380e7018dfc9ccb380c7324e019c0638026fdce031bf539767018e5c9e9f380c7a750bb9c0642ea8a4ce032291) (ReplayFast.packedGroup 6 0x433c99650a1a142204a92ad255105549a69348824a97f438c40a5453a8a62032a42d48510553c2e1d08f0a9f173e2c40d5331a662205a7a7c3bf101d3bc68698ef0a45348a47a753dba7b6204a990d0cf264149c69388824a69b4d3440654bd8eee45faa5dd09320f952e63999090a96f1ddc37d87870f6d52d640c81ad06a241f2a59c30d1b954a4e89f9292a963154c8cf54af8df646d2a56c64721e21c8c38d8f9f26c249c2a55ce5f0026398aa54cb210c462c7aa48cb3b167a524459b54a78ee23c3c89354a598ce20c2a51d4a310353bf634f8efca947150c74950a9a70a42a441154a18d1a1acaa4fcf0f06de42c475c549da1722f52a4dc81302ce4ad48f75499901e0f248d15497905e406474f5131a26220aaa4ac82d1e2a475a94ad295102d524e763832f1e0d524659a938722d5523e6e694771a964782a46c81720964772a45ce1300ae1462949cb8328914a5e40b8787252e4a4a6fcc08b1bf15226814812e9d0f3a24a248b83227e3a1c9b88b4e9a9f1e2c8f54d479a8e353c29054398f8250e2a43c13f1d5552163c28f06a5274a4c40b54839bb6371aa40c8190f7a479aa3fc49f0ac94c4e41693131b9a1ee475c547d904a192c88c547b98e6371aa3ccdad1b3e3732a3bcda51a8e3732a3ad1931a22468aa39c82d0d1e4102a38c167236533e667e8cf91d5d518ea318810a8df384c02b80510a321294406546d905a0a247ab546ba3f633048db54699e1e1dc48db54678d1e1ae2a32c68f1021518e34791a6a29748ac5ab915f170a2d4c89f8b8322962d3c7428b81229a45145e78bd29e6b37ec7328f35279551866678cd31f694ed64bd897926f6403c40c4eaba59250f47555165a2ce4594561916928aa4ed279ac97b1e6a25e285bd0b71815504e4068e5f002e398a73bce772825517e22c9200a8bb13ac0a25217802a485aa2dd2df23b551660fe880ca8af2b0c2d68ac0a8ab28842758a1ea8932e148a58e6128915136a268b20a8a700e400691f4a8a331b463a8f68a89f1ca4412544d8c3a2c7aa25c55321914ba640a849f23394e169c292e9101951265e99170a88f27bc98189eca88b20bc3de9316a267205424f9132a8870a441c55441902a127c8cf5231a462032aa1cc81528723732a1fc68f0d654b065378a712582155c40c543d9442287ca1dc4eb02862062a1ccebd0aa6476aa1bc81723c222448ee5435861a46daa19c64b104950c61798f2e9ef7434c8be81a925063dec40c4c7798ee38daa17c8170a964782a16c3e7106534b640c93f50f86479c9f785dd08a620ca694cd291a5a1462a15ced9209135668be91bc9aaf355c6ac8520a4d70bcc9358824a853192c41250978842425aa13c1a903cd507e2e285cb283d50968ba882ea12f10cc84b92aaa847192c41254218ca62092a0fc82f22ea205aa0ec819283717142e59419902e0c1c417506f85d241baa0ad415234d505e02a880ca82b50247f84e799a8214642908d191065381e9f6880c9a13324468452fb90224bec34491a69e9f3c2419a8fd69f7b3ef440952c3905e20b41a68eaf1a0246ba917c53d10494abe957880ea6d72e949b5922ea6e72e949b59372a4b34dac5d29258a5c74dac5d292e2a29b2e948a653e3a7c64b0c7a75143a5864f8c8a14e75a7c64b0c73a4e719ce2381a8a3ce71228d380e9618e029ccb4b0c7324dffa58637fa707d2c31c1d39ce9f18e72a10f4b0c8434e019c0239e26fdd2c31bf545be5d2916ea1774f8c96190baa2972e948a55145a6d645128a4d3e3229145c69b59170a16f4dac85b522d974a48b2730cba51cc142e65d290b89cbb4b0c9f18e5ca8274f8c4f25411a7c6279a708ce111401503e77191b0a81b01048d4540b89222052a04cd2f1b123722795c68b1e55501e763832923d55016412872926813b467688e1f1c5d500e40b830d19f238daa00d3a305e64ffe86785209d1b3a343eb8eb71e3d4ff640890db23ed4fee415878f1d214fe6869917d1de14fde3238824a7eb139c26d8832a743384c1f893a11f5d4fce78a92cea7e31ef49e44ee5905e1e1c8fc4d099a123b929f6d3ed101d4fbe40c9201111e480a9f6c3bf23454fae30591c498cb203c07492af1019390e5a6862d169547ce8f98e4318ca20c29f4c80f077e10d29f3c0e301d6372a9f2cc8b1b954f1e41590d104de4f1a733c7c320813836408868f23ee382e76d86b89ce338447388a07140a382c4f6886313dd38069618e01132626447068e66a6e32d7c9b88b60a6d730049d18bfe9c2338449f1d3e3101a4dac40989dd01e2276a9f1c9dd094e276a9b5c9db092e2772961c80f11ae235496183cb1025382e4ff8e0a9ccf37ec73352e9a5d24dac41053098d021a24984531ba63620629f0c7851b914d267099348a7bf0f248d153dd8f0e3a429edd1f1109e38aa756d2e71d5a20629eccde11e294f5e77093d58fee1ad29e9c5cb0c094f463c291eaa2631e1c89853cf90da46da9e6c82d1d6e0a4481153cb92aa4aac4ab53c9905a3adc8d74f119da23c429e0d3c110454f1e1368dc6a78b2c440fb8b12a25b44b440c532fa65e38da9e1c07900fe371a9e0c0511f714efe41682911e5d4ef609f8818a777171430253b9866e3f5a9dbc2d125b54ed685990bea76720340f6918ea763387c8dd53af9fca21a48cd53ad905a3f0479751e9a3d2)) (q (ReplayFast.packedGroup 6 0x400aae8d4c3233d573e40681f501de463aaaed585165e2cac5a28b5722be3764a249259170653fcaae55cd860e38daae5d0291991447688e8812ab934b7441055c79dba3722ae2d01d240d3ff63928ffc9993332471b55c3979e4c8c74355c196763a1eac28e86a897512c40a55bf9c0226ec96090a92b0a27ec5098a2d1ebe29ec5468f511cca39b473b89f7141e28a473e8a79151245b48ab915116322064561929f22ce380c6f78e6b162e452459590b3167e42fc5ac91691bb23d8c6f68b3b1d0f2d5474355bd903202247e255bba0d24f2c40b55b98e5251caa08c8790735414608284af102547f68fe88209ce34154ac38f9ea28f38448a38e7128aa2062738ce11228e39c49738a369c23380470889fb20a2205ca0892b7140941467008e1113f650449c2d067140d4b069608814a15342a4410938520a2208a8a3ca31228d56de25095b58eea4672ad9d1ef1df24d9aad8d0971ed556be266918723dd38064dd8e00a78b39947368e6f13224a7c7015379ab0a20549608a8114523a0453d8a8d1ea23d748a88b1924b22c5c6f79167216645b473f9378a0a341449e2880cab5b4d5c82780831b8d4b6640a854b23b140b6816880c9b6b56145978b4322c220549608a8124b22d5c58b915f1bde51248b38b8322da44fc5448b5314f22cfc73e8b2914522c845108a1f1b6a4b62ad5c67f2a2d56a62bf9192ab4f49b46e555a59e1e1dc48d755a3905a1c84acf55a18fae4f22acfc82d0f82410287bc815090e43daacec8190a96436c7a0559b9cbe0064731559997823bf45e1559788aa2062949ca3725ce28a29c3cb2f16862d1459a938716513e5eac28d9b1b2e3e5c9648df5216642fc8b48f631bda2d04a488b5916aa457c9495431a86220b2acac2f3277d564e39a91d4ab2336fc6e652f98f861eec97c4ec390261bfc29d84911d8544ae1698821104a3c24ab5903d1e7a44ac79793a3245e3b12ac7c727223144be897882ea8b31834a2c558da7460b9c28c83f11045562ea10943eab13129428c552590221a5ca924d4d9aaa353429055878a32352428e558596fe50845be5583a4a2050c83e52639f96498aac0d1bb1aa2423aabfcf0905a646d2abec775238955ee76387871f9955e60f69196aad70b4cab555778a724eea861d0cf05a6430aabac2e71b9555ce9d187d9279155c640c936526024c42ab5d56b104955be2a18604aadb204c8f7882505a655ae3258820aad33b1c78487a9236d34166828ff8a07f369444292669b4b147428c8da51dd554fe40891a72a7e3e8a6ddd1d71b7640faab3d1a71af65052ab2ce23102d558e9b382fb1e8955861e6880eaabf433c29e91b2aabb2c9489f8b4116a54ec69d88812aab70d448d755599e121eac8fd55578b963eea9bfd37f10353eb60da8faca44f14f43024f0f9e1e489aaaac82d289e386a978c81915825154978555390221a34a9254a590463fe47f28245294934262aa8dc8a9bf205c6cb94deaaa340ccaa854b5903220bca5a83511a123abaaa8c3591f8941866e290609f6f3edc79f51f3848a47caaa7ce1307de491e92393b2aa9b0a1481151e9a3d21ad2aa5c3552045552634695478c8e1aca938c6fb24e155168c98d811d21443e0d481ad221e205aaa1cdc11b7e479aaa0cdc5241954fe34990daaa7b205c71b9029254e46eaa3dce1327420fd440690dd231d33166688cc528f54b1686792c4aa77204c81493daa0b720ac7eb8ea320b5482e302920b219e079aa9ccf071d8e54d2a9bc82b0f0e3c1a80cc1c12032205c2f6882eaa6b205c9568fd2a8ff51fc40a5533902600f4a725303a60641caa98cf091fae0b4ca3ed47d104154be0e8920aaa5b1c7c34587ecaa57384c02b91a6aa5300f4410552787863f72a92c3f5234d548e41582d31f9949ae37c926aaa4320b43948eb8aa3f20bc631927325d954764118d071a1e4eba919d233038d49ae9d1926aa9831c942904f9ba33a3e6c787882c9e7b3cf4a6088109abb1bac6ae551b99fa3cdaa8cd0e91b915446a88882eaa2f203c8259192aa2b10a42118f90aa271a3c81e53039bd24c0aa88d3a50e764172a87d25124ae4a12a86c3a31f1a2092a85cefb234d540e70995029ee70fd47b955099a3e3fc2a83cd611065541686781671d25540e79e80ad234d540690a8d0d1f8938367069192a10342046e554ff966e4e1c59a54fd9fd246e2a7dd0b1208153e688c94f79b52410aa7ac30f04da46e2a79d04b102e425c8148f3ea9e320b433f87bb208153be9d18729277d53b69d187d3279153ae4168e8d10e24f226aec4e727ea357431f918ca9d320bc40b909f1dae412c7cf8edca9cf204c1e083c31042539616991eea9c7204c8d490cf0a8646caa70c35120bd537e3c68ed2a9a34e8ca68524f869e0d6492754dd99a6466aa6dc8191dd6436c90688932405536632093f4a6574cac0d49214a9af1e9482453a187de4e82a6ac82f22f220cc35491f8a7030e7c9c054d3a7ee3bdaa68c8250c8e3d0aa67c6f9223149ae9359118a99b0bcc41154cb8e562092a64c80f085e464a73cc5fb1cf14d2ea60934a9c23384450c54119c22285a700ce012821531e35086a5106553160bb919ea987128c40a54c18d220a5c4165355a6aa204296ed2dd1025444e4449112a95b52b4412548f9b4a523a6accd5910354e869d08810a65b) (q (ReplayFast.packedGroup 6 0x5af670c8822a687148441290c109d24d0ab5dd36120a95ae6345864727195ade4128f9f1fe95ad67098f3d08b63ebab59c825102a56dc40984910df641acac08f9e995b54e465696aea9633af4a5856b18df2192c8025681904a192cb4056afa03a371c927912cad5b14744428520a4c310ac93056ab8a4216a48cf56a9902a127cb53c7712339470e68e91c2ad4b19f43428dc8a5fb4bf46ee92bcad472054245944aad431ee43999044ab63412cad8569f87463ea499253d1a7a220aa9a4cf3d26915a7689e9162acbb380cb2e569ba1620da475c5699811a04d490a56978fee4a6a823c82b208e372285cd0b917a15a56a568822ad273ad46e5835d20f9596e735965aa48b49142f74e89a2be3a249b88b52ad231a2caa351e9904a20ac32586f923d1565e9d59596aceb2b04af58a132bf22064a2a8a2d1d0657d45488f13227a458caf896571cee27dc5078a291d0257dc5468f511eba4544af98b2f1686451c7b090bd1ca64c8c5e792f11bde57f45959627167e3d8c5ac91691bb2570c85f8b3b21662c948a493572cea39aab47c7bd0fd95a3686791eeac7f54cc410566d9046015cb3690292c7e4e9ab45c68b0c8e1acab44c13d0282413cb17568790462d849b4955cad0b3cf4359568393de4c0c4f65079969a2d2c9998231044e41e2b40c6eb1dc159fe7368e76acfb4c34aae56579cca595ab3dc1e91ff559e63459546acef40740e99206aceb5864701567391063c6ab0ad61522914e261ab9388ace31e148f5566f90263ddc4308f36acdb0bc41759028acd7204c7bb91ef01d640a2b34c7d50fea1ae2733c82d0cfe399a85cce852171599e417965f9db2597ab17d0b51cfa57fc544916d22ae45948a8962eaccb2d64ae15663827e372ab30cf6b10ca3e62b2fc82f202e47e43dd87971b9149fe345927eab334ddc6ed9598acbb39ac7b1965ba29258248b456599cee595e7368e6f132659569bd8e02abdf2d4c89fd13f2bdd594e7359148aca34e8c92a9266ac0314ecb00564f807a3872994c455265237e2a5dd4bb10314166416867f0f764162b26c1672379592e27f93eeac930f248d1519984de46629acc82f09c24d647755647a93e46dab22d56b2c0532ce8db8cb31f99590e41081f904de3e92af3d5e71049590678d8881204558fe6878fe4a21736e4885563d92aa425c4ab563ba12e3f62b14d1471bf639b473b8e01142657e47ad95f51522453c85e8b2f22a6380c7358e73141e452485a8e7d2bfe2a248b691671bde57f4595955d168a2d345a59627044e3d8cb149169228642fab19c8192c6644b2b1cd5a523b558de66a8b4aac6b0c3c1368fccac6705d46e34d1f9a3e1472b17d5f31bde2ca4afe8b3f164a2d64b174c69965e2d0c5958b3f16b24584aae8e8716962cec63495ad16495766410826d2bb23f32b18d213192e3f12b17cb3b2b8558b681490a123e139feaff8e7d1cfe28dc97390b2ac4320648199620ac57405c8fc87cb27c158a64068e631cbe003c0098830ac4f37b45a094912c472d64b11559bab362032b12c9f72bfa283c9788deeac4737647435621a25a325c909559792f25864acb9328ac3f565c6e455fb9922324c83e4e859d0a57eaa17d09f1b6e50bab0ecf5d2c374544af9561992f637e44bc56179cfa57fab0ace031cd5521e5109487143d584e4aa843312ad525e6688cd7292d58461838fccac1f37bcafe4dd3878e374aa55d5eb142657e47ad95f515223c4c7328e6d1cee27dc5078a2f1ebe57dc5468f5122aa458caf88a291cfa57fc544916d22ae4544af98b2f1686451c8ac90bd1ca620347018e6b229245946f795fd16562cfc5ac8dd91d0e2cec5928ded209e52ac72e4f79a2fa06b47bc560d950239947368e771c02284cafc89f7141e28bc74195f51522451c7899159217a2064561929f25ce44f470191631cd657c48a48e532151582eacb8978ac1342cc85f5607860e51a2b02cfd52319580e7849118ac03204c85284910dea1bb493355cf9c26573a72dc81720961e6c84f5449807a47ba7cbce8d24f94de641586fb1fad3f2629d8fc8a15342a49bc4db5a15236d2960d0a925823e5a978d2c125e1524685494909cef26ec73b5585ab0a51228a5d585229545969609164a6d756149b55373ab0a4dca92cd58524b14b8eac292e2a7c74b044dd93e2a28726ec8a14e75937639d2843c9bb210d39ae4dd8e6a9bd742a46f5516ba15245aa8b7d58522dd37b68548deca1774b044dd90baa45b56149164e5da58226ec72e50bda15242f285fd2c1217d451e8a392c11cb544ee9609147227557fe9608a78abfb42a458b55fbab0a2e02708ce111461380670089fcabf3384451955f7a58229eaafad2c114f957ce8548b18abe342a458d55efab0a2e0aaf6d585170957ae70089faabd33c3c8ed55e7981e547aaf2c03d1e6d578e5908621163d570659f8b2516b2570263bc81705f60bf494a902918ee371aaf0c0e501de372a79dc26f1e75577e1dc83c5092257769fa8520a79f4f3c893508986a24222acbc97b253e565aaedc2fb059a07d417780f31e8944861cf882e9fbf203463c8fde9e7707cc79d4da9a08636a488c54f7a19e53dc8904da99b52409aaecccc71d1d4d2e867934aabaf3b1ca4650a5a14a204aaeacf1f19ce408aae9cc8b191a41f2898c39f074644c441750038522) (ReplayFast.packedGroup 6 0x203ca78877d2c26206494f8dfb0c8219447458c2d1872579c9cb89931cda39dc4fb8a0f145e3d7cafb8a8d1ea23d746f995f1165a2d0c8b092431cd64524b178af30c0a175c2ec90d51065490e94f896b1c055b6e540880f1bb25acc41583a31f520e84417882d102e209481f873b1b223664a028dab1f56410c9b1881529e21df4b09902f1046365ca3c8b212d6e2cdc410936103b62bccb6d503f9e1e205c6ec96b310563ea4b228825074220bc1d1882d102a1dec81f88191b4a487c8178ff510462084a7a96c32986124424f8ebd2da220343dc884900de01c4a99947329fb07549aa56c3ad6620ac6ec8fa91fea2084a7a9043103206a41d183a1105e148481096c3226e3fac90a904120661ac413794fca43f1ccc75e96d5211d36966ec96b310560e8c41683a1105e3ea4a02848b0a42354c847503f905a1dec41287bd207e3694775926728e643342488ebd09161ccc8ea96b7280a410c68d921f0ca248749218706a39b05fc8e656db953628dc40b92b72bd6281c50995f91eb657d489d8ac31ec242f472c8a911e2644f48b195f1165a2d0c8b08dd910324a7cb59882b1f5259147458c2d07420e8c61c95e7104a20bc41681d512d64f147018e7713ee283c5178f5f2bee2a347a8962f229239ac4c995b9272e029c04e90b1101a5b44909814321414d8e417882d0f7a4d8c9a856b39bb25acc1d183a1105e5b6c75d882524b61e1c3db86f1102a47642a693129d773764b5983a1105e5b6c412925b1bb25acc7d483a32db6205c98e83a1105e5a7c40c9059101e20b419488151d7646048c987b90d0e3af481085711fa634ccb6ec4331b915b6e6ec96b3074620b43b88814ad675acc41696db2dba205c412872927f620548ec854f1e2a475ab6ed6db2dba38cc8ce947f101a209440994c3219e3ec4410803d23de3c247eb5165946e4bc48b2929f2c295b76b6d96b3105a3764b6e8867104a1ca494090311f623f5c78388210de21bec409881523b23aec2c18f012d364674a3f943925be3f6441194c3101a20640bf96d11f8a01c40479538adbb5b6c41791b525023764b5996dd263a20943788815264a20b4b4d931309165b0ab6fcddf2c2725544ab961308423722b6ed6b3289e20b2b6dd6b3105a1dc440a56d39d965b4a9f0c3e309ce146ab69c3e30a3d4dc63aa9044a483174c3024f2190261bec7de4ef38d561aa44198d5b1de5444e26691a2a1ab0edc93091a0ac3f4d8c80253ab92f24eacb0f4dff92d637fab6cc82f0f925b6268ac80d2d1a1acc35a86a910660edc8d08d15083a43546bc8ed8adaf108c8c9525f92aa255c213925ead1b1aac35a56c18a42499cb604ee5932659d26c2cde920515b563ab927b1f3d5aceb598dd9073e20bc4128815230656dcb6a8d852d9e3ec48da919d28fe208478494c31d7a122c772880d1bd21ccc424803d2d1a5b5ab15c2ed276d36166c296b32daa2054adb8dd923060e7c41788252c56530c8898ebd093e122c6f48733101a5ac44248821007a5b5c8678f2123de3c241688e2325095b5e41296b1104220347ff9065205e508479b8823052207b486f94d785da3fdab15cd85102a1ddcb6a880f2b6e37648c1839f105e2094864962b2346464c6888d331db21ad4a6b86510c821d7c29a93d11c46501c6e488171fb2378c21392ad106601c4765880d07c6146a6c2d6b32daa361440a8777101e56dc6ec9183073e20bc4128ee5219258acb6b81db2d92468c80d91931a2234cc76c92cf0d6a194432094d70a6a14ec3af875927a2388ca038dc91fb2361c21390171066167c2f88ecb0bea146c92083e3079d535e41788250a42499c89b8d5329763e7c75b94d720a93b9641294c322263af424f8733101a5ac4410803d2da2208c8178647219e482478491eead6b14f49e956d7902a1ddc3b88f0f2b6e37648c1839f105e2094864962b2dae5ad440b8ee50ba646fc8679370ad6b37648c1839f105e2094b5a91bf219e4ffc28c96d32d86354c9d0882106ce0d947ff90e510195ad66ec9183104a14f428c96d32d863f049d096b510420d9440690e50d65361640a87772b6e37648c1839f105e209440c96a31dd63e7c6e687c923aa464c6c285551a5e480a6c2c82f1db24b3c8248d8527c15b6641785df20bd5b5e40a95b71dd6499cb1593ff0a7a46fab6acdd9102a460cadb839f105e20949d1888d0e3a1cac7fe8ebd10465a8c8ce90c9052220643bb8f1d0a9a424c6a985592c560d642918ed91c262094395882327465b2435a88210eb63feca0381e92a695ace6ec839f105e460c41288130df614ec40a96b3092256047fe56d3904a508ca67569dad3a57c2b68c80d00a2491a987c82b0dd24c3ab67c81509224672b15d0d3105e20548648ee5102e06a440c96a30aaa3e7c76c962aad9b1ee4b65d0450d624102b64c825074620ac37c91eb073e20bc41283a31056508c9ea96b0a5b70bb496d4ee5902a20bc84790c70a9e3b647725371902a37641cf882f104a0e8c415908f218e153c8178ed9104641141488eb71e3652ec9d194011d5244da6ecc81b1d2614f44125161a2c237649b88b56acfb208c5b0967cad8f1aa431e86b49ff3384c7fc4d8b905a10bc20f904b1e2a41046c586b8ab97205c83e912d1a0e572ab62c2e710455b0e40c90210a425b0689b907cad7f209432586f32231))))) (q (q (q (ReplayFast.packedGroup 6 0x39dc7008a132bf23d6cafa913b15864eac41082d3166e1dec787853d15e6433c9918e8b185a30e4af38bcf102e2a6c95b94f503523d844fb91bf217a283c06280c7145e3d7cafb8a931e2644f48b195f11ca62a045468f511eba4544af98b2f16864584adf89932b72029c054809d015642c4b1892132a3a191cb65551d90420b4c4118b612a3a3a2428d83ef2a9e42844064e8990322cdc4109137027a05046f3904f1b962ca40f58b3f23322d6474496332b0a4c34af755bf958620649e28e771c02284cafc8f5b2bea44ec7b090bd166e27dc5078a2f1ebe57dc5498f13227a458caf88e53151a3d447ae91512be62cbc5a19161253e380c4109323179e39acadf914914425a2450f5657902a438c51b94551c223d6cafa8dd92d6620ac412903f0a76281c40783a31f520e84417882d102a53c43be961312d6595c73b8e01142628b47af95f7152644ec3de90cd16c2208ca39899326a24eac41082d3166e1dec787853d15e614fc29a90cf26463a2c6168c392bce2f3c40b8a9b256e3c4c4fb9159141e42f45148e7d2bfe2a3c7a8915522c657c472992e3253e06a470191bf1cd603140639149216642fc545916d22ae4544af98b2f16864584540962f22ca2c8458f929d1bde0844afe96871656589caae80fd1cba4ccc9ed8f772bc2084c406934d2272395c8dc8f9f074a3b1ca1552e3946e51547088f5b2bea281cb09896b2cae39dc7008a13145a3d7cafb8a9322763c4c8ac90bd166e4adc4fb8a0f145239f4aff8a8f1ea245548b195f11ca63cf44109323179e2b047ae91512be62cbc5a19161150259d4978826f25ae37bc03895fd25c620345959627169a2cfc7b18b591d0e45a459d90bf164a42cc59091491aca39ac701897b12f2113c82c55b39df256cc9b390a0a757203c6ec96b310560e8c41688252a26264c3258fa9074220bc40a94f10efa584c81f853b140e14f461c8c2d1d16318c73d93232bce2f3c9d588191586545c5798a3712d639947368e771c02284cafc8f5b2bea44ec94f8e031cd639cc5078a2f1ebe57dc549914f217a1dec607881715364adc7899149227a42d479591631cfa2d84af895ff151e3d447ae91512be62cbc9c3915322c22a04544916d22ca37bcafe8b2b2c4e4b047b18f2922d2366485f92c921654eae40a90e31bb25acc4158825207e14f45798a370a76281c40783a3105a544c4c98fa9074220bc40a94f10efa584c4b58e651cda39dc7008a132bf23d6cafa9455145a3d7cafb8a9322762a04546915b22b242f43de90cd16c2208c325968d0a7e14d486793231d1630b461c95e7179e205c54d92b71ea227dc8aa8a0f22c628a4af88e7d2bfe2a248b6915722ca45446f795f32bfa2cbc9c38b2b22a6589caae8b4d16964ccc11882272d8e1ad435193ab1c0639747359149216642fc8b48f63158206a48df80c5018e402468a90592b364d9c85091f0a0b34f8486a88329a2b345440656cb8d161aca68ad3e11a2940fe6ec96b310560e8441783a3105a3ea481f96cb20b2475c3439516ad973764b59882b07463ea41d0882f29e2203c81f882d102a1df4825877b2c8a20946d294c30ac6124424f848b101a5adc7cf8821208640bcb65803d2a66508441190b10f721ef474c96431e6e072c6e6912d0972060ca1b4da59bb25acc41583a31f520e8441794f1101e20b43be904b0ef636946cc8d970f2a5014a3c90ff1b923b648e74da59bb25acc4158fa907460e8441794f1101e20b43be904b0ef63c3c4128da52086487c88c56cd9db21ad26d2cdd92d6620ac41283a1105e0e8c4168fa91b4a15347cf96cc9b4b3764b59882b1f52148477583a1105e0e8c4168da52d865b2ca1b87b91a8e37326d2c8250eaa3692b66d6cd1b9940fe6ec96b310563ea4b228825074220bc1d1882d207e205475c87b928de5b6c198936310425a6c24f8ebd101a1cec01e8e1d20855a6eb59882b28de5b6c18e903f1bb20e8c4168f0110463ea48eb8f3d2d360e84417969f1032205c98e8825298a1484a4596c120fa3a540a1813f0e76372c8218ced19ce3feaa37d03f1bb25acc41583a3105a205478088231f52475c79e969b074220bcb4f8819102e4c744128de509425afca60946f298a208483e951d027e4e6ab6dd6b31bb220ac7d483a1105e591440b903f2d3e0e8c40c88151e02208c70d9363104253d4b6d94c30922127cb68880d109201bc03894fd2a655b6e81f919ca6c72094b6ac64b2d6e3fd488c848b2daa467a7d5d6bf2d6d4e6e40b90292736372a81fc8171bb25acc4158fa92c8a20941d0882f074620b4787903f1b32365c6c88de70e765adca029361208640bc4108dab2842208ca7a8fab26c6206440a96db2986127cb68880d109201bc01e81ed00e237f4a99933d1e6e40cc0ea816502de465c0808feb199e473486556db9bb25acc41583a31f520e84417882d2c8a3c3c40b8825207e1cec6c88d99280a36ac7d5904326c6205440c96b7104253d481788232842379c290902129165b6c9218feb90322084406803d03da590c819912d2a023facaf09473218a4d52921cdd92d6620ac1d1882d1f52205c41283a1105e40fc39d8d911b3250146d5904326c6205429085191a325adc59b8d9728f22c8454d8ac3146e4adcaf59361140e284cafc8f5b2bea44ec7b08a8115223c4c89e8deb1cb2) (ReplayFast.packedGroup 6 0x506c302552f8a7a3a4a8e7c8150a7a1ca43b891cf2a5e51f43bd8f0f2582509640a92271026124429e8f0920ca46ec84795810ae63e7ca128816a8fb3c3ca3e552f8a7a3a4a8e7d1cf103220543b88f0f0e5250dc962952f244e203cb4591932346208c64f882110da09b413793cf206640b4409849127d2203484781ed212615d490a8817029a0c34b36cf171d6940b640a91931d4640b4a61849123dd40b640a8819205a2034a73814d211e424c90a502d904603a40f694e7205a04bc78b80a52cda423c2ba8816993f205440791a32c923b0c6329561245e47baa1bc80f103250dc40a9227203a327c410826d04de464c81992651026124484790930aea485440b814b284d327e9328ec2a86f14f474951cfa39e2054a1b849110261dc478787290a7a51f6868955928f9473e40a94370922204ca618f0f239e4b14895901b23dd473e4078815286e127c40684911026122ca6188190ee21df478787290a7a473c9179227203651ac79b901d23de327c0b7946f104209bc8c996912066208c02893b303da01bc6fe90ad267a4d546f18c5b287e545ca108817232e425c667930aa8df20543be877b0e525adc4179607102e40f433f9516a43f54548d251cf8a7a3a4aa1bd437101e2054394853d0a4214643be92271ab6464c8d18d271a2239e495492d10c823c243ef86b51b161aa440b9607105d43fe6fe880ca86f14f47494d159faa3fd2841d083102d40266a9919e9dab3b5440b52c19e1e1dc48fd4f2ba98a44b2736d093103154b6323952d1b7e410a6b2c58723254a4641592911e0d3a1e2a591d8a8573cf41be91d6a5231e3c2a78dc89e23204c7889290a2734c7440d4e5d905e5adc410529982ce3c2aaffd5ff2532147a745d18723454dae9b58e8aabcf579c745551faa3e3a2a846d08d1d15318e6318e8aabf328b4afc55fd93ee3802ae0cb2d1eba459c5a1961b2c1e458459495c09bdf0a248b2c34f1e3d50f65108a1f287a598ab5ecdcb05ce5af28abcfed104942de4078dc704de42dc41052e399fa4b1c8d1551baa36372aa77d4ef0e56208aaffcf9f2202354c81b4e7d84de0d2a882c26d22094d4604d836d1f895a269d187291e5d57be37887b6a61b14f49dd5585ab6246829d0d3a12abe1462b19d3a3289e408aaa7c8232d2e40baa8ccef12a313a2694d8801205d510e1769442ad97335c811551da04634047575491901e49841db907a9bdb37b4a4851518a3214746d08eeaa0c75164831522fa45e59129d5ceaf0e8241529e2d3cf236e3b144104c699bf639944bd897901264f2aab1d3cf104139de9fc8dc8a5234a44409536b905e4dacaf355f7a30e3cda8c5d18b101938561368e1523f94db678486fb23f54a469b09290ab8b06a4ae25019835a406499d936d105d57d66459214a09b205c415830f209a3f32af9c5eb0bd244427adcec7279d4f9640c830f27c93a0e9d18fb8a7cb0c34819950127ca485277ed4210d654dd69ba8ddb1df9451640790b78792468a916cf0f1e121eac8db549da93a48b285ccb61104641e467f8b53163e44fc5928e6116762f4c5a790b9216d45be8b79144a45b48b48a25171a45a45c2afcd5f91d0538467088f5aabe357e47ad4e019c022852739ce01142557aeaf58a12a10f421c7394e6b9cd639ca8a4d087229137ce6f995f09be337c4af94e839d0657d27adcf5b2be93a0674095f69ebf3d7cafb4e6f9cde39dab28c2f32ca139c67388824a417482c8d85693ad26206286ad0d5101d5766aec882aac0f0e84b034e5b9ae6396a66eccdd2ac558deb1b8812a1c7438c40a54afa95e20aab6bd6d7101d5ac6b588824a9eb53d44155635ac6a20aab08d61110555936b26881aa007400c40855b7ab6e2052a08d4111d5d5636174958c9f373e6c40a5527aa4e203aa6fcd9129bd556e1cf955aa7034e0440d54e7877e539aa06c03d281941fe9d1907e9ee3530c7b84eff9e1e3bfab30d661102d5a66b4c8818ac83590441655b9ab7220b2ad7d0cf2b5d4f3e9e7882a9fbf31bc7ef55599e1e5562a97d01d2a5d53ae78794eaa1373cf484d54ed9e1e53b29abc821166e4d5cae056378dea12748d45259a4b258dc63454b990261a1c8d186b3230e55b26d2d6df2b754e1e5a19387166d4476784964522395b0e84b8f3ea1573b648554fa9a2f24122767c82f083e412c76c8eceabdb1bec71153198f064c628afd15f2bd9458e8b195f0ad671fdc90456239676588a6ecc53d2481502e412864b299d40fe81f881328162054248919ca81740fc409940b1e1e3764b59882b104a40fc409853b074220bc1d1882d1f5220543bd96c3102e369478494b920c95b0e6ec96b310563ea481f8813104a14ec29096c31aa6423ab61cdd92d6620ac7d4903f10260e8441783a3105a209429d9343280a3e7c78486ed2d85595e999955ca07f3764b59882b104a0e8441783a3105a3ea481f90cf0a762054b2b8eb90f724f14a61849f0942122c40695331042192c79453c5a33a595e6ec96b310560e8c7d483a1105e20b440a8825207e14ec867877b2cae530c24f848b101a3e7ca9988210c96482478491ef230e468ab2bd6b3105620546ec83a3105a1df47d483a1105e53c440796572096464ab2bca371bb25acc4158825207e14ec503896b101e0e8c7d483a1105e20b440a94f10efa584cb2b8819278a)) (q (ReplayFast.packedGroup 6 0x4074409922f101e406c8c98817205240347bb8f37255a10840eb94c31bbe32d49a592cea8c320acac5881302ce51849f38cb8a16f548485b968aa5cb121c87950b78a724902b45d497104a205c4158815101e4f7c410958b279e0c34a90952f105a150c9e9881906ae0d64b4593a3216e3f849b682cd20ca3fb49728dcb21b21cec3998ddd223a373491383b929823f2495c8d1922f142de9d18817103206a4186830f102a4f7c41090b704de468c9f4808902ea4ab440692151e7e01046488dcb19d607d486284911bb15486412952f2a4255dc8168f0f244e47642ba9192aaef5484a97882d24ae489a9aac5c52add54864129521102620bc4158817060e562c0da88152a5e20b49aa95771d5e34048168f0f05f640a496f91d8a05b20b47e08f1eaaef205c415836b2256422a9aad5211026562c4158817105e06d440a952f105a34549a48fc12c814d2617d8f0f069a0d4481488191c7e4762a90c82b102e20bc18393df1042525c9e7552d901e3ac48c986b32d5f10bcb525647a9764792ac5cf8d1049518640982c9203659aab45d52f27593456a9793acab8f20bc2a6854f1f3e571ab6fccfd2bc1582e9568f3ea4d73c3c8ce4f4d83d23e92a48d065292249d2a9dc2e905de54ec7a6926b10413d36409902920363d328f0ce1328f63ebaa70ceb729c13f7640b880f08523f7468991e0a967461c7ee500da52a4034a59561592d6203c8b69141153642fc8349615216531a64b5880f1bf631a4732960b2dbd533e32294cead6b37dc8574f3b80e23ceaa4bcf0f18b1571640b95c52a79499692b86049e173cec81955bd903205d4ade552faa5e2092986ced90d69598ea1d9662a58b530c8ce566d8af22a629c6cd7f23b9476ea5d91daa9f73b1c2aa854b1c7a51129efd3df101d596ea0d8eaeab5356a47834e43902a152c8ec555d9c222a44789913d1ce628b47af8a8d1ea23d746f991471ec237acb0d8b2f22a639ac5078a292c2e2a248b691672c1e2cacaae8b452c4e390c7b194472cb54b862a992e0a92337747cf56818e765a0265cd01b0a7a32e2a12ccff23f932e6b2291eeacd3039c0798dcaad731c9cb5c90cca02b158c2b991baa92b530c84750ab905e154c2aa90aa9b87121cac05335905e0c1c7ea52999e12508488c4cad902603a4a99543786a20e2a72ec4cb21b2415278bcf171045497692e882aaa5f2054394952f10561dc472e848b286e3c8c3e087ed23b255142aa8f14a86f205472e849f101a1244409848b298654bc41587710e5214f440c8fb1104200f4a1b8ee3195a5b44411927f0c8e1a2c7919299266a370a94cc815093e20340279298995b206440a806f00e2476484992272a8a3c1c8c985771a6632b4a4a54378a7a3a4a993d3271055397640a952f10561dc48ce4dd99c26055c28c552f8e5214f440a952f1bb2530c250848b0922127c4068f8d03b20e84a998e5c9bb33764a97903f0e5214f4a1b81db07420e8c80a882f20824044b348604a86f14f47494dd99bb220543b8919c9bb354bc40a853d2cee3e341d0882f1bb2205c91385cb10324084394903f03b650dc0478cb9284a423a65cc327196a54d2a12c8150a7a1ca4a978f8d244e54341d0882f1bb2205c8ce877b1e1e172c40c903f2cee076c8109437011e0284637809f284a46e41878dc719725244a7d904120fa4e340a78ffaa9232054394952f207e14f47c692272a1a0e844178dd9102e4674787877b284a1df42e588192cee076c8109437011e31bca78868b2922208aa12cf8d0a7a5914a125491902a489c2e588190bb214f48dc830f061a37f46e3880d19725244b3694bb258a354c2ac85251db20fa41f191791fd14b167cf92690d623fa2b36c14d2cd950de7598fc529f70da4a7d565f9f3e597aa97d52f286e31644095437902a50dc9628729245e4c34a618491203647ba986d52f233950de40a943710261244a97919ca86f50dca9787290a7a20549178f8d244e40740f3930d0942122c24f880d1e16499434787ed292e2084b2796b52085525e39488150c963fd4b5ad4f728fb36fc75e52658a7a3e3440a9227203a499494c922f1f5e469403891d928fa152cb5a941b102e3f44a4b92aca8fb407440a947d1042593c82192691ac2473c8c9547d9fea5adc8c98d61239d4a6640a8e1300a23efc6d44f0b9e7a3f04808530daa5e467287acd5321e950dea1b881510261244a97919ca86f50dca9787290a7a20549178f8d2d6a489c986882f203a506c40b8f0b253251f4a6184a10916127c406901b1a2a2084136968b104607b4b688051218a37f499e9461292e465cac591a49a2b3454a059646a8fb15c42cc93fea86f50dc40c952f0e5214f440a8f8d244e40740f3947d29861284245849f101a5abc410864b1fea5adc6d494f7105e384c75e8dbf2a5a54843f6882306a24d243478cbd196a01bc9aa56af902a203480d9227103209b41379691104607b402890c523b24d5484996af2aa951f640a92271f1a1ca429e85710a3214846a98d5b28f9327e81e8820a8fb40748d191931a4e344473c91cf0c821d0c82151cf9a82206484985751a6617bc725923b0be554be40a853d0e521dc4a9791cf28fa1dec78794252581473ea9791cf102a327c40788131d865ad4abb8821105e205c4369606993f473c40a87711e1e1ca429e922f236e) (q (ReplayFast.packedGroup 6 0x20441fa950aad371ddc851536390223e448d356db9e7a51947975307a60e20bab2bc82316c2595a809c82b105e35d435190130f0a3e743aa91f8a6171554864543f92f64bcc4bc56559cca59fc4fb8a0f145242d497396532caa2062b11cb2d164a2d0cb11546f96822cfca7f8b24a84f3cf4a32868d2aef5334811522590221a341fa9224a23b52ec8cf568b8d1240f2a16c81123ee1a246b4508190564d9c840543590564d9ca1a8dcaab1f2094323958e997313f49005461850a0e2a85bc2e9216d345679e8eb70fb63c7a995d32b10314596416839f22c955d617695749f1b40f44124d39903234e48748f8ca01b20648068f9c9f1b436c7c65465aa5e5192806cd3921d2110c7c655cba14247baaabc49f2191527663e8fd2a29b0a2c6e351c7869e0a147b352eda57a4bb26b4c8111b921a049fe508ba11620aab39c82d2ce63cbaa68d4d11045369e32394a0acbb33fc7964d659aca47aa7a1c8250a863d0c6b1906aa877345c8fb53bda77a50ea9c4d38910314d5e732967f1ce628b47af8a8d1ea23d74b0d89f7141e28a4b0b8a8922da459cb078b2b1c222a44789913d22c6451c8a790bd165e454c9c3916126ae589c9da965c9d0b3e4474288329abb208441285031aba13fc9fa91511dd618fc6d3918d1ad2471a742d5090a49421689f90851d0a4534991949ca16f0b9c4128f731045533e39594ce9ba719341f58dd2a62b4c5440c5593829628da922c8251e521bcc904534783de3e929afcd711aea4ff2a23d44726be205c95b88129e3303ec78c8812acb70fbc7f8501da03a596aa1dd43b268d478639883f50a394ef627593bca70f2cbc9c355cdab9a205a87ec815093643f2882c2c7220950ae787942a9cf3172c30255319b22365c6cc936ea45f14d46eb5093902e37742a9881921260d5c0d4939aa9d3571ca7456bda30a3e7a9ebd4c310563f5c91484cb23dd38fe2a58817036a38fa7f6d52d2c8f37246c193fcaa5b35fc8c94f719db6464a7c6c55523a14f4e3258824a113209439296beaa4354bc41688152a4240fc84493d3219e3e341d1882510563f042a191a31026461c7b882e905e6208c9fb952d102e5724a9d4f719056468c40991871ee23c6a93bc7771db13dc69148f7123dd3e367c68824a7a74224a97882d2a4240fc40a96771d2607641d1839f104a20bc7e091a327a649dc40991872c8e0ba41798fed10463c249fb902d2a5a205ab23c813103220b41d1882b1e363c7491491312cde47bc40b8103298603ac75a9646a4ef20ac9bc86fb22ae3c72844c8250a7a4222a9bd0ab1031422640a952f105a54844419089074620ac8c99537102e468c41281d9105e40fc9e9881906ae49dc8c393d72b9259ac95d8e2b23d603dc93a88210c964f5471653d7901e54bc416952121120e8c41591a3104a220c417836506ce4f7c1df86fb104220348f590e51dc21fe49135277901e54bc416952121120e8c4158825110620bc1b28367102a204c93b93df0df6203441091eb21ca4f5a844cf8d104954de415882f1d6e495c3c38eb12a6e3bb43bb9088a40f1ddc3db501f8ffe3b829d6c3bf00822032a90d52f2a424eb480f9229240e209280fc8252a5e20b49d688152a42464c8d18fc1240e408caea901f1026461cb5e8817244e15d4ac556bd902620b429e8f7124d63cdc08180f720525af46f486e91d79407ea9793ad292e481aac5cf0f23b1481e4168fc11e3d422675b8ed91db6422441753ad904a54bc41693ad24ae489a9d6c825275a340ca97882d06e24e8c9038813102e562c40a95212346461c8c9901f1e12338c91790cf039a075c8618167023a3b14832953124aa47ac41087751d8e489c88a9295249e39e444291e121ff020487f522f9a06204c40b8ce320523c249d18e2b2986489c29e922f1c32407495c924d20ca49548f58fd7104636043fc92450eea5942ae4d5c91025407e40991871a064e8c75b8d11205a433c0b392272572493473c94c31e6e40a417688230c8e38646d486e91a4e13fc1f38ebd1066407cac94e79a49a433c68893ff0a32349c73c86412232410c37886e90e863bac877502d902647bc7bb8ceb20514eb641292071026205ca97882d102a54848d191871f824eb47989229244e47647b89251249e3cdc81482fb060240c49568fd0ab173e3441255c998ca5722903c825102a203ca9091a3078a464c688952f105a3f042a186fb240e562c7eb8f3127463fb47c69227092249349548e78a40f150c932558b8a8654bc41695211f82205440b958b1e624eb47738323240e40b441793d310320d640d492ad1fb242da816c817069e06d49568fd923b1481e40b8543102a54bc4169207249e4ab47e890b789224792ac5d5210df6150c40a880f2a5e20b48d183c5232634449d18fed1f1a489c248924d255239e2a90c8252a42562c2e99226ab1720aca97882d2b16548485b8813205a0bf417d8f0f1f82408c40a92272aae476480e88192126572ab4ac2f32d2942deac5952f105a3f04a4b8f1eab172094a90958b0ba6489aac5c82b2a5e20b4ac582fd05f6205c85b88132a42489caab901d24a2493c40c92ad2019562e40b882b2b1642dc4099521102a54bc4168d152346464c9d18d031a225184913922f0a7a555c95c924d249e47ec40c8cb905da208c323902f1b521d0c1f6942c9973) (ReplayFast.packedGroup 6 0x1ca479e88170a9650ac82a904123ae568c9e794770f861df4aeb880e98bb35947939549105a209432388230c96208477a882b28422054a61848b0922128424f87291a5a204c40696d1196a21b4136805103da00f4a99806f1e5a371c8fa9197219e05940b78c5d199e334c82a940521963df441781bb2395359679395492842206440b88150a962094a6196a10c82192c32886471042208c248849f1026203480d805103da4f048ec96d72346464c68282ed1d1a34449fa91e71aca0b4cb3c56a185223efaacfc491102934b6248849f10262034169964e9abb14046ae4cf399e6203ab5cd6b91059397672e8824ad375a6c4154dd38a7e374ab40d6811049385e74a8f32a69f20b434791d6a437206c2e2921aa8bb517440c4cdd901a204c410803d079d4b8e41788171032177c0e24e4b902e20640bb8e4a9c9f208c40681fd1c9d3936411880d03fa3932722c80d104218347225059a0b2203a85cccd9217157feaff8f9e99e733cc97150938a9a424a9ebcf0f27ad4f1686793c49de73bcc4174d399ae234e272ec4c51cb94e463589390a03b172c80e52e1a5c22052972d2e5102937be6f7882ca6334c6441550a3a14620aaad9d5b31025396e6b68e5aa7773a549dd4cdb99b633726acd52f1ab143ce8798814a65311449944dd9a7463762ad0cf0f2b41556eaad882ca237124440a532da65a2052890c4911029518ea9794629a93548440d56599cca5962a3bcdb328ed3c9eaa48819102e209479387530eb235241d1839f105620bc890911b1d521ccca3b4d49902a20642a5882d1dea20ac1d0882f0bbe52043de87331a923ae43bd936e9e4f552440c8817104a3c9c4168ef50e5220ac1d0882f0f7a4d3c70b4f2787460e7c710882ea243205c40a854b1dea4cc4890882caa93206440b8825102a22543aa875b0ebe2084aa48f271a5a204c37d86ed266e20ac1d083a3105a567c35896a09e4f3c9c40d4d2d902e530c265903f02ce203c40a8f091b4233b48f7803d101a123c696882b07420e8c417882d1cce41ec3de8e17209635ec75c4d2d9dea1ba44168dcd073e5b62aa4c817103220943ad8895284220542a586410ca2191caa491d90efa464cb6b91a32a2e3444696554990462054aa48491102553f6952880caa9320b440a88211e12530c40b88190a96132caa4849f2b16203499693bf007a07b417682e72cf33fdc79b554999da468a9adcdb326b54f363ec93cca70b39cc9c295fca013205424590090a4539de40993db23de325493a540fa1a6172c8de56e78d1e5b9a77ac8152a5e1dc495a8ef523665b9c3478815219e1dc495a8ef5281e2064394952f0fda5a3c8d887c1105e45f47bc88170ae239dc75e4ef58e523bd440a8771256a5b9c05395492a26208c34788210fda59e48678167272e53f4b685679902a1dc4a9791bd1dc645f440c92d9102d5806b0088129deb204c40a87711c695b9e40888152a5e1dc495a96e71dea1c643f6933b1b7e46f4867967920d6204ab3cc8112cf2208c77a8719102a1dc495a952f2dce1fb499d91bd265a433c6e28dbb1f8237a440791a326261acca10903d1042537cb5481671e124ffcb5694c3101a3cdc0f694d727813bd6407881523464c4cb7386b30ee23bd4a6f96a91e121bc4374875f0eb6526c6e6848b24f615c2b54c811102a1dc4b3c880f2dce40f441091a32626464c35994210d721edc7eb82d30e52475c3f68fc10fe220bcb548ec710422054411880d03da01449e091d9233a3414176857f1ef2530c7fb92dea9bf468c264919c9deb3bd4408881523265b9c3599421207a2084b3c88230ee24ad4a9788130df64fa43db880d00a2537c40b918f237a35649a987ed1f823a0a8c7c81327d2203c8d19313231e46729fcd0cb232d463e8678823101a01440f6881529864cdc8c78db1014a3a0c82a54df8afe162c2c394df0ae139de374878d20aa36cc7d64ef5902220543b892b52a5e5b9c8d887290fda503c40c87bd105e3de48ec56e78cfe1a1c40888150ee24ad4a9796e7219e46f440a8ee31032203c77a91932a2e155473b8816adcf20543b887292dce19fc343880f1dea51fc8c995172036203469988171b9255149fc952d0866591435a8fd929263872a07d52f281e2052b73d6cf10254ad695a88112dca0e841cf868f23ae3f5c3ad86b2a0b74b7c2b856e5a56a204434796e50e52475c1d18fd6a98b20647528ebd298a41f2b72c6e90de24ad4408882f0e525b946e68d4ba33a352c8ec56e58f721a3c3f652b5a56a5b9441752b587424de41d0903f1026059c95a8fd71f623c24410905b23dd5b9681f96e51026059c95a91a3203647bc676833b1fad5b9640a96e507463f9c92d933723395b9637d8fd6ad435a84417543f9cca59fc737943f13255b8e8628dc6adc32044a9cc68f234d3c2e16382cd1d6932b640981671959400e80182911e155926b24880ea8734f3ca898820a87f50fc70150358c8240d2788c821166e4daab1bc813077e58dc78853fb84da0b341a552a590460bcc95251819b02559a989d187259a204a75dc49110295506aa08f40a9bf537c99b5243a136469ab36d66d15354736787947e9fd7204474a92d3272e3cf49d187dd1e5d3fe67f88fa31ff153f6a61919c99db461c78484cf23dd3a5629e8824a9173cf4148938ead3f204434686b2aa17)))) (q (q (ReplayFast.packedGroup 6 0x37043aa926b1e3e495c927881720523e0476394631e5a0b4c8f55463904a192c410803d198e33ec6e38dcb2b6e32d46ee8e1d1b9a0b4c92a545b904200f441690cf02220474af08f2d19f633dc7c08f1f1d5e3c3c920945a9f03495c96f908e9fb7192c410803d0c8e208c0f683ef1c26433c3029421105a44247ed828b24d646bc92b9251199204447c0811d2bc23a0c96f4cc9902e208401e81ed218a47d49db8dc720524b2c6648c9b24e93a0e67d8f2ca0171464935900aa31f07640e690cf2986463c741882d28c620ac8048825102a124424f8813101a05bc0b28cb72816208488a8da90c8e208c0f6922718c249544128da9284214742488813093e2034410803d0942530c8138ebd1dd641548328de91e4a3cb48148cff102e372c92b95fa98c320344108647104607b4a108813007a20b416882ed25625754b278f3725963cb4798903b18c2495c927949324c6317c6528831102e371c7b48077293944562488813093e2034415940b104200f424584a1105a530c70991150c0a0fd4633882328424a640f694f91ffe3cdc86291f51d7a20bc62d8c951bd2483c176926d2baa3d24a52958b24ae0d4440b88190602371c189807d22e5483e8148dcb102e495c67c5115aa422042633ce130922204c24f880d10562094a058821007a122c250882d298618141fa88231f7207b417382ed232e47d46339115194e3e7c9074ca7904a41548328ff71e49483e7be8755105a530c7eb91eb1e1e3b1c78f920f24ae329c94a8c871ca94456a7c9114996f463c40a90091d0620b48678cb71e7a20946d496a1234d32de40a946320123a0c0ec81cd03ae32dca908810996f384c2488813093e203441590cf2816208401e8f3d105a530c30283f528f6208c65b828510e207b486291f51b8e1244409849f101a208401e882b105a433c92a86b31d7a50846f492cb24ea045c9148c9b235e495c6645115904a530c88c90431e121be479291151c2622146828ff69b6336c47f15009904a1444a3181d90e3a205475e90092015420e3258820a01753bcb448f3d234d402641586e91e1e3f5aa31ce83231e07640e690cf104a518c2889521274620b47f891a71e7a426c8128f2f1dce38d480491d905f6204c7fe8de70c0a4994928924f0b36205c6e5881920524ab480554639d0620b48c794c303b20734867880f2a42518c84188150922204c8c991a3230e4b0c17e82fb2b160ccc79b8fd10c095476417882d069a54727e8cd33105a15d47e88817255a10cc814924f2a16208c173954ca587468c2488813230e127c406848b094254844088825105a530c96193bb105e49047cf96b7102e41944108f372052369c786956385da208a961c48b094237a49618ebd2d6e3aa4ab153bba34612444099187093e2034a6193ba9e8b502c9e253bb90265484416912b2aa646dc79b882328163e14410881903da4eec40b8f452051420e40a91932346344419583212a42204441294c30922127c250848b102620348c38f37210620bc93492271a5635042eb86411f2220cca84851ca107464c7639521101e20b418388171d6210bca8588231f0a2064841926f26053d161768f44a8c72094741918f03b2073486794632a422044412882d2986181488c904329f23c246d08d61222a0fd441188150922122c75e881324d23df46f4882f23965bacac5941d1f9a3f543d483512692492aa0ec82f10260c0ca0d838d283a473ca598f36add70d2ca0d96e99f0a2062a31c64b104234b440a541d905a2064afd8f8505f6372a8e5c82f2396483c1a8941c9d0754bc408944f1d062054250849f28c60fd41f283eb09165ba2944cd2d10415ba64128fbb219e464c8d18d411a225ba46b09507106653dc94456e9a346464c688952f1fea3374706946507a61df491e8e4d22fd541e6b195069d07124440a518f82ce463c40a5353898e468a8c7c491102549ee41288130df64c7c8355625acb25892a6fc815254620ac41286fb23d63c0c32396a11046594479854d7836a06b4aa45327a7d22032948d2912a42206a948d291105a3bd44125291a522205440b839f105e0e8cb4d869d2a2d4a4694893271b36366440a8ebd211d4c9e40a8817207e4c9c1cf83a3104a20bc3c391851f3e411475b94d729bd4a4640a8817207e4c9c1cf83a3104a20bc3c391850a9a3e7c82288251d6e535c35a5327904a0e8c1cf882f0f0e4614b4d932723b2352c2a792911db237347cf87c72089535ea6b88149dbb20bc40b909f083e412c76c8edd1dda1d546c386bca9af191cb50882305e63c72a8dc813105a4efc17682e726ce546ab54cf0f23c95abe40791931d625abc35954df902a1ddc6ddcd832a2d3afe37d91569b071acc6c186b49997384c05b8ccb05223afaaa4d549102e438c40c4f3b851e3cea6e2c54b0ae15656aca882ca0f7433c0b391771025333e963880cabaf203c1e491a29deb3bd4a97881aa6b7205c40c854b2a864d6c75e5549902e2064aa488150a96203c8c986b30d6a360c8258d7b23b13c664f68f1913dd568e6ca8d9b288d31766c88d97288d51be595946e9acb1324a724f2782ce3e8290dc78d0dd247aab6cc82f1f3e5b62a72d4e51025552640c88172a92206c74a921aaa93552440c8f271aca3174412864b104220b477a881510561244412882d2986127c4069533219e) (ReplayFast.packedGroup 6 0x383c73789f7141e28bc7af8a8d1ea23d746f98b2d1686458465b512f8f0245fa65bd62f2ca6452494f899099f350c4411540383da4312a31c82d28c620547879403105e0e841a88cf91c7e40062b58814a8c720bc1d094631049500e4178303074220b41a88eaf19e233e4412946305fa2054a018811299e49ac73694c3225a400465e8cb719a1500e416882f07420c0c41283511d5e33c4a318f0f28063364670912f19f233dc65e900919a2530c8ce5463905a20bc1a88f8528c6208a668c8131e6e461c8d15009905e0e8474f882d21ae4fb48048f0f233a530c6685009a36e1bec8044cd19e1e0bf48ec88151cda3f1ca4c9315225a33444108ff11b8e384c7ef4cf7905e0c0c1d0882d06a23abc6788cf9104a0d2c7e68f0f233a530c8008cf719e2204c80d8f36a003433c86b91f0a807500c40b882f06060e84416835119b233e48008ce1225e432474794c3219e44d2747d1d9299e48b48045403902e20bc18183a1105a0d44757940319f2400466c8ce1225e209486b8e8e996f33dc7e64e8f902a20b441783512042533c9a9900899ef1bec7578cf719e23364670912f1dc250843258e8f27da2032804d1af27464152a31cf1f1e7a551a7c0c8252986122c7929340ac77203c40a91d92c76464a6e0cf3725be5742653cec7060e3a42932d3a30e5259cc79e91a6ac1705940dc91bcac57530ca5f528fa30e468a7b5cf6b251e3f4a955cef5104935ae6b594d3a9a6079ab73c8252dce3bd48d38513233935ae8be87ecab23433ca7b95912085541640d816723795a9eb538814a8f751ec4124ed583523b52a3dd47b07460b4c8db9505105e468c8c39193298635ac6928f9d1a66423a692cd0327460b4c1d194210c96191c41182f31a4a4e5c40681ed1d065782692d0390eb243aa6b5c80f28f60e8c16991b72a0a20bc86891a323263444137924f1d6e35ac1ac93c71bb63e7432886410c8e208c76086b91a8634949554d6b9a220e8c6b5962b01d2059c40691bd030e4b1ab15c819105e530c1d1962b21a617942f190392c160fd47c888231d824b42b05c5190a4653bc2d08ff0ac5720bc763905d1dda40346b187450eb21d4c6a18f910a3135ae40c882f102e55242ef8d6aaa0b530c1a8908b1032438c40b4d259a86530c1d18d25237a43ac3ac875307ca530c8d384630a32565476d877d2589349669290cf2a0a4d8c1f294ef0a314aae1c894c307463adc8bc883320ba43ac2f485e3237a205c40c811106b240849558f3e9ad720bc7638eed20ba40346b586ab0e8a1ac49b1524f85a651ec1d18815249e530c77f919d211e3a148db524fa8f6463c9278f9b234635968c38d64a49f51ec1d1952105a6554c4128823244e434c9289257249e58acb054e85a34639b477f918f07463a1440680e501de3a54412922724ca434c928939a9d0b548440792c719e632247f5906f2db64b4a7c5cf8b104951ee70b881aa99f3c3c8ec4e939b02464a877d0cf21de3a4c41294cf281642243258823274651ec408903f05224094a778f312b163ec474287b6a8f7433c749940b299e208c412864b211251ecb6493a31d8240f2a3dcf0f0f6e352c78154cfa99e2092742c2fb21263c0a98fd4d7236143be40983c92149534e8c791b0a7733c3c9dc52b99a4e20caa2dc8250c82516c7704e6d8aae39b2924ceb72491463e8c78824a5eb4bd4967520b902a4674805c77d1c195a163fd882eaa9b0d54aa6518fa31e5a147cd96851e1e402c409882b0df63f5ab42d685105a076490593a3235e433ca778605249a4ae4b448f3d2016204c8c791a3101e0ee484791f726c6166c81a88191fb7556c41754198ba21764a0c545b9ad61ada905d20b2b6e433c805918f1026482c37d91bb223e344ca2d9685105a07647ed8d2729a6208c7c190ef102218141f28d5f257220cc3208ef7263d534e80588130df6463c86794d30c8e4c7e98f876ca1df565493d520ba8b65a14416900b1026463c0ec81cd03ae433c41593c5101e5484905919d1022554c877941b211e464c8d18823103234cc6a08d11078a3e0c1a88e85105e19047ce545ba31e3c3c8ce4fdba016204c8c790cf0a4a44048355685aa5e5a1440a877d1c1943be2e78d5f0bae205c8dd882f060e48b2b42d18f2339402e8c7900b233a2054a97877d1c19402e416882502ce463c0ec900b2d0a43bc7ed8f8310463dcca9088109fb7463c93550efa31e43bc787919ca1df059c8c781d9219e548440888250c0a4ae48d190b72326146488c904329f234441f283eb0de2499c8bc90eea1eb148482194f921e95a16805882d2d0a3f6ca9088109fb720ac8c78f9b03b207340eb920b24ae205c95c8fdb216f4e8cb6d86b29fb70764415882502ce463c86785192186410c1f283eb211620bc8c991a31a2245e2b42d00b231e07644158f9b2d0a3c7a805c825105a059c8c781d9039a433c323864b10462084805882b2ad620543028fdb24d63e0a7edc82b24ae493c928881724d646749e79521061a3fac40695e12c160bb4786560b902e40a441591fb278e50d413781792c15402e80588149f073e0c416500b904a463ca90881102ce0764867900b07de2034412918f2a42204486781d703b2059c80583ef1c26181432588210c8e208ca10882d039a07b401e8fdb274642dca0082ed10e2516ca3d90c5194e)) (q (ReplayFast.packedGroup 6 0x4102ac7c8152a12321ca97881b0ee220ac1d0882f074653c43be958eaccf54bc40d90d3102a1dc44159509207e0e8c64381a922fa42747599040a2432054a97881b101e54240e78c870ee220ac1d0882f074653c4412877d27d2464ca8b92cd101a5b74890908f1fb234cc19283271db2387435a558faa2e205ab03c8150ef61df4a97881b21a6535cb2f5317a62e20ba949cf5f25263a02a84d52f2a1220543b88f0f2c0e20849e78ec72b1e433cb3391bcab1f563ca9788252a1220543b88f0f2c0e20849e78ec71da6599c8de8817101e5524415877d190e545c7588dbb23465a448c996d71ae6378c33f86411046362c9f98291105e0c0c18295ab28860e2c2d182f327fe5ab4aef94c3101a204cb68cdfd2da1563ea848817102a203c3b88f0f2c0e20849e78ec70efa321cac7909f1fba1f5c6c54fdd990e5424aa48825102a1dc4787960710424f3c7638ed3101e1df440b958f213e3b3c20f842f1e2a56ac41583050606108c7ee90411b761ae496894430ca23b6c9fa85c2a887542441288150ee23c3cb038821279e3b1cb33882b2d223f04411838b28860b9c6e596212c6209bc04c92d6ab5742c41a89040ab1f542440b8815104a1dc4787960710424f3caa4882b0ef61df464394fb0a9a153cb2f83052b1e42c41a895ab2081563e40a8e6d2a121dc4787960710424f3c7638ed32cce205c4158fc7225a026404d826f25ae5564ac78822acbf597c4175667902e2054a97881b101e1df486994d71d9e464a769c825102a1dc4787952f1036581c41093cf1d8e5424aa488170ef61df464391b121a6535c80c882f1da63e7c6e6936f2cce41543eb854f1b5e203c6c591e29da7206c8d890d3279e3b1c40b88150a9a3b4c40994711a8e40dab03c8252a12205c40a877d0c96360c407904b2325542640a877110563c3c643952f10365424183960721024f3c8678ec510415426417952f103620543b8882b0ef61df47878c872a124f3c8db922d10423b1441290cf0c9646f4904928b261a1cec2ac8f7aaa132054a97881b105e1dc44158c87061e54246ac90b10f7245f43de87d5219e206435c87f324d2059c83d882520ca4154409882125824d841378487204244b2934d509105e54bc40d92690faa1ae43f986ad0d521aac40a877d259e1acc3de8ac310321f5c61c877b0f72511c3b8882b1ab2433c3dd917d21620c3c06380c5185a321c579947927fe14646948d19103256f486788150ee220ac64390651fea40bc9608821104609bc99e8dc72066484c90c8c9d09be41b48655479946e203cb0990cf12d620bc2458491093e2a048c995172bce41547fa9479140e34c454d8b371642398c65b5509902a1dc4415830f1d8e54bc40d9269018e0314417877b0efa321ca8490d3237a433c412969110464cb49dd81652c9a430c9608e5d2d86530c245849f20363e7cb5b880d1e6e410c41081ed0202508413796d1218a371c05293f8ad8754bc40d90d32c9a321c41290cf27fe14647d4cd19105e464c8d18d411a22349c7798fa89cbb433c8698815101e592408c8e5d268620848c9881904de162481096c2a7772094763882f1026464c8d193bb0ffe3b6482a8d33098e423a9ddc815102620bc82486b51f3e43643aa93baaa1320bc40a877b20ba54247cf8824aa132054417877d1d8e3bb476c855920ba2094a84881321b2423aa84c8150ee220ac187877d105e3b1c7768ed91bb649a4a97881b104a5a44411933d2a1246f4643932d20ba1d1486785592b46366434e86ab061a031c062877b1e1e059c0b295871a8e3534a88848b2592474c94f926709c62b0c937880d1cc650fca108d290c963bcc4108dcf278e07b49fc543faa5e2bcc41786a312d620543be880f0d3a584ca1f95fd1036059c51b95f1227628b47af8a93229e42f47018c870ee220ac8618165104a5a444fb8bcf264630b435991290fbe1a3c61c89932bce594c5088a292c2e2a3c8ad913d22c642ec26791a2a177380cb298a07216642fc545915d1eba586c59791532176459cb0796872cae040401b9303abc23cda937d0d507d25352a84c8150ab23664a97881b0ef63dea934c82f2a5e206c40a877110561dec3be937f23622064869917d24d24174a7d948109c23e7c4125269aa5e20543b891b31e1e321c9e2528ba51620929ddd1bb1aa2423a7e8c8150efa54bc40d81a91fa15026a978ef51056420441788190f7a3d04a048d75288a36048c95409a812464a7e8c82f10321ef4a97881b21a63d04961940923254b0e4078ef12325420640d83a129ae46f27f1c813035220ac8148fe32102038c0b991f1064a38ba7f1c813101e0ce4193966b252a461c8d096dd88425b7272ac6b30d0e36ea643c72910494dbe86994d726dd483e41786a926c954668699518992b1e14824565bacb6204262dcec7060e47aa94cc7711029385e70b881a98cf206c0d6839f2379527674094551451524ea32949298bf015440694e72345524ea9791a70a2646729ccd399102931864168351073a46ba67ad1ef19ea38aa918c2712462032288ac8190a96177c7a04e3da2e6152c71e4da38a32368c6de5135a19e3a548e050dd9042508470490dd1e593a3ea368dc699ef33dc40a5009902a438c67bd08f233a49ac7ec93cf0eee425a65bd1471ec257acaf88a911e2644f46f58e591cca) (q (ReplayFast.packedGroup 6 0x57ac40c9455145a3d7c5468f511eba586caf88a911e2644f48b1881b104a321c955969116c225ac0628bcf181e05bc0b290cf185a2054a848c391c363ae48eb8e67264a264cb5586872c264234250849f09165664b1492ecad77152c8ec4eb3aa122054248919ca88b15542cc9444a8e751cc6438eb310464cb4b5d882f2a5e206cb1b81c903aa031440a8167102638cc85890cf104a45dc4108ef51056058c0b5950923b246746a58e97298647cc2d787c11c7a38fcaa49361266e062c9d551f3904620340f688151cda52ec7e281490132026c8f98fb89d675a4441256bba8e654bc40d8e33219e321c0b388132a1220543dc8825233a352c86c96baac6f54bc40d947302ce204c407896b1c662f3c8678c87104a45dc59b88211dea30b44158a0502c605aca848af32c6e30e48eb934f0d0e19fc3458eb31326584c4118b6121f2534c1d0882f2bce4c8c3de90fd102e2a6c732967f102a2a048ec8e6d2d3143f6719952f103651cc4128ef51056321c87c94d3074220bc3dc81671026433c87e50f9aa5e206ca398167102638cc8678c8729ae45f499d882f102e43f687e90f8ac6f203c7199473219e321ca97881b02ce204c412917710423bd441583a30fb64c7c8d8917d267620bc40b963720e22034a1086472d424a92719d52f103651cc0b38813219e321c4129177104254243f68f3d1d721a2c41182f31c6644a487293e9101938cea97881b28e654240b388132346131c8ce5473a8e6542471952c3aa12321ca97881b0fda4b0c78a5473902a54bc40d947320f6575c410912121a653d4955882b2a12321c656880d2d8e4b1440b8d5903523ae43f688191e7a1a1c3458f15288a3b644118793202e1ad402b882505e61ccc7fd8755224a07bc8cf91c521554b16a97881b255620aca3995d7104232b4406881305a6203c86994f52a124764962949b2a4e15fca5c8ecead8f54bc40d92ab105651ccaeb882110260b4c89095092d8e54bc40d90d32a1243b440b8d59035243a48d056c79026461ca4d55d7a24254bc40d947321a641eca848c87101e575c40b96c71ab206a43f688190d0e4f4cb46930d21d24ea48d083c707764fd2aebd2ab1056575c40991a32ac23954632956ca24351cca97881b039e4482a39d07b2a5e206c955882b2a12321c40a91bd074620948eb8eb91fce1a1ca39864b0d6a4c343f98ff5248a1564285919ea8e7467440a9473093e2032a39d4c3104220ac40a84912a6553d6a9792ab210220aa83dd52f255620ac840882ea24354bca848c87255620ac8908fa10d0e475a890d52f10365424643881525de46fc86992ab10563e844128eb922fa205c8ce90ed1a961284b2f5509990e54bc40d88150ee21df43bd882b2a1240fc1d083a3105e53c4890881302ce41eca7a881728e646fc86995370352599c98b8819290237243c98eeaa8e75424643952f103620543b8882b074220bc1d194f10efa203cb09896b039e448440994f5102e4adc54d907b28e6264c8668b61104640fc0b38a07185a30e4af39323179e20943bd8af32326406cb6e9041292a3194ae48d331fb22cdc9998ed91d8e58349c99048a08320543be952f1036203ca848c870ee220ac1d0882f074653c48c996dd23464484409901b039e53d440b903f20f641040b3882523de55b467683252c8a1ad49048fd91fa6142c3ff9021281153d6a84952f1036321c40a877110560e8441783a329e21df4407904b232541eea84952f1036321c40a877110560e8441783a329e21df4407907b2096464a83dd52f103620543b8882b2a120e8441787bd10320e8c81f90b10faa44844098167190e53c4412877d1e1e205c0d491bf207a2084169907b29ea484c09b8fe32cd603ac9ed818123725a4410b8f16a9eb54bc40d8f0f102a1dc43be9509190e20ac1d0882f074653c489090b10f7a40fc40981671032205c0d491bf0faa209481e882120f60b4ca7a8099013640cc8cc81e910465ae42859020a0f7205c415881305a653d440c81a9207e059c7e2907d225a026404d8137233207c47f15121902a1dc4415952f103654241d0882f207e1dec7878c872242433c0e5907b02ce2084ac790b10faa1ee43de907121f2205c8678825102a56f47cf90d90eaa5602aded5bd104a191c411932d1032433c40a906520aa53d4376933d266e423c81094bb225a0524b3d50f9904a43e487b96baab1f54bc40d9509102a1dc4415882507421dec3be958f102e4df4248908ea6fb20bc2a790f926f9563e40a877d0ef654bc40d8771105654241d088252b1e581c54d8a811cda0e8c6439473132620bc8668b61104640fc89081d520823acc0b38a0520f62cdc410816302d6072ca788c2d1872579c9918bcf15e6203c4b58c692c2659fcb4c85530aaa3e7c76c8dc91d264122b4cce73228e20645619699253e4b9c0428f61209e380c51695f9217a39647358a91141e3c4c5149293227a2a348b18f51165a3d745a1961b22c22ca459f8b592c46457cb07917122ce2f4c8b68e61151244fc73f8b532ca64da44f7810d13d9581e2a7854d0af2597aac7d08f09222052890d52f224246fcac79537902a2094a9b88170a9a153cb035537aa5e206c86988150ee220aca84882507421dec3be81a922fa54daac7c8152a5e206c3b8882b2a1244848df83a10746321cac7917d1fa2) (ReplayFast.packedGroup 6 0x4adcaf58a2d1ebe2a4c546915b227a458c89d914f217a203c40a96bb15363d447ae961b165e454c98f882f2366433c869896b04da00f45e78dfd26465b14b55851927fe40341fa83e507d6136c320967d24be5892b62c8132986122c2508f371f3e40a481796c4a337433c40a8e13265a3764ac3882309423e7c323904298db54848d98815101a52e4812952115e62054406849f101e4c748d994b92746438c54d8a37256e53bc5408c3b066e30b4af38f0f233e39b419082fb0e56356438e8725105e433c4b58eb72506366439d8c6d1c26148c26d84e70b4e466cb40920f26ca414c59b8dab1e061944358925f08c63b928cdd681104131b64118815101a127c40780b7234a0fbc6368f992052342c8cd8fe510d220841e0906298db208c6618c6d1b8e01cc669807523363f9491a88691c8952e624f90cf26424e5c8d24d59a63a0a3c77356cba63a0a24b6552f79bba41ba7e7c3a320aa43ac7e74fa5a842191c3aa8fa525ee208a9a3d34722fd321e787926b1a9656dc6968ffe9dab434c3ba87771daa4a0aa84c80d263a51b49df82e700a207b46e591191e72331c955cdc71bfa00548c855edabda20aaa97c6472a5d3b3640a849124d54b0e6698dfc9d2f3c3c74b5019835a0d447e354738c8e10bc20f952fad4a1aca801d00310213d6e2bd9192a00737f480151dfa1a606d47d691df1eb53ace4078eb1085e35a298ec80f263a3acc3ed952f103651cc81f90190cfe1a1c8de90d32586464ca8b8ecd21d13acea39903f2a5e206c75992ab105640648de9509190e1fb46ac92f9102e545ca5c94c323394c76a9792ab1056206c80c9081105e51cc81f91bd2a12321c98e91d729e2205c3439516a0332054a97881b104a433ca39903f2a12321c80c942b293e46c4a6b882f196649ac1bd8d4b28fe128440696b71f3e208487290429967527c6439019285632ccaa490d52a12386c8eb8f0110464cb48d28faf18de023c65d8dc721da4f62a4fd0d52a12321ca4f8eb923ae361c3439516a93f54bc40d81c9190e3acc40988252032527c955882b2186205486a9473207e5424935958b05fa43b4b5d8d4b28fe1284736912d101a378478a87ed207a5644a1095d8a03332ccaa48c871d66204c955882b104a430c40a90d528e640fca8491b728d63b1c87696bb233a352ca3f91d909422034736901923265a4480d842f0aea208c78a91d7207a3bf4924964322594066a39881521aa5424a3f880d233a1284a618d4b21da3acc40992ab207e54bc40d882b190e209486191b71966552486790d329ae4064b2f882f1d7a1a1c8bf96b71f3e53dc8eb8821205e5084b5090e5007a07dc41182e705da3cdc992d32d1fed32ce86a950923b216048c950d5904a4354b488822a1ab321c7598813255620ac41290c31502205c867881528e640fca84932d21aa32a4655828d19660c1c4179325278e2084b5f96d4a64b205c7598813255620aca97881b190e20948619473207e32cc183882f1bbe4adc54d816f219e30b45038815146e5424579949f05fa32ec61c8e1b263a4c94a788fe71f5e579c4c99613018a25acadf96bf0c965a04a628f28a1ab321c996952f1036209440b90cf255651cc81f9509102a435486994d722fa072489c81a9105e1fb493f829110321a1c3478faf234a31bc84e93291e2a3b6498b92011bc24d647638dc721124f1466a882120fe4eba86acc87265a3acc409952f10364aac41588252186205c0b78165219e2054a39903f29a6031486a908b236e51acb48882f1d8e5544a10864b10423704a7d94c3093e491c40680a51bfa00f40f68f37232e040486554fba55620ac40a94732a12321c8cf93ff1cda44b4b4785990d0e53ea6e0c8250c96208441794732a12321c40a90b11d721fb4b5083730d6243947fd9049101a07bc3aa849f2d5a47148cf8d532809554641290cf102a542464394f720861acc35a87330d0e1fcc75e8ed91d72467c6ed85551cda371caa88818a1ab51cc81f8eb310264aac4158c87104a430c86788152a12527c86a882f1b8253dc82187331d7a467c736904d225a5a3c2aa86872d9937064178c871d66204c955882b104a430c40b9473207e192c41096351b8220943258821105e321ca4f92ab10562054a3995091d8e0c84696919f27fe39b4896968f0d0e51126e0ceb310264aaca39903f1056321c41290c3102e192c41096350c8e1904328949f28564cb486788152a123704406849f2d5a467c7368fd9225a401cb4784db0b32169c78a86870cfe4164219933ea1ab321c7598813104a527ca159473207e4aac415932d2186205c86788152a120c1cb4890d51f6a192c4108dc12c6a203424f93e11e55370632588212842205c409803d03da437c6e08d0519ce40a27dad473207e321ca97881b20861acc35a868710024dd47da50d5a8e640fc6438eb3102654bc40d92ab1056430c40b83072c22527ca6990cf10324f8440690d520861acc35a868710025044acb8fb5197a0bd4733829918ed43566438eb310262094a15932d255620ac8619473207e508432595d91042586486f837b1ccd4f86a398c87255620ac41290cf102a542424f93e1200e5ab4b55919f0a32136c3f68e3d0b32169c1f486870cfe3c5484b90d5298e3754a6c86b49ccf54bc5798ac115362a04a398a371d66281c4098817256e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20344118c6f18f207b48c84e49902a31b41d19521263e46cc86794d321a64c74793811f0922392440c926b29de3c7c860932127fe13a49b0911928522084136826f2af2335c6e38c6f27423f7a724c3a329a606a440b8c6d1c9253bc392871d204a3c3c75b92e526dd39261d194d318da548498f8e491e4e46cc86790d322ee2084abc8ca187464c747668f1e9c9331b41d194d3263a06647668f1e98db0e8ca90931f105e46cc86794d3102a31b472482fd194206a40cc9033102e4094136958b104215347d54ca1a63a30ec1d19521263e204c7248337185a579c540914705fa3c3c6368f27146e46cc0b78a07105e534c65090cf21a62bcc4b5881510322b04aa49455256e5aec70895eb15362a445168f611e263d7c85e913d151a458c7a88f5d2c362cbc8a9919b2d96408c9e58eb72cb227dc50792f12c1e586439587250e3a2d8494193232d02208459b8bcf24b158665608a9b146e2064a2a9549256e57ac5168f5f151a3d447ae961b279659644fb8a0f25e2583ca378e1115223c4c89e9163228e3d8485e8b2f22a64c8cb0c8dc7179e09b465f8b35163e588ab0cc8192a924f2cb2c89f7141e2b0451b94551c222a44789913d22c6451c7b090bd2bd628b47af8a8d1ea23d74b0d8b2f22a64e1c8b08815195e021c0459619240256fc2708fab10422cdcad6962ea3374e8ca9088132a9239241998f0f07464c7c41791b3219e534c40a919b1cda05f48cf94c3093e122c2508f37101a5adca94519ba74654845798ac11c922a044098f27146e2064a2a8e111522205478796bb15363c4c89e9163228e3d8485e8a072a924adcaf58a2d1ebe2a347a88f5d2c362cbc8a98c69263a30ec1d1931f066e30b4af3832105fa0bec63691b3219e466c406849f2b1a4e5c28c93a12052264c1f88c6f1f3259fc6618cc513ee371c5e08a0f25e2583c5e7967ca3374e8ca9088131e4e5524724833305f60e8c8d990cf102a466c24f958d274240a4010801f1e6d466ea9083a323664c7c41788131e4e20649d1919b102a392478796bb1536552495b8c69263a30ec19b8c2d2bce0c8454082fd18da28dc50390cf15e631cc64294c30222574486093ff1f32169c661897b1b8e335472f8faf269639044119665104207b477e9196accb4e8c7d54e5f95822064a2a8e1115223c4c89e9163228e3d8485e95eb145a3d7c5468f511eba586c5979153270e4584051801b1326397cb3f8dff13ee594c50790b325e242fcb07916928de3d8c6f69664990b54841d191b3102631b4724880f102a3c3c40c8f272d764c7c41793a323362bcc5608a81146e51547088a9115363c4c89e9163228e3d8485e8a072a924adcaf58a2d1ebe2a347a88f5d2c362cbc8a98c69263a30ec19b8c2d2bce0ccc17e82fb29a632140b78ca1219e25ac91b80a3132659fc4fb8a0f25e2583c9b98647223253e482187430e661d1475e93ff24ce1bcc4108b372cea36a427383ed24bd4dce409882316c20b9c8148f37007a00dc59a936926e548de9d188151f5e3904411924710423fd439d87331d7a5afc9334e418c8e0fd46d44c7398de31cc63c8f99022a04447204e4998da54844098f2707464c7c41794d32366328486790d3101e4c7440a94ef1e5e3c7c6818eb70332335c724919b06c648dc660882104da09bc6e38df918f631bc63991151f5e4e5c4068fdf201a00f40888d251f31330698e8f2f29de20648cd95491e3e335c75b8d03219e20546608cb51b8e37e463d8c6f010e31e49008faf28ba13849cb9345101948468149210a68b433cb5b8de50de640a48779211a42250d265ac819196a4d14b409089262131b6a9088131e4e0e8c98f91b318da20648e48359264a53bcb558821297233068678cc11e8952e640a94b9101a20bc8678dfd1996561c7d556ab87464c94a9088131e4e53bca6991c9263e46cc8699579902a52e4abc880cab7f380cb29914913264e5ca09532598da20641d194d323920d5c75b81a91532205c0d5952110263c9c8d9816f263e20bc869931d1876205417d83372b1630b484995e7264a56fca988ffca64b20bc99295311ff94c9641095212366433c7d551c9aa420e8ca698c6d103206a454c88131e4e205c40a81ab236605bc98f882f219e4c7461d8f1f2c824094aea83372b1630b4736854d2bce472468395bf1f562082adfc813260a2054407958b0a9e15341998a811e1e41a451b8a07219e5484579896b1f5656fc4c993971dfe3b247ce951720363cdca1086470d1245fc41181ef264931b61d194d3263a205463688172a92152c0cd958b1e3d31b6a9088131e4e0e8c8d98a07263e20bca6990d3035231b4b559625104209b4abc93a30e564f04411821500a23f9496180b6aaf320bc1368eb7219e2054abc848b09423e7c829904320aa43941b59568aaf3433c9908519016e46941fa845b1bfa208c77e8cd32af15896a9091b3219e589490790c11f55483e75b88150e4a1c74b409282ac4b54848d990cf102a122cb408ffd1f55517e3758eeb28be4542b55c3a32a424c7ca6990d32366204c5038f27035231b441790cf263a30ec40a8f1f2c824094aea8f0f15020ccc19b8c2d2bce466c05b91a52d562084b12848b1f555896a9088131e4e0e8c8d9931f105e433c8608faaad57548457983a329a606a456088131e4e28dca2a8e11140e) (ReplayFast.packedGroup 6 0x40a495391baa32b4f7c41091951e764fa440651959d8e0e8c766939f1d6e424c40a880f1b3a4c748ca91a3065e1bec19687b723264b349f487750eee203470e86b52d1a36ec3548ed91db6205c6ed8d33061a0c3c6e3946d1032542486790d70a6e503c8759111240a13c47cf5509a5ee577a8cad09307463b349cf8d0327be2084407931d232a205caa4946d2a12208c176853b259a4fa4758880d255607b488282c719f6400c79694211f39542640b86472d5d4aae40681ed00a20e8c98e946d1b3a372c955946b04da3c24a8452aba55620328cac3a31d9a4e7c6ac90931a063adc6ce931d061a0c3c8ca959505da372c29d8ddd21e21904b4a8815101e4c748c991a327d21ae46a1880d2bbe2064a36903302e6371c9568dfd242d5a56320931d2b2a14ec763881527be208440786b121c23bb48c991a327d235042c4880d2bbe01440f6881928da40cc0b98dc7193248528cacecd1046465434292d5061e0e8c40a931d1bb6371ca3688190aaa124484752f7a5ee5a528cac8230c8e1aca9cfd31d1e3e5a849cf4ecd87464c744178d591e3e3e0c79e9547104535661d194d721ae424c40a93df1042203c6ce83511032552418393cf23461bec75f919327d24aa440695df09223cecb6b8cf6a1270e8c849881509223e6a849d31d1e5e4efc79e9547104536766ce83a31e1e53ba6cecd9d105e535c9d183a3263a205439594ef10460bec148902306a20d3440c9549060e5aec80092df2052204c248919c9b3b3674aa48819263a0e8c9d18fc12046424c7848f5b05f635646368815101e49aca618ecd232a4d4c8d18813262633b479b81c92b1640a473683552a69465640a880f1b3a20649d18f5b24d6530c39588232a924c741d18fc12046424c3a8875b1e120bec6ac8fe9061e1a74351958b0aaa154c6e486b30d12468c98984c71e6e204c8148355093e3ff46e3880d0dd601446fe88211fbe4652766c8150a96562a6ced31d07464e8c7e09023212636747ad8d59102a0d647669193198e562c7dbc57f0aea15349244cc7902a205c0d492ad1fb2562a766c3a32746356498e8fc120460d641ab90931d9a3adc3a88f5b21d64174663903305f620548c9958b1cda167c2ba9215102e0c349568fb6998f4e8c8498f5b06421d7478482fb101e331c1858dcb23463774395882323fa5a047fe51fd904247f48c393ad10253b3698e83511f8259029cfcf3d0d65424e9d18f5b1e1e38d4409931d07464e8c39588230522408c7ad82fb102a2234392958b21263ff47cf926b102a127c4069681273e3b827adc3a3263a3f047974c6d98da5a8479e86b298db0e8ca90931f29a6434c98e881518da3d6c4098ecd1e5e408c78782fb28be562c7219093103255ec75b882f2a4246cc86794291f5555ee417882105a655ec6fc5429aa623ff26fcd249102a128493555efabde4922a2fd31d07463b348118eb71e5e0beca908f5b10263c9c8d98c6d29a6433c869931f102a205c0d4945f10420b4c6fc942921e649aca61849f0916203401e8f37030e40a474d8de924f937e64178df9190e548a879d521105e46cc86788152852415439d8733250537e641787250e3a4a0c39d905ca8bf4c748118eb71ab220bc40a864b28be4464392871d2d024a0aa2fc819102a3c2437c86eb0de63f349418eeb061e1c7428e920128be384c6fc4ecdaa423d6c4098f27074646cc636931f105e433ca69881527463b34410864b2232556437586f321e63eaa6fccdf923493b369d195211eb6204c7938c6d07464c7c41791b3219e534c40a8ecd0c964464aac86eb0de63eac879c48b21e6205c0d49347a4ce2062766cf5b10260b4c9d195211e4e31b41d1931f105e46cc86794d321a6203c98e88151d9a06a440b957b268e3c7c8688eb703323aa4a7091030e861ccc3a2869d0d463b543db86f1249257fc94b8e13243d4d1e6368f5b10260b4c1d19521263e20bca698ecd0352205cabd88152746434c787958b0a9a153c9a384a124d54d1e169882f2a4246cc8678f9f205e410c8fc882328423b64358901b268d3b361d19521263e3d6c40993a31d9a0becaa482d3105e46cc867881524d6127c406803d2d8950a640a84a124d53b36a908f5b10260b4c63683a3263e20bc8d990cf29a6434c40a931d1e3e43441a58eb71d5243ac39995b725053d6e63683a32a424c7c41791b3219e534c869880f263a20547ad88191d9a4e8ca14882119423adc1b5936d2232191cacf88232b2a3f3c39d873325063924090812321a21dd47d24e49905e19049b6881529a6538caef86ab21c256dc8934ecd8746205498e8f2f092249aa7adc3a3263a3d6c7668f2e9eb70e8ca6981a9102e20546369521263e20bc8d990cf274650a44108ca11d6e0dac7ad90d1220652dc34e9516a85350a437f91189eb754841d191b329a606a440b8c6d219e0dac9b6959f23763d6c8474c6d874654848d990cf29a6434c40a8c6d1c9258040d48cd719420dacabc8487212155e6a9083a32366433c66b8c6d263e20bc9d19177104209bc1369601194240cca6990d32d2a55e2848c8171b2a366c74e95692121335e63683a3263a3b3479756019032392440a880f18da0e8ca90931f105e46cc86794d321a64c747618491104249ac136826f194253bc797932102aa55e4b0090c119ae4eb41df94ad1b8e)) (q (ReplayFast.packedGroup 6 0x2054561913d22c6394c9158c932a36372c8db8e7d253a44145968dc7168656fc5ab90b51cfe457c5478f511eba586c5948b3f16a644fc7308bd322de37d48578df72172583c8b3916d15022a22649cfab10424c74a3688151922324c90a8089278e4764a1ec7750f564d02af7d195105e424c40990811b3a31b47d58b37104254845798def12d6203c8348e652d4a552494f8e031cde4e140b38a372be2281c40a91a3232651cc41183a3018a031c98981c91f8232247ad82ed05ce4c144fb8a0f145e4a4c549913b15323c4c8ac90bd20e641e498e8f831d6e51b45b09323179e30ec2a5857f0aea3edc56191ed0f0244f4af79163185a4f149e38e532bce33f4adf943d21513226417881505f60bf4ac58e6d0a9615347d5882119120dac173912d2bf609b4a128dca99132054ac59549263a408c7db84a124d54206407881523464c4c8ca909310263674b2291ef1dfe205440791a32626424c8ca8d9d10265484840882f2c8a3ddc8f78c8907465a94aa491bd2d5e208c86991931bde10bc98e8f5b1f060bb41738eb71b9654c467e91b722061e1c82f869d1dae1ccc76a95eead4b37bc40791a32626465484988131b3a54841d196a5237a0624b228f76ad4b37bc6368eb1101e464c21785812b165a948ca90931b3a0e8c0e496c4ad4b0e8c98e96a51e5e4efc79e954710455a9617688232d4a551ab62c80f232616242c584311d62468c9898813263a5b146ef828f1dce3c7c75b8d03205232c40cb8307105e3b647764cb1830a39f48db93cf224e50d408e88211962326c95790ac9cfb502cb228e7d10415b1640a880f232616242c585811d62468c9898813263a5b147e08f2f1e3e3adc6818d5d06a205cc4178eed286a49dc8ec4d5d8306061440791930b121604b6b91a31a22204c40c91e71aba502cb22882119a2530c8044d5d830a4f3c41083c71aba438ab62cfc1102a203c8c985890b1610c47588813263a3cbc78f8eb71a0640a40cb8307061a20bc7768dcb1db23774b22905d2d8a33447cf93e50f0237126f7c815101e31b48d19313232a424c4098d9d074637bc17d82fd1d9a0724ac58e6d2b9a4224b228fc10e7653e4b408f3b205e508441093c1101a127c93555cd902e4c7441783072b9a54d481482892a39422640a82fb102e204cb22926b2986361675e8d851e6d3cee40a88172d8a49aa6f7c817102a203c63691932346344498991952126204c6ce83a3263a59147e08f2f1e3e340c81681c902ce37bc4178f3b0c963eac844940b1fea5a041e3968d1bba122c8bc94352542558a79dc3a3102a203c6368d9d2126204c8ca91a326264c747e08f2f1e3e205cb228d03205a07240b38def105e3adc8c98d1110423cec40683bd093e3f846f2834b04de33da6f2c8132c8a205c40a849f1d5237948148f3710420c341978ce91b96377c6468f3f2dba10846c192d528423d344114fe1902a127c4099645102e3f848db826f061a33a439d94f9212a40bc3208d4110460bb48148dcb1e6e3234aee93e499d3205c1868815093e204cb228de52052372c79b8c8d1e7e4f9484b92670f0246726f2cde505da5b4c4118647205e5a348bc4f3b874620544078c6d1b3a424c409919523464c4c98e8fc11e5e3c7c40b96451a0640b40e48def105e3adc79d8ce928d646dc18695e11e6e40a46f282ed1046191c94d902f29f254b439987ff2a5e4a0c6ed8e8e99d33cec1d18815101e31b46ce9093102646548d19313263a3f047978f1f102e5914681902d039237bc4178eb723263aa47df8ce9061e0c3419795e11c3a3cdc82186b5223240a439987ff2a5a1bc41769283104651b4a41952e99d33cec40b83a319ed3efeb62848b09420bb47df8ffe9bdf340cb228817263a20546f7908b060e502c1a5882104da09bc9318dc72a6a4ab47368c7d252a423c6748ceb093e3d928cad0931026203c1d1931d219e5abc4119195277e0b9c8d193132316205c81695b305a638a28c5c3a3219e465484988132a4242044178d9d23163b1cab48787236e55acb5986b4a3170e8c8499195102a3ac486796af10464c747c18eb723265484840882f237a434c6ce8eed20a63b643ac87570d66462c6bd8d791b8a471440c8fb723c946568678815101e424c8d19313232a3bfcab65195a19e424c6ce918b24d53b368498d9d102a49aca61849f101a54cc410864b23155abe8498d9d0c8e5abc935918ba9865484840882f102620548d18ced24121ccc39d8ebcad5f5abc40b86472126204c40783a3263a3d6c8d18fc126263c7c681902d2b663c24169918aad5f191cb575093902a12449359093102a4f7c410880f1b3a0e8c7669195279e468c37d93e9078a14ec75f92a90922598494d86b9273e2064aef85191a464d0c22d921d2afa0fec6bc923f1c9d4e7e1d18ecd273e20549ef8821232a4f3cb3086b52842424c1b8929b101e4fa4406882300a207b48cb8cd31b3a14ec83587451d520bb475f86fb2552468c1e283b9232635646818eb722064fec3db8eed0eea3504a838f9f1d96377428e8dcb1f22441480153fb89221e1c3d3953d1cda4762b30c81507464f7c4109195279e424c29d8ebf09221bec6ce8ecd2552203c9f4880d1e76468c9cf8d03263a1aacaef881928da598476c877720d61fdc3db5661901e464c6ed8eb10842371c40b966127f6) (ReplayFast.packedGroup 6 0x4c7441691950df63c3c8da5271aa4249c2872c1a929a535466a891baa4e34c7441688151e62206c41286fb232a46d2a36c823232a47ac7e0903f254a50849ea8fa69b37366ca36853b102a465441586fb236a3f04938882323d64c6495190e5207e0bcc02b8ed11dc238b47fd882103da4fa44064ed1a63a465440a882b0df646d47878fc125464c648f590e5207e0bcc78d8eb70e661fe494150e59e1e4c7440a8f312b2a4e8c7cb87f920d549c68ca881510561bec8f59319254649c439987ef0ff24a0a938d195105614ec938546da8da366c29d90d9a1b2465441586fb1f8241ac77093a30c96208487293e9101943668ca882b102a4a8c39986fb23d63b1c86c91bb1da21e1c40b9021102951b68ca882b1b361bec8f58787102e46d47878ec71f824c74a36903f02ce14ec75f911b1e365b440d494fd0fee1ad494d9423274d53f640b81a9207e059c8ca882b1d7e446c37d92711c5a4e9e4118821274e4edc0ce953cada351b429d903f232a20ac37d91eb1f825b443fc92711dc238b4a10882127d253f2b68c53b103251b481f839f102a465441586fb236a1ddc78792a31f824c7475f911b1e363adc85590c8ad2f5a5c938546da32a20ac40a86fb23d61e1c40b91b51e1e4c649518fc11d1a3cc49d1946d1f0e2064a0791951056444c75f8f969f0f06a4a9091bca8db1e1c40b8815263a433c08c906b0e661fdc3fc928328da3e1cb24919301024a6c9f4882110465b444064d9ba32a20ac7e0931d102a204c9148167207e366c66388171d62428c7118f0f0eee3a3478f83511b763b649b84cc7902a46544158813245236548c991a31a22406c0b3903f219e331c78794ef28162084a488f37219e204c8ca882b02ce40fc78794ef102a49547e08f311b2a045c8148fbf05da208c323902f25425a348bc8d270a31331e409922902ce40fc6cd91951056406c8678fc11e0e3f5c8518fb120623c944109029198e0bb4aa74cc7a63a57541ac8f091e5e4ac46634d9b902648a48ca882b2036059c8678fc1103255246cd8e891e0e3f5c7d887f90ff63c94410902f0d6a40a4411875b03d60bb49968ffa9d1320544158d95207e3c3c79894ef24aa43049338f9f20ca3efa6cdd549102a46544158813245236548d1901b2326059c81f90cf1f82366c7448f0f1f2e53bc7544e89a19e20ac74488231032552440a8d951f824a047838fd71f623bac9e687fd1e12208493396ad265a1ad47df91069b2b20ac6ca8d930eea3c8a6cdc819207e365c688882b263a20547758f971fae3c9408290292baa3adc94192011b361ccc38e91d51a763ffc80b922f22a2346c6b38d2b10653e5e40c903f102a3c3c74694ef274a158c9334d97905636646cb8d911f2e4c3a9e6d03f102a4e8c9e687250e3a4a0a914c813232a20ac80d91a31f824c7467691ef1c56388c914881701ee40a493a8ce310425b2479750818a6a14826cec3a3195232ac17e93c6a183122c860552faa5e35b496a5195a32a424c4098d9d210255acb015081a126204c840816518da0724b5295491bde203c8d19313232646541d1931d24e60d448968f8328e6208a896c3512126367463680c7018a203c1d1931d102a0bec17e958b1cda152c2a69019297644b49a8808d060a59046838e1528c652d46e595d319a13856a398fab104638544105273a12649cc66894c324d6203c8498def24e63344a618815232620bca39882310265a94aa491951b3a0e8c98e946d1eb63e0c1738eb7270a3eac41095692da657848828c63200615d4a3d90c720a55b4e1d18def105e55a440788152346464ca398823263a3e0c75b909324e63344a6188132102059cb5295492dae34448ca8d9d101a0ef4b69857b0aea3edc8f690530c2245e41f191c30a395b4e8ca882f2126204c8408d9d18da20541d18def2d4a55240b3880f24e6334498e946d2346464ca3988231eb60bb417393851f562084a61816503924c4c06380c52da6372c6468c8b23b2438c90a8089287a4f1ab69c80f102a468c40683bd232651cc411931d1f065b5c7588d112da61acc6dd8d7b23b15b4e6f3880d105e3eac4108eb728421904b69912f208a45e46e883e320ee14747968d1d24f155a67638787236d44be76c86b10c2244bab69cf9f2da6415441995690bd249229c2c54d18c7530c84752739bde203c40a8c6d2346464c417947316c2208c7e0932324e6318c4b590691cca5a94aa4929f1c0639bc9c29093102642040b38a372be244ec60781c915324c4c8ca8a071b3a2f3c06380c52a422bcc1d1931d18760444644946d1eb60bb41739079260a41cc4fb8a0f145e4a4c5498f1322b242f4af78d951bba1534755951b1b9628a48db8e7d19fe585ca059331163e2a3c4108b37158639647a89105227a48ac7ae8dc722c6586cadf9387165242cc5ab8b3f217e457c5a98a8b227e45b4730916717a6583c8b790b91bea5ad2af7d52115e637bc4b5880f20d23994b529549253e380c73793852126204c8408167146e57c45038c6d2346464c417947310460e8c6ce9195262607247e08c891eb60bb4173930513ee283c5179293152644ec54c8f1322b242f4839811118c657bc64985df266240dc76393c499273eac59b8821140e399494f8e031cde204c98289f7141e031c41180c520f24c74a368b61264649cc6078bcf1876))) (q (q (ReplayFast.packedGroup 6 0x537c4178815102e1e1c8c28a99146e30ec6078c2b2a3e33ac67793bf15022f3c991882316be203c4b595211f2e41a490d8af31326380c964967f2ab949c6a6f882f263a20b44129195105646d440b87870df247aaa43cac3236a2a6494d8a37263a20b4412919529be20bc4158815102e1e1c8c29549290e384489d8f6124e25a0c81f95cf140e57ac5168f5f15263c4c89e8deb253e37ec61d8c0f1856547c634929d2bc2372c5408c8f151a395c7a88dff1eba39bc6f989f71ca6283c5149617151245b48b38df1270e4584407896b2a4241a457991492c1e42cca3790bf16b245a47b18ded2b8531a698e882d104a4654a6f882f105620548da88170f0e4614aa4948724e25a0c94f8a99253640fc51b8c3b181e30ac634951ea14720aca6f882f102a1ddc8515093a63a3f0441655cf904a573c98e882d21261becb50910c98d34c74416919518d2535c5034c699c2244ec7b095eb145a3d7c5498f13227a37ac72c8dfb29be20bc407896b2a4241a45798e0322c639bc4fb8a0f1452585c5478f511eba586c5948b3f179e3e5c99196231326583cb299167216645b485f8a8a9f2f2054a6f882f2d363b24a8b51b5a53640fc41294df263a30ec607882d232a30aca8f882f1056573c9388815256e46d478787751f2e03140638fc118d2424c7988f1f140e340c6cd94c319d63a3440c8ac3253e06a47c3948720720594754940b10422cdc827961513260274290913725455856a908af3146e537c4179323179e59fc4fb8a0f1452585c54095eb2be228b47af8a93151e456c89e91632276453c85e8e5915124574b0a95c0a09f206494e904f1b9602340b995f49d1b4c744168825232a20ac40a927120364a6c81f91b529be20bc7e08e8d21261ddc3ba8e89219e3e1ca078d972c913e5e40a931d105a20948ca882b236a1dd494d903f29be20bcae790e529a6557c40c90d31d5243047cb96a11ffd46d694d903f236a439440c881525364c744168825207e557cae7919529be20bc92e905b1a023af46f48d9a9a03209498e882d232a20546ca9266a0b7530c8ce4d0790324c74416881506ae3c7c811958b1a0e52ea8dad1b503924c744168825232a537c41790312146497482d8d9b1bd2340282dd271102a530c088905aa36b4c744168825232a20ac93891b52576530c8ce538983524e2294dc82525362084b4b9271263a20b48ca93792afe526c01e947f10195a5e98e882d104a465441594df105e205478787772d2e205c948959510463ac496a5697902a209494d88212d2e122c938881502ce4c7441694df105e512c86488191cda06a49c48d9b203603a499392dcad2f205498e882d232a20ac3ba92711f82406cb4b8ed11e620ba4a775697a63a20b4938901b230637346f494ef22265a5ab24d0ab27494a6e94d927102ce537c4178825263a20b4b24903d18ca5b2491482e921354a6e412931d105a465441586f91fad573eae7931d105a3524412872b10460a441d1882b252249c481f85150a1e4e8c9358f1b20365a5c8c196c91ffa2084a77835728962062a77d27102ce537c417931d105a4b746cd55cf9f16573c78794ef1049573eae792811a021c744124d01902a3af48ce55cfa63a20b48ca8824a4e349c4a90881aa8db1dd49245271904a204c29d931d105a204c7e092712d2f4c74416919510561bec8f594df105e4f7c9f48821101a5a5ca3654d7a63a20b47e09092a9bf4c74416882529be0e7ca6b881321263cf414895471045535e412931d105a537c8ca94d7102e573c1cf8fc11e3e3c3cad4958aa9af573c412931d105a537c8ca839f29ae20547e095d51e3e408c787958b194e56a496f902905ce340494d8822ab9f209498e882d29be4654415839f102a0d4440c95cf219e57b40b38d9518b61ba477593b3104a4c7441694df232a20ac62d86f9166e20847848815073e0d44aa495cf219e57b48c7931f1b2a4cb48c9901b014a49c4503881902ce515404c8979179e25ac0538993146e03140b2816f256e2bcc1a7834d1856535c6078c3b2986122c24f8d9b1e4a4af4406908d205237f4038806f1cf607d4189808127964ddc5408df5259645cca55942120022a6c3bb8dba98b72054412931d105a537c8ca882b073e0d44aa495cf219e57b48c7931f1b2a4cb48c98819014a0d3c1a694d71c32316c7eb91eb10463cc42c582ed2ca24a5424f90feab9f4c7441694df073e535ca9091bca65b57b480d931d105a0d4440c94df073e57b4aa494d72a42541440a8825232a20ac4078d951f8246f41a6932d0dd23bacae793b38a4249aca7755cf8df2208437494c30916127c7928ffd2052573c8a8532d902a209498e882d29be46544158d95073e38647eb90ef10463c3c79888212ca25a24a61849f265a4ecaaf6c825263a20b4a6f919510560e7c40990930df60a4470c8822a9bf548440d4d519026121c6a8529ba8224a6a951d0212429424e98e882d1da220ac6a49093104949c698e882d1a923b444159093104944368868824a9a30bcca684ed19da2548440d4ed19da2209498e8f1f0a761bec98e882d232a20547eb952124e2340c9d18ebf09224a8c417835110324304a6f52a3902a124498e882d232a4a8caf69319102e4d1c98e882d1b3606a486c811f237956d624d95b4a237209483592a31f3d3b4641295211036) (ReplayFast.packedGroup 6 0x463ca9d8f4719ea386407b906f248554ee6a4953b231e339478788132346461ca4a83a3102a3194ae4882105d2493c8d7877d1c1954ee40a9193104a1dd4a9d95c7102d54ee6a4918f19ca204c8d19187292a0e8c8c9953b01d2572440682e921364b4aa9dcd49104a33948c78e192a76490aa4ac8251056339440991a3230e464c8c788151b2a1ddcae38817292a39b42b18e371b0247ac78486e92cd637a46e6944b2712206271bd1b51a92204c8d191932ace386407483ef101938668da8d271a22204c8c3882519da47bc74a8fbb0a2e0f9483291191a82541aa4acd492326468c6728813231e423ca4a8ced23d6144c6c09414ab8f352440a87770ee23c3ca6495672b8e144c84755c7a36a35242a585750afe2064ae38f852032208c9798fa2ab5356a48004ce59d2a3392a68cd4927fa2062943cd49234e144c8ce4ce58c0a17ec6728814a29b0e2ca30914c99cb339441592871e125344a038ce5105638643ba94d1073e20bc2e58819248212448699287102e20bc4128f09204238dc08d93b10e661c748324e1999ca4a1c7848fd6a9a3124493591b529a238644118ec11a9246d4672882b104a534424890d3207a20849438f0928b635f48fb91a71a7a345c8a295a50eee4944926925727fa4bcc40b92b324ea46ec8d48d13257145167848fd699cb46d46728825228a54ac40b83a31c32208c24894d1250e3c24760945b283e45d4893882f2832175c78588210c96407c35c4f0b9e120b4c8dd91a91a2635249b1541fa36a53441d18ce51c32208c760941f1032451440b882509224a1c81e88211e1641d497b882ea0eb20641a890752c71507e8da8ce5104a45141d190d31c32208c24894d1250e3c248c7941b283e494464b8ec1207a2084166953d1b9639b46464c9787460b1c41091b51d8240f2646cc8d192e3db4a0b8158a83f339441291452a56507c1d194d1235e5694b734ce589223e6a8a2c3a30922434c94392570b8a174c417914519ca0c7caf48eaf1cda38ec6789692a28b174c41785c51032495c1d18e191046124486994d1250e46bc1c59461051645144108f0b10da40ac8ed8dc7060a529a70cd2871e123862a68d2871e1220942a19156a50f4a1c41594d1104a46d4943882b2942150c30286fb2d3e208c9bc8c591abe3cf4347967310424fb4406964f007a443428a96851e1e4672b42d1b50d1e3cf48c7950f025d59ce7d8864b1e1e1ad48f596732d09543e9db950f1e35357e6a491b518b252846af880d07de469a6afd03d1042593c3594c59a50e20ac2a186fb0c0a316440a8491214a46ec6898d5f1a89316640a91b50d1e3cf49bc918f250e20ac62c85430df65a7c4118fbd101a01540ac86050922447c1cf882f1cf2174c93588191e3649b40ce81372b89447e84d919c9a8b35243028d4528b64d8a7dec4930a864a1c41586fb1f7a203a9bcd28726f246d42a18605223e3cf47d9868f29864a1c4158c590df6434c7878f1b2ce6494492b882f102e39e440c8fc7101a03cc40a90212a793f1e37d85431f7a203a7d3cf9f1f4d3ece8698c59250e20ac7ba80e9022620544068f1d1eda495c96f511f9a9246d42a1860521a64a1c41586fb18b235f488f8f7501d2044c40a880d0eee3ecc7b692f325be495c7e3511f9a924a1c41585430c0a1bec6a294c3223e46ec6af8d131e961becb6d4d459a8a1ae2b6dd1b528b63e42b4fcd490c8e5a7a62cd2871056209476386fb23d54a1e94388249b4f191cb4f52879a9246d42a1860521a60e8ca509287105e369c1798ebf22ae208c7e691fb2ab23e8ca0d830505fa0dac8ec88151cda4c526d3c3a32942369c62c91fa9b4f3524943882f0a8618141d18da728360c8c40c96db2ab6469c28996a69b4f0e8ca50949706954a1e6a494a10746150c30285d3102e4a1c62c91fb2db6469c28992f79a9247dc40a90fb233a34dc3bb92ce98b33c3c62c52879d7e4a1c97b5489a03603a4a4454a1a36a2094a508da71045528641294a12a5620ac37d8fd723d638b49dc85430c0a1ae496887fb105e0e7c6a48d45101e469c8fb91932346345c76d91110ede49347c14e2da36a0bcc37d85430c0a3cf484d839f105e369c3fc8e2d1dc22084a1092a51c0d54ae8da85430c0a434c40b83a31b4e208c179952b1e7a1a3c34496db21363b9c190963aaa5735248da85430c0a369c41182f321a640f435986b925a220843288d45101e4fb48d1826f04da469ca95880d077247dc68b90df10660a142e3924d1b8e20640ba9314a9432054a50882305e655bc412882b0a864d5437d924110324ee47128fdaaadf46d46a483a3104a55bc2e885cf24ae509c968880f2346469ca1d9110a9433824a5091b4acdf204c715966f05924f9a7aacd751aee3d52793cf2710354a6e6a48990a36b20446a4cd49104a46d494d94df105e205c2ef88150a96537c417931d105a465441588170f0e203c93890a31db94a6e98e882d104a4654415929b207e537c41791b5102e1e1c40a95491f823a447878f311e3e340c6cd5271a63a20b48ca94df105e388c40b4fc1a63a3f044165549a63a20b48da954924e22cdc4108ac32b9e521c1ab8825232a537c417882b102a205c3c39185253640fc85190931e3e341c787958b21a65214ae355cfa63a20b4412919510564a6c81f95cf140e46d4aa4929f1bf6)) (q (ReplayFast.packedGroup 6 0x59c67d8cf321ba2032b54d6a9101a3a5c40c93631a9246d41f791a6a71f35249c74e97ad52203478781671eea205466f8cd91d2e40a440b854b299d3a5e1648e9723e15aa640a82c919be33640b380e92d52206466d8817205255da66dc54b299d5aa69b18f0f250d4d8e8da83a3292a54140d493630d125aa29b1c68123695aa6a8b88169df7352475b83a31df65aa4ab993630fae469c8bf8f75236a059c1f7880d1c260fd4286882305e607f40ac8cdb0d663e34b229421104247fc01e8d0f1fee04ba9b1cd4907463adc77d96a91ada35c47c1950b104555de80d812e9df746d46b68d711e7a1a5477d9576ad535aa4289926aad5335248d35569aad215fcb544f339f3a46d2a86d1b50e560fd428c50119a9211748da5439a87246d276dcedb102946066a4918123253aee75d953ca8cb205476dcd491db620b4a32877d1c19519676d882d28ca3b6c80888249db73b6c4128e172a1a0e7c415882f1e661bec9b18fd69e6720949138edb1c2e0e7c41785cb1032174c40b8f33204249aca86882b23063654a4a8e952cee501c8c796c127461d6cb728f3d0d65463e6a491b5102620949138edb1c2e0e7c41785d3231e3a2c74a96770b963ccca038f09292a572c406908f272e596c3ad8d371f39501e8da8819102e408470b950d10560e7c4178ec9280e3f5c7e987772dba464a799ce171db654344159183104a36541cf882f1d2a463ca6184910916204c7cf8ffd2576415276dcd491db6554c4114edb9db620ac79984911026406c41292271d2a3dcca61918f23de3c249eb8de924a20b9c75e96332b4a36c483253d79db63ccc24888132036530c8c791ef1e1238ac41292271ee64f5c7138f831e5e495c17692849ee735248da8f3329863b6c412918f1e7a540c8d383ef101a3a5424883f50a22204c81e88232036208492a81ed1d7a47d46f48e769e673a548da926b1db620ac412918f1e661814a4a90d31ee6208ca5188132d7a3c2437486f1216e4e5c2909267101a44dc80d95cb1f0652ec3b88570ab97494492b95cb102d42de3ad90b6ad7b423c8da8d491db620ac9358f33104a52547b988232d7a4e8c39491eb1d8e3f5c3bb860521a615dc7818feb1dc22034a1091c710323e1484d92f5105d471e6a48e6d104649ac2e585990b3620bc29191f7238e384c79e8fc32a693c0e41287250e521d4c3fc8f03105e5a8cb7456bd9e66181476d882520aa389c8da94950a423dcc411926b211e16646a988191f0a20bc3fc96bca94746d46a4908f1db620ac4128f330c0a5254a5187770ee21dd437d8f73104649ac9b191eb105e3e1440c85c90b8e154c2aa8d691a3e1e2c7fe4d1f904a1bec68f852120aa3d0c8bb54a390561bec7eb4edb904a3b6c40994a30a86339430290d31d861244a4b88211dfe467484c922d279e46ec80a95b525be49ec38e8e1ea13346d476d88251026150ca518ce50922467484c86051ee6208ca4b941b10323e149b1882e9dff3b6c4098491211d42666a4900a9db73b6ca61908f236a352484c88251db6530c7b988231dfe385c91390d31d2a39b489593970a4220342cc80ef01ca560c9cd925724163e0aac1d583103144ae39493a31cda3bfca6190d32d1246bc89582850516495c8ce8e852a693b6e6a48e17104a489c8698e95231e3b6ca67926b239a525c8c984a1101a54cc2ba8821102e358428891a71e7a468c92092512c653586a678575102e3c3c6a588251fea5adc6b08f7d105e473c9a4901c9db746d484c8e17104a489c74a918f1db633249cb880d2c0658fc6a05603904a580c88c906b09221bd487a4d419a9246d441292271a823a5468f918f2a1e3fc41f595071ab535066a09192ac7f58fc8d1550fa36a3a5468f9397101a543c41292271c2e463c69e958707d6356ca8391a32c7f0ee41dd963e9ab7415467691a2ab0f434c28c851d2b0e468c8c984a11ab6473c6768e709a3f46d46a483e51a3e3fc2664d1b521a64e8c395872910465a248d78f3d2a06522c142828b24a2495c81e90b7101a5084664550fa36a352441292271d2a463c2e485c72346464c6768d11223241546958d631f2a3e447f84edba31e3b6c895906a9db71244847506ba03647ba84cd4951c2d4906a7391872b6620328c7d0cf231e3cca9b1d1b5104a528c2a18ce50c0a17642eb849126c61dd437d9241274642648358f430a420f948bbd101222213629b1d1b5104a528c67284911ee6208c2a186050b962064787882b07464d8c79e8d150fbe5a247c290990a4245dc41093cf1d8e3ea29b1c8250a8618142eb85d91a9240d4a3a9362a48346d441294a319ca12447b988230a86490440b86050b9620648108f0f0ee21dd437d8edb07465b24a0391eb104238bc3fc87fb20d61ae438e8f3d2762044ca874edb9a9246d43bb85430c0a175c2ec909b234e47dc35c903507ca3b6c888843eadcb3c74b728f1a9e8f0fd48da4da79a92369aa4acd49236a20946728813231e203ca4a8f751e8e47bca498f09102e3f5ca7291a32326208470c842f2d1650527a3d1872345524e6a48825292a524c67288131eea463c7a38cf523de03dc784906f1fae0e8c9b391a3232638648d38f3d204649447dd54959a9246d46728813101e468c8c9918f292a205c21795671c3203a41f7880ca92b3524a4a83a319ca204c8d191872326) (q (ReplayFast.packedGroup 6 0x20648698e792366560476387a71b6e4f14a7691891ff9560641683a31ad620bc87288191cf246cca6990d3102a20bc7879581211e15548ab90531dda3e7c3c08ed8a2af20b4ab993c90b52455c9ff4d51a3d6205486e91bb1b6e423c4159265105a35ac417881321ba35447fe911a9ad70e7c0da94d2a4cb49946b58817102a49048fb877d1df549966b5881724821ca486e92650fda534c869933b1d4e20ac40a92e9101a51944099645233a530c75e94f90c961904410803d1e6e203c25c91d92dc2464c7bc84ff2a2a20bc3a58dd6a8cb2054248919c9d4f1ca493294d324821fb499d8d6b21ba205439488171dc620642a5857121a64d6c7538ebc9ad749046b59465102935ae39492651ad55196a328f0f0fae1dc43be877b10560e8ca1c90e529a60c1c40c90d321565442a32c80f102a49048ef946515e6544c59b955f15361ca4a47917b2b7242c470d8c3921ba1dc43be877b105630b48fb93831b1e46fc41795e72c2648843dc92f910322b0ca238dc925e634d454092131cc6052cac98ea51b9a50146d693611642281c4b58cb6aabf4904394948f22f6386caaf882b29a60e8441794f1102a1df4a8b52f99aea4b3aaafc7291c361dc440a548f8e52386ca4787711029523e415948f21a6534cadc83a1105e1fd4a33548f8e52386ca47877d1029523ea8988210e52386c78790dd291e4f3ca698ec72abe56e4407881725f2412c40a8f532cbd557e3bd8814a91f56e441587291c360e84417948f1b3e41543f99466a91f20ac1d0965fab7220bc3dc872929e2205c70d8815101e412cb2f908f213e1e54a47565f8a9a153cb2f50dda19e3a5444690dd2abe49948df92ef21a64904b708509253220ac1d1917b102a205c3be877b1eaa423c2a6965ea1bb557c86e882d1d2a433c1d1839f105e46fc8699131035220547eb92230ebe40343f886b4a26320b48988816a1bb20b474a90cf2abe0e8c1cf91bf21a6437440b81a9103220bc41585351d92415c3c187850f4a48243208759197254e435890170f9256dc98d4cb98d724d3c35594751f21415e415905723d5482640c888d24123ccc35a8f470fe632e47f85057903220bc6cf90570dd21d5c3af87c91dd647e43598dcd0d464c2286ec82d2abe20541cf882f074620ac3bb91b59d92545a932d2b510560e8c70d4d499a924992b70cd492dc1402e6a4900aaa173524a855467a8ce46d2759cd491d65596e6a4965aa4633524918565587de46d2809d0132369442688491b49c1b352470653919a924e427fccd491ff14bce97991b4a6bf35249af4dd39ba646d2b45d68b236947868f091b4a85b3524a16500da01a46d269ccd3923694c5698a91b4a53746d494d9654ac8f3524b234d699a9235a27f6cd491fd94d5e8da929b26ad4cae99591b4a44b35249125653a536594a735d29b1cd559fe94d967eaa27544c8da5629a53658a2adcd5b9236954966a49524ab3b56748da55539a92554aaaad555236955c6ab891b4aacf3524ab3553f9a9254faa81d5032369469e6a491a6aa2b54548da54dba9b646d279acf35236933fea3391b4a82b3524a0a52d39a924b4a9dad3b523694bee6a492faa7fb35249fe531ba63646d2984d3092369337e6a491a6a6f74dec8da50079a92469a9cbd39723694c0698091b4a3bf352496953e3a5364f8a8a1d29b228539d694d8e749c37386c8da50e7a1ce46d286dd0db2369403e80791b49f3b3e748da4fa39a923e8a7c9cd491f253e567ca91b49f233e448da4f8f9f1e46d2a67c3eb236958ae1f291b4a3ef35248fb4edf87ea46d2764cec9236954e634491b4a72b1a048da55698d1a46d2920c68f236934361f791b4a9cf111c8da4c5f888246d29f3c44d23694fde22b91b4ad5311248da4f47888646d27f8cd491fe14d3e6a491a69d833b048da528fa36a4a3c41688250e524d3c40a877d1a924a3c706882c9987352463f8cc324614a3e41291b5251e1a346a4928f1e8e469a947c815251e5aa49fb86b29df746d4a8b8d8d28cd4fde1d18cf8ad53208c179928f101e5aa40b38f0f27ee3cf477d964127ce317c40694e72345317e1798f3d1df6590417d8f0f2d52059c02a81591d6a206496c881705e6203c62f926b02b21244686924123453bee34791b4a7ef3c3c943528f902a192c41086512ad652541d19505251e4fdc0d48817236a3524407882f292a0e8ca8290d31d92464cb6b951708523bec34491a723ee144c68b956927294fde6a4956b0c9620849fb882305e64a3c41794950746541486988192a723c3c84d95a126be4b3c3bb8781279e417476f8733250554e63258821103246746a491b527ee208c179880f292a0e8ca8281672986144c6b291a71fe254e479e86892c82436c8d08eb71de14a3e6a49495074654140b38c67036a206440b854b251e58aca67812f23de33e425991a723be144c2b853e7a36a530c9f3834d06ae20bc40c90071f3933e667c91b4ad5346d4b5483a319be33e679e868f0d1a33e266fcd49236a0b24a4a83a32a0a059c66f882f18ce06d44128819102e469c8d1962b07de461c81e86b3101a04bc67f90dc99bf205440782c919be33640b38cf3102e40a48d19489199d33ce8da86b305920e8ca1088250c96208476493f710465aa466f81672036545c67991b7296e52f4b3781ef2cb933ce16488250c96) (ReplayFast.packedGroup 6 0x6d4a8292252036203c8779334aa4b1244a618813073e56040da9505244a406c40791a323263444a92881923de56bc7d190ef2b093e8e4128edf1f461cac62f8da90a3a18ec32493f4ab0b530c2488813036a127c4078c7d101a406c8c9882510423f348f791a32b5e3cdc688952510320c1c8df882303da53e4b70934f1fe25614a9c8f471b923dc4b6e8de10d6a38f4a10958b2c8645946e354f9904a384c2888d0529f2410c35a8ebd0e6a350c39b8f909a0b208ca108ffb1a0a0bb48144fcd901a3cf49a791f70d66551c7058e991046377c0f696e2a44b549440c8c7d060e1244409839f036a127c40694c3244a3cf4a81934f0d663b7ca10956b104620948db8fcd050a40f478788212bb25aec9319246a44b4894a7284912036204aa72c82329ca2084a92881918fa0c1c2488813073e06d424f94c3104a4aec7849335022e3fd4a2893a3289e14447738f491fe2371c6f0968b21b54cd62488c7d104a0e7c0da849f101a1284ad98de9069a4cd49e990049feb0e7c0da90c31b454aee24894c318fa204c4128307073e06d425091ef236e3cdc86782fb205237a41a6933525763fd2a72d525103231f4183849110260e7c0da849f101a128424594c3007a0b4ca728d9d279e3cdcb1a90cf1e1e0becaa996bb2052208c7e58de9069a0b9c6e38dcd257608a4a7c94212075549663e83070922204c1cf81b5093e2034250848b2986523c1a890cf104a3f5495d8ff520ca410ca928821236e3674b1a803d05f63cdc8148647104607b417396e322125b84b2056e3850a540cb7152bb8a2258cc79e934eaa4b1244409839f036a127c406901b06a231f418384a1091620947ea948f219e530c7fa905510421ba47928ebd1bd240a417d8f0d1aa20bb4a92882298fb1244409839f036a127c406882b2036128424594c32346464c6888c7d291e0d44867882525763ec47eb92811e46329c783954510423c947fe8de91faa162c814904303ea50846958cdd07a60f4491d8e051ca21ff4638958b19ce34cc72585ad250531c667f8d50a5773c3c3b88d5098fb31f48c9849110260e7cac081b52a0a122c41292bb219e05940b78c710a221c746a48f0f1e4531c64128819093e2034415901b0942530c92a8eeb1d7a14746f48e131dbe208c63886f91e4a2084080902903da0bb49db830123ea3c3cac596bb194e39b48b9953518fe0a14a524c71903220ac7eb91eb18e2158ca7587771b02436c90152bb904a206441591931026406ca6191ef25763f5c8f585630eee46046c084ff0a12144486d925520ca51f49014c7dab024e02ac2ccab101e46fc8d395392a2e3f2c8c381152b093f2e7e58c7d1ed231d47e952218d721ad479e90de9ae7206c1d081b52a2943beaaf88250df243ba6b7cd6f1ae635dc6b44c91807a204aaafd55f105945ee8bd882ea65720640d48173265632440cb51bf9b1235bc9ca91f71c16464a6c4cd89269d5586ab080411041363eb3193fea70703bc9365469905a51a4aaa4e1b9e7a40f28bdc7830e764122a47d581035246f295ac3a3073e20ac61588252bce30ec3b892b4aabf1dc4aaa55119cf22092a8ad4d3103542966b78d7327f9340e5078a11140a4adcb294e5b874620aaa17c64b1e654ce62a58da321a64ce4a1781b5035220bc9068f410f7a3fc46db84ff233d4ce62749338a85f152c6d190d3297e3af4a17880f1cb6107ca165339a1a6170c90687c92671368eac091bc9b3336642458da2a35746ac68190a49ef33de46e687350e6e54527bcc73d0e7e545621495151f2a3fc2b22ceb70f7a3c7aa32cd1527ee4802974cd0323554afe5078a2e9b1336247f854eda7a235a2684c7851a1253b2a7fc72b1f9131c641587711fad3a568678e9503b9514663e9451032d31f663e8c711ed1394e446851a9e43204c24c8f20a2a7454c72994ff16594e7686d8ff0a66b3af4245873b266958267a8915d15322a2c95b9608ac27584c4075459a8b24e72930d261257e3e4299dc6fb10493bee40a919d211e47dc3bb8d37259d446e37d8824a2af382c8c94fbb8df620927f9d58110353c664f789ed1e323fcaab8d241234d440e86991032ae14d76020803d2355340e26091a2ab3b203402a91f49b87370c4095283a3ee3cf47fc4d4f90561ba46a753a58aaa35a2a68ca0722853bbe40a849f2339591e29190e98b4e3fc291cd23909ed450e73a8a37216a585c544916d22ce583c59596271ec645a485f90b3228631749645609aca6582276dcedb101d560676d880ea76304649d852279db6203a858c28b1dcd3e3e2488f8e9d6f3adc858882ca60f1ddc98387a7244e46f440c880f2326560477890e90a96591c77753078ee220b43bb8775260e3c2437d86f90dd2204c4108ea329a235d49d292832136462435981b50ebe18148de5283a05a37a494153a58dd2206440b854b274953463b8882d0eee3c3ca68959d1e7a426c40b8f1f1a0640b2983d1eb0eee4c1c9ae8fbb23794c1ea688d39272a37229aecd751ae61e3c9ae9306a31320bc764882b1b923e7476c878523f21d548f54e0ba7ee382aa76c7830f0a536a6dbc82d1e1e53ac68a88231dbe4d3aac0c8191e823bc486d522da2f22092875d00521d648b273cd5692a8d503ea0785a127fd35467c295531045499686e91bb24ca20b46b5882f1e1e35441d190e529a6))))) (q (q (q (ReplayFast.packedGroup 6 0x558c40b94bf0a9647047cf882f1efe49ac6d991dd101e10bc6b44db3902a1eac8e088252b02206c6d994771ffa550c86991351dc2502c944526b902e3d1c935910128ee36fc9f7526b9aee523440751c1a3822092ab1c7ab104a2054b5195b72abe51a4ac0881b2ac615548649525105e3e7c8e0d0052d624a22ab1d1bf0f4e3c3c7d08813104a2054b5195b72b02206caaf94692ac644d48e0926b105e3ffc9128ed91f3e20848fc8d2d219149ae40a83072a4a0d2ca5f908f022e4b7a7d0c825102a3e84b5195b72b02206ca3486fb092238d429d926b297e423c3d38777102e39b42aa91bf2ac647049a1882f060e38fc1a5811923763b849979082a6871554412853b09221becac0881b1db24d0c7cf871d23f24ec471f51f9a3f2167464a5563a1a606d44178ed92ac551a64128815066e0cf4197833f28d23e84a7187ab0df61be43748eef10262084406803d233a3a1c8d194c31aca205c79b90cf01ee040cad354e3902a0cdc19e832f067e51a4ac0881b29c6204ca8694210c8e192c3288641104620848d1826f230e56dcb5191931a22425ca61849f1aca3f3440690cf03da50147f98f7f2a4a1ddcb258816a80b20bc7cf940520aa4e8c7fe8f671ff21e0c75b92fea12f203c8c9832f102a4674a5f908f0f4e1ddc40b8555212e3fb47ec90d3036a494aa86c8152a1a1ddc9c6908f0aaa3fb435a538d902a5a8ca8687770eea1e9ca718813067a0cbc19f94692b02206ca6185630d6a406c8f79005219e3e7c88c8ee1105e1444a92938d2739543640a833d065e0cfca34919d27323fcc7ce882ea9c72054248919d29c6543440a84910eee20548478555237e3724a9686b4aa1b3e8429d881509225434411833d065e0cfca34864b1042203c8d1826d04de0efc9d6919d21c6423c8c9880d0eee205c7369647212e07b47cc8e1302265b8c68254e39f4214ec40a84912a1a208c19f832f237646a4a71880d2ac23c9ca10864b0c82590c407919d21c6464c8478777102e425c7369647237e3e6482892609e4f14ec7938dc310293c9e40a853b092246ec770d1191dc236cc7fe4fa1902a557c9138fa110363c9c86783a31026545441286fb22460cdc75f94c3090e126c24c92a51dee3b8488595731b723c148d652a5901a5084323864b1046208440791a303da09b413792a5275a5b8a75fd19d102a557c9138f271f42206c4128813219e0e8ca8a8ebf22460cdca36881921a64c046b994bf102d51b686986fb2abe3b8c93a90e5235e3a74a3687b6a9c7204c1df880ea2472054aaf92271e4e204c40d882507461bec89194e31e9e20547ca8f212246557c9138fa1103620941d1864b1042508441190cf1e4e204c75f86fb2a2a05ac0b1880d00aa07b4aed940d23fe387479c82c7194a569468596691b965674a298011106249940d58818ab4b2054891955f244e3e8440d88250746433c79388131d7e56948ce5123aabe489c793849110253c8640a955f244e3c9c4098fa11036209437d83a3219e3c84a719123235a126c8854f219e422054aaf922710363e841d18ef72ae6433c4128f2710261bec7708db92a2a3c148dd95b5219e209440986fb102a370c8854f05a1a62094243849b097e3c147d6927c9e432054aaf92271e4e204c7d088250df6433c7878335101e52643db8f211042468c40693ad1c3a3c14935510ba19e3bdc8858ee09f2b39e441252ff98be539c41792ff1f2939c6412911920aa39c46b18745237e4982ab1cf9f23f14cbe40b832d059a4cbaad3c4a109165b6476f88231d7a37a424f880d2986569c24584a11d7a5b646f48edf2ac6372a80cc54b1032403c80c564baa2e3624b5490a51b0e592a855cff323393ba67f98ee8a4eb443ca6955899a1a1c94ac44dbd9a1a36f277cc8130f0e1e0c40b8dcd1df237a493a96b110413a1e74388149b7b36f424696d89fe7560440d881525b2549440b56d99dd63ff428e5047a08e2092874c50721d1499682388249cef20340f68e772b39411e82392652db2560440d8ff31b4642ac7c9928f1025411e40a9581103646fcaaf83a3073e20bc82387770eea5a8c7cf91831b9a1f2464a85551e8e461264ac82f1b923b6464a5047a50e4e64a9c9046a30b3fc428990c8a4cb2054aaf82f32aa6208ab6cc8152abe205cb6c926505e6554c41156d9902e5b642859184adb3438c40b5185902a560440d955f07460e7c4178787230a122c28a96d91d523af2932c8150a96557cac0881b1fe6368c8ec90d32b4a56840cd9306a15720546d190d3036a523c71a9301aabe1dd43bb95a1260242ac7a04f93a1a62054aaf81b5291e3e4cad093069f2720548009287202654e49d25253a4a647e270bcd0d092614927f9cff31c2e2052b67cd0d25f5385e412816710261bec70b84912d9e1dc44168f9307460e7c932882f1c42205a7c9c1552d9e1dc4416909b271e3e4c40656cf82ce5b3c4094e1782aa054c70b882502ce07544098fef27da20848c9880d244235fc6b74f9382aa385c0b388131fde20848c9882502a648846bf8d6f902a5b3caaf8d6f0eee426c7c95547aad2551a99ac8251d8244243595415aa725052a9fcedf2a7d43be8678509291e3fc47a38818a2a31ba43ad9150a08720948218ee10dd23ff2912c8252d023ff47d5552598fa1244409952505a62084784839f2b02) (ReplayFast.packedGroup 6 0x460c5409147073e20bc3bb9323179e4ad44128167140e203c4b591a3236a39e476491870782205c54d8b612c264b7459b92b71cca37a499995eb253659fc6e695f9145a3a044fb934d15222a345078e0f1e263d44b29915922aa42f48b19153208e2b0c85453d1aaca20aca66955f292a5b244104f759fae53344128fb110423c24ab2881302ce3a8c7ba91eea99b209441586fb1fae3c3caaf93e91cf253329f4d4991f59340e7358d029f5b3eb441793e91056464c41286fb27a246fca5787771b9234cc87d53e99f5a20849f488252aca3dbc90383a3279e3b1c40b880f2326468cb6b8429085e45e4b159415a82a469a8bcc3c5105e205c8bc95f31d6e4f24ab987b907164eb474e94d526c214dc82a55f3905e412482986a92be54eb679e90352be54fa6ab28821101e3eb47b7920707464f3c9f491a3275a5a6ca9c91a71502464c8fb8e131bbe0c3c1868c2d12d6124471a908f0f021df4a2b8581258e451c54d8f61217a30ec40688212aa6208c0f68f352cfe4ed44179323235e3cbc5e786b3199a5b8ca1094c91b8e47fc70194131a1639ac68196692bc238045178a37140a3d7c8338a8d227a3d448b18f5d22a6586c9c391432bcd5a6e8c991bf2d3637246998491211d5a6eab28f6f07463834b4d91a71e7a3cbab4dcd7527d220347d6882f1042384cb4d8f3d2ad23ee4a108f32ad373eb46ba92cf105d3dbe41695550efa3832805d56510560e8418393ce9f5b3eb4416900b2aa93eb64108fad1ede5a6c41591930eee2064759881718fa43249d28d81223647aab4dc49123393dbeab2882b2ab63dbc37d882498fb31f4ab24fadaaca0e7c4079207279e3b1c18388171f5a5a6c9f691931d6220342178f0d298638d4a8590e3104620648058f849f5b55940d68fad103252fc25f91a2ad375594903839f279e0c1c40b830506065a6cac09565073e20641a88c6118ce50dc92090cf23ee3ad47c7849110460a2c80c908e9d6b206475a921327ce403c6ef9516ad375594903839f279e0c1c40b8491297d4b1eac08af2aacb560440d54c9a37e36944074e23a6ae579aa4ac813292a5414711881302ce481ca648819035a523cab2882ea993388c903881523d6464c7eb8d811e1e1ddc67c93fc9c47388c82388189c47203c41286f11e12204c0b390d3240e06b4a47910f105e205c71180e923462054a64880d258e5a6ca744e239c4633b48d1565b902a3434b2d9441093e169c72953e3a7c63d8a723ce4724664b8aa8cc1a92a3134e66ba8d38a0cf39ccaf88a911e26456c54d8a8d20ce3d7c4fb92be9ca7394c2915207a40e1eac7c58eef10193e2e90387ab102a3bbc7c58fa11d923c24913881b1c6a4764aa9919d1a9656dc41288131cda530c37c901b23de433c0e48fff24ea194440791a32326344466e83d3247a39349a096dd2a2e3f4a9a0d53922fd481e9038814a8d314449a75207a40e51a47c5922710360e8c764882526823cf4a9c95b7101e464cad98f9b21923454b448d331ce237247789038ab673e2c76493412a72545c40b95b724822094aa9882328d2489c40d83a3091656cca928f9f0f06496ca75961ea6833e2c9a788252b6e3bec24585090a224d02a6ecd33232556ce4128f8b0922127c24584a11d7a204c4068ffd1f3e37a480d95b3219e4152903d469244e206c94788130746481c67c8f0f1c69481e913881b251e204c9f69206a8c3208ca30828529b9481e40a880d240e205ca348f8b244e206c1d18e951e1e1dc43bb86b3259e50847048ddb10460bcc02a94311f0642c44128e1b050a20849568dc72bb607b4882830f23fe342c6e59265265647da74ad22710364a3c71a8812a40f3e2c913881b102a3b243c3928f1026209437d92072a2d3e2e4178f8b24823cf4a34839d244e206c40a8e951e62408c1a888191dd2205ca92919c9d2b20bc40a9469244e206c1ce93a3104a3a54410940b2d62433c81c8c6721a606d49ad8eda9d2b51a47c595691046209417993a3105e54e440a922710360e7474a8335066e0c8c17e836b22ae206463381ad219e3a7c9cb9375101a1ad4b278e1d1026203c9d68e68a2af20bc7c58e9506464e54a9c881522ae51a4ab48823104a0bb41738815244e206c1ce8e6d0a9638fc40b9029036a204c81c8fbb1d753a56a3495691046209417682e724822054913881b073a3e1440c8e951cda152c71f8817205206d4183881320724cec75d4e95a72a54e440a9157a8d2489c40d90c92a4a545c40b4f8b902a3e2c71a91f7234e1ddc8ab4edb835a06d440c94bf102d3e2e4178815271e2034409901b28d20e747c58edb23ee469c8c98e131d2a42ac8ce90011c622064a6185111cda20948de8351207a3f143598e0b218620847ef80971bbe3a646e34e958eee382a93ac32d065e3872a34d55f10293e8640a958110363e84a3488192abe49d47bf8e95236220bc8698ee326fe56dc6a5919d104a3ffc91292490c8e20844118d2d066e3e0a9bfc8150eee560440d955f1f4251a440c937f102e3dfc8da882e9f430e8caaf5469a8d22054aaf95b72d4620947d095630eee44cc8ce880d29863fcc4178f9f2d6220846969533219e410aab1c825102a5a8cadb95812abe558c8ce8e87273247647f98817105e46fc9bf8ed91f3e34248fc5563904a2054b5195b72b02557ca3487a70f56)) (q (ReplayFast.packedGroup 6 0x37246a7926728963ff292acf472419556eab290070ee220b4aad92552a4a205c81796a91b1213fc9f78d87214940beab292550ee220b4a9288170eee545a92ac825200e4c2c92a8777240e46fc6e48d4f28963ff292ad007208e1dd4903925524cd556eab29007208e1dc4787934f2ab63e149d188231dbe1462803d5650ee2481c7878819269e401caad8f852746208c76f955f0a31401e803882f10324d3c3bb8775240e20948178f9f27a246fc6e48f330eaa59c2817d34f0ee21ddc3ba902f104653ac8bd93d1237e32528bdc82f1ffe45ec3588efaa00f1dc4b64882ca69f1dc441696c909161dd478787711aa220bc7ff88251f3e20b43bb934f22f61ac48fb90071c16464a8bdc82522f641247fe87a520a935466a89564ad9355941d1955f1056460c1cf882f2d92208478e90c90ac64b24a458f3d1df54326ab28f1d104a551c41183a310565b24410839f105e3b248c187770eea3c3c86494c30922122c75e88131f3e3ff46f48ea3292241547c087a525b6204c8399029291a203a78ed565074620acb6488210eea20941cf882f219e14ec4098f1d1d46555c864880d2986122c67691ef1f3e3be48f5548b8eea20942b1948a9e3b55941d1955f259220ac3ba8825073e20bc8c185632d923bec4108f3d1e3a3adc97f948ba916442475652ff905e3b243bb92ff1a66464a97fc82f1f3a1d6464a52c9aaca0e8c41587711876460c3ba92c90eee2094aaf839f105e158c5408e6d27460d9497f96c10a76437440981cf2aa65b2477d8ec910462d844108b3705da0b9c75193052cda57ac2a98555274a3e7c76c878523f157ae9638d6b146e38445489147140e57ac5168f5f151a456c8ac90bd10262094561907d227a4ef48b18e5322a634349fb880d12f637ecb3f89f7141e28a4b0b8a8922ba3d74b0d916d22ce583c9b580e52bf638aab36ca9b2cda153c8c456c1aaca499c29096c11032354c7cf90611b994bfeab290cf03965b02a45ce530a32354c7fe55038efa4be46e4534f8fae36daadcd553104656e49a78f3d2a060a14438828b291647dca6492ff102e3b2498a534fab724d3c787908f1cda56e49ca8d7b1b3a204ca9993a327d154ceadc8f0f211e39b49ca8d7b1b3a204c29d882b279e3b1ca9985211aa643c43588fa91dd93676ab2882b1b3a203ca8b9193102e5464a7955339f92146440990cf007a0b4ca9996df1eed4d3eab28f0f10560e8cb4491f7269e533c68b8f0f279e3b1c81a86b928ea1aac7c88ef321014c5698a95812aca20ac1d18f0f211e153c2a6928d2d1252fc40c955310464f3c7638d7b0fbe3b6478f8f57208a3bb48708f9f237a40e46cf96bf2642562480a9561101a00f49e380e528055586ab08d7b2a2d5586ab29553104620ac1d18f0f279e4d3c9c7880d03da4cd417682e71b960b1c67d8efd23465584796528daaca20ac1d18f0f211e153c2a693cf1e7a4a347cf905d0aea464a946c781259d4c56ab2903510560e8c787908f0a9a4f3c763931520a64a347aa5315a69e17ac2f494751f214bfeab2882b0746568440681ed1e1e4f3c763900b061e0c340d4882f1b8e403c81c8ddb02ea50bc97f9315242a5404a668dcb2cc6377400a8c991916530492491f50b0a4d72a66c82b299a3eb440952ff8b66169435985210ea6414aa64d2c71ad655947878bcf269e3434a678a37279e3b1c540882b23ee2064560937b28aa5aa47a394bf1bf6205c54d967f2992402c187882f1b8e50bc81a941325fe37fc7358d031c0228bca4e92f1151a583c7a88f5d2c365344af38c3b0e521df4a079316a9a34b1ca378a81228e3d8485e8a371c222a44789913d22c6454c59b8f0f201620bc99194d12c461e04a548dc8a9a34b1c51b8e1115223c4c89e9163270e37ecb3f8dff1a06451c8a790bd22a6402c417932312d63eb4a6853fda5f24ff26b5cc2b240e30b2872d56502e638ba7bfd5252ac93ec6ac09565258e3ec47bf8ac1104a55548728d6b105e4f7454d9495146e2064a2a8a0726f637ecb3f8e73145a3d7c40992b713ee283c5149617151e3d447ae961b1c2244ec549914f217a3c4c89e916322a64374903930f1b7a2034a6981b3236605940b790d318562f3c73c8ea723d24c8c4118b611876208459b90132bce00f440a919d2d4652c49cc8d951f023ffc7cf942d1d223bac6da81050ca219046eb8c5f1a4143967d88f7f10324b6440b4f7faaca55547bf90e5105e4f7440b4f7fab023dfa9eed20727b93ec67d88814a5033cf4b7186b328424b2a7d8d565104a203c73c88232aaa481c4098fb11fae3c1c940903110423c2475195a9105e1e1c3c2881728fe40048ce880d1cda530c75e81ed23de3c946f490cf039240a47ec82ed2562464c750842d282a5b8ca7c55a9aaca481caaa919d2a4a56a440b51518ebe4542756cfff1f3a122c9e8c559219147a690391e89b7b411cac48dbc9b0b530c41288131e121bac6c254b1902a1c74a588ffca99b0bec1679382a7d71bcc25093ea9eab3d54967555f9056557ca66882527a23ab440c954710463dd4ab282f3292a204c0b38e132caa0564b648137203639dc4104f75aaca3dd4a66881302ce4f44676918123d533b667688129d5b411c4154ced99da468a9e8d3d12a22208a9e8d565258e4f444158f750eea533440980eb1d5a03a4406955f292a) (q (ReplayFast.packedGroup 6 0x40161cf9564a36756048d9539582ce55928d8d5812361447640a96c91c6946a640a96c91c694ba640992e923513a9675290c109164472847c54d0916423aa80c8252a024e54aa3882306b21acc1ab90052b62508441090b51cb640449c78e13101a00f4b2781ed2bb24be47968dc7218a578467d93cf06d60db48845501aaca401472d95b1104254049e790b5272a477c4069553104607b401e90d11f063bf47968cfb23ee33fc6c6872928d64be480791a71c264a0440b81a9102a422c909882f26be540cb475281a3ee554c4118f8319fe36348ef91a723464a047c188152a2e1df48ce528190422034aa9882303da00f470994c309924a04b3c90e0a427208c40692132c6255d41c591ff2dc6343caf05501a72a56c44078f0f2a02468c8c98eb1085e344440a91a723ee46741d48d27099233741e9923d2a161284726917f1c155406ab29005102a59fc7bc8f0f272a56c441090b51cb6205c0d4963523be554c8d391f71c6a2034411900f007a07b496f82e721c20a14b718dc72ba205d42d69500a1c3442435952df902e40a479b95d12bc240d496f5395aaca4014ad88821216a396c79e9539248255a49ca882321c23c7c81195d51e1e3de49d182f305ce205471a9517102e06a48149039272e2034872803d206a4c0a870d5812aca0d44417835906ae4e54a9c8f3d200a56c441090b51cb643847bc967f06d62054a8b88170352523c81496352a0a433c6e38ddb02ea3e7476c8e2f22123fa439d8753204d4386ac0956506a220bc1ac83571d6e55a441193952a724014ad888211cb633e476093c7279e4e8c1768ddb1d8e3b648709049237a40e439d8733102a545c75e8817272e5004a1a8175101a04fc00a9210ab6355948028e5b2a2640f479e95392ad24e5441195b106a20d5c1ac882f285e376ca4c8ec105da54bc867948f21d6205aa97d2251bba50d4a8b8816a93340147878f792cfe371c40a94992a2e205ca9790e4ab6355948028e5b1e3e408caea8f0f1ef24e8c17388152932545c40b81a9207243948a19035105e372c6ee8faaa1cb559440b90290352203c96f90e52b6257446e591a128ce57da903cf0f1c694016ab29005240e209432386510c96445c7d88fd7073e1bc43ad875f105e46fc40a955f272e468c78391931a221e1466e83d3247a39349a08dc91a66476288bd6c91029481e71a96c91029401680296c9102940168029207104a1bc4ab28fb1073e20bc7ce91d91d5a445c69b85091fe1481eab286b32ad2208c9208fd7240e3c3c7c293d5105d40168028fd72d922052802c6fb10494f569ea9004a40f481c8f54fd7a40e3f5a783d2071e0d40d6186882aaa5f0c3c4155559860620aa97cc26f1055519e164882aa7c70b3c4155143860e20aa85ac2d310553de617e882aacff0bec4154e5b9cb65592940c28b250141ae83588129d5b3ab440a56e385165b8a684cd09103156c68df95b0a35746ac40950bda4821fb26d1cda31029453e963914f21793d869638f61217937ee6fd967ead3b4b1cb4e561da58e5872a34d2071fae1bec41254ff9dbe53fa6a8c825101e374ca8991931aa243ac21788191ad252fca9c84a1091651a47bc918c9ceb204c29d8da3092246ec40b857b2325421e9638a371bf659fc8438a0f1cea42d4b0b8a89216642fc8a091672286583c54c8b2b2c4e4adc9f14d2f904a34bca33942f1041519e4128f9f28ce20b469796c910563c3c97c8ddf2a72556443691a723ee4b4ca9786b30d7240d477e962b1a7e20344118cad20aa5a2cab2880d102600f40f68e131e1e5b24415882d07464f3c7968cfb2cf24424142928129d63e0ca6195e106ae5322b3cc813101a0b9c17695e12cf141564078825092214ec9f493a32346148482a911109ba4d82656d5652d9220ac7878cad05e64fa292fd565258e58aca6790cf0a7614d427e850d291e204c503925f144228dc56092b726ad5566ab28f0f2d9220ac41683a3104a556486888130a7641549d193e8a5f334bc97c9395259d4be6ab288251f3e3c3cb64882b28ce20b41d193cf1a5e3b647f48dc925f23cf478f51ab892246aaa33c77d1a5e3b64a334d2faaca5b244158d2f29ba0e8c920882ca9bb5b244158f0f29ba204c412928f23f6556486888211b4e2234ab5928aa1d7203c20f9192a51f53744128f9f1a5e3cf4b64882b2646490494790eb24494a3eab292c71ad630ecb64882b10264a3c51b8a071ae235dcb098ddb15023c3c410826f10da4f1c4b59517179e3d5c40b8a9b10322b0495b908b28aa388aa6ed4dd1b4543aeab2882d104a3c3c81c8f1f286643aa6d3c8251f565a047fe4d2fa3ee34bc8c94da38922423ab64c771105a5b24ac09565104a368c6d388230ee220b484f88191a9e433c63387770eea3c3c8de8f8329d6434c887910324923b6424593d0aabf481caaf509fa13e368c4128d4f0ee220b43bb92072d9243bc7ce875f29d943beab290ef2615427e6d18777102e1e1c2ef854b213e203c8df904a9b4755943b8882d105e0e7c4128d4f219e368c86981ad1b6e4c1a6d1c771105e353c8679565105a0e7c6d14d4f9a9e209480390472ab620bc6cc87751ffe4544b6c92070f0647aa6a7c825200e556c8df882f0eee1dd46a7848b0ac64d3c2888f9f1d52536c75e8d750f9232526a7d007208e1ddc3ba92072616) (ReplayFast.packedGroup 6 0x479c2a98d2f0f024ff29ccd3991f12204a9ccd1132d922052889d113200a20944178fd70ebe4e647ce5113a2263ec28f8d46b23e2061c6518cfd1c8d4f769ee8c6710263a8c7088825297e20bcaa3882305ce0bb48c38817286a37748149501103221c4b22881519c235c46ba8f470aaa5b3c9ce9203101a13f40729225104242d4af24ce19c22319c40993dd1d462094a5f882f2a8e208c17382ed230e205ca1a88152a022064438964519c23774a178f9d1042508485a93cf1d8e4e8c82486b12722337c4068e1320d14e8ea10882110260bcc41293a30eb23e7c9cb84a1101a3764834c03d20d1461e63388131c224f7441294bf105e551c4118ea32a0220648c39433104242d49e7968b1f3a5084a8b8d6d2a725b3c66f880d1c2607b47419678aa2f20bc7649516ad1752fc4178ec91ae2545aa19d4bf105e319c40995011032177c4128ec9274650ccb45942f0d6a412c7a3855b23a255049068f411aaa1fcc9225187a30e468aab2d0b3229642fcab28dec9b0b128441295b122863614b024de1a8d63c246f054bf98ce204ca8088191d4638449ee88252746554c4118815278a52fc24f880d1f06406cb7092412a2650e470986b310425564a1090b520d307b4b3c4f839d4638449d193dd1f064f1640b95b122864f148de4f8398ce204ca8088191d463844aa9882315024f747c18c3b102a2f3c50392d920d2423ca5f849f094234bc8468e7b25fa4f3c8db88211e1250cc8c98d51085e1424ab352fd904a0bb497e8c0f1bea5404560881926f637ec73994552bf228b41798a371ebe2a4c173930513ee283c5149617151e456cb4e8a8922ba58749c3913b229e454caac838d2aea2f04acd896b210d37866f091931aa21424a0a4ea398ce4f747d896c910294f7672d93dd2d9220529eecc671026540440c951110460bb417382f3200a396c417882527464f748f48817104240a47eb8f090de21ba47758ea3205a3cdca6193fe98cf319c88e8e5a98cf319c41288152bc24b849d194ff10460bcc17382ed21ce46a471a8da309222034736854b0aaa148440b84e90b524d84adc95b1228654f2adcc82f285e56e441054ffaa8e2092633c53b104957868d48e5b2bc220bc40c88252a0238449d1881518ce53fc29d8e351b46124476191ab10463f24290882107720b9c176962b1aa634bc6c98d911b3e46ec6ab8e750afa4a9c9e784bb206a12f4b31923898cf0bcc6338822abc346a440c95e1200a46f49ef9559103257841a893a326ae319c41182ed103220546d184911b1e52ea9efd0051c224f3c9ef88209c2338447878e349c2338441bd8c3b06d6339c1bb8a811e1e4e8c4098a072a022094607881915824dec6fd8e732a16208c5b082f305ce28dc98294551f6257c44fb8a2d1ef22a445078f5f102a4b6454688171536456c7a8963d20524bc4b4e961d2c1e54fc5e78f11105e4234b0595b12702450c71c95991cf646f481c8ea518d64a548cf8c7f094225acb1492ea9e232f3c40995011582281c40c92d91536205c814963d102a4c1441293231e22155471c942f2bce25ac9634f11a6462f3c40995011582206496c8a9b140e4dec6fd8e73145a3d7c5468f512c3a2cacaf88a9122b65a749c39147229e454c40b8815260a467c78895e72c4e3d8c8b490bf2166594c4b58e02aa7f3c3ca85882305e6204ca8088192cb6209271cd5b1228638e2a85cedf2ad138466b68e111026540440c950b2a7e208aa85d50b1c22204c78795011032209467d8f0919ce0bcc17392d92cb6205cb16880c9c233c3c71a550b9e1e38d467d950b102a433c7848d6d06f60dac673837715023c3c9d188132a024e54796882510324b6440b8a9b272e2034a9f882305ce38448d892df007a208444a8d71102e377c7ce9539105e1aec8a196112822330c7b54e11902654045609395146e2064a2a8a0726f637ec7398a2d1ebe2a347a8961d256e27dc50792f12c1e451c7b08e1115223c4cb4e9153219e4e5c79692f91ae230ecad8964f105e3e74a2c9340aa170ddc7878fb10df6209267dccfb1e1e3f5a67dc81506f630ec540914706d6339c1bb8f0f274633ec40c8ac126f64b646fd881715363d84a85882305e60b9c51b88251e3238d4a2a8e112bfa27dc4098a07152228b45078f131ebe4bc4b4e8a8d2c1e454c7a8961d2bb240e49cb90c1101a4fac85a803d25bd4fae40b8825207220849f590dd105e329c7ea864b2319437641088251ae250baaecd2d9102e38d44099029104a20546b895b12bb2593c41790dd271e596c40690a1285e2082850c813216a42849ed50dd904a46cc86e8f2d22324e5c9a09459901a579c417882516c2208ca2c8d79179e192c8d393232d0e20846b58e1301ca514aa85cd711ada542a67dcf0f2a0238d4409535785e654444114c679dbe55a6ab491a6aacb45a47b15525aa4a559299cd3392ac95606ac08c66a91f523cab24f11aa4a559286ed0dd2ac9582eab295812c155416ac095049ad735ac78852c7a58e4d5a9b5cd6b26d5583e963960eabcf35acaf35629a58e58a2a8fcd6b2a3d4e06ac09380a307460cab250d3a1a655928bed17d2ac939ee6b58e7a9ec74b1c7b15039a07255927accf592ac957860d695649e5b05bcab252f982ca5592aecc1b12ac9593e0d99564a71f0724ab255b1836a55928ded5812379)))) (q (q (ReplayFast.packedGroup 6 0x40a4aa695bb153637ec73995f915223c4cb4e8a2d1ebe2a347a8961d270e51bc5ac91471ec2454c8b095c31bda3d8c8b490bf2166594c4b58e029cdb39b440b8f49228656c471c8111022e04548268fcb1b8d35ae07281111c7235aa9e4c815257a438c40b946b21a6396c84d93dd1e5e4f2479e828b050a4b4c8fb880d27c654049ca88250a4240f435988210ea600f485a81ed2c6a4f3c80594c920ba5b8c2cd95d0a7c74fa4409567f9cb64f74b3f8f2f1e7a4b4c40693e3102653341e492e8a99b59fca6653e3a7c64e0a95ec81521a6426c9ee94c30922127c4098825101a4e54b198823257a4f8cb3f926ca57b434c40a8c0f104a122c25092bd28d630ecb6c8511213612444099395146e28849bd8dfb140e39cc5168f5f2bf22a4ca808ac12276453cb1988232a963cb497c90231f56423473d8df51e7a47dc62f882f0c961aec142828b2c56374c5b0849f101a530c72d93dd278a4b642a596832792378480d89f723ce5b8c6e38a0f0bba07b411994131452429c59a8b4b1bfe585c72c9653151e42cc8ad9609217e5a74b0e8a8b270e2ca459f914b16762c94b079167150245029e2c48b1f5620bc412864b093e203424888130942396c40b93c52702450cad8836d1faa3a7c6c2918d19060a6c01e92311d35408e2888a3726f637ec2488a071ce628b47af95f91526204ca808ac12276453c411954b16c2209424584a1257a303c61d8e5b27ba3cbc8118a811ef259fc96c8a8d102e2a6c8ad91bf256e3d44b4e89f72c3a454c507938725e2583ca378c5d1d7a37a48148fab105e42349c0834f22863d6473d8da512d631fc9e18df51c064da4b29956498bb396c797967f15023172b6cd09b102a51ac869849110264e5451b8a2126f637ec5038e73145a3d7cafc8a932a022b0489d914f104a58cc411954b0916128472d93dd2db2469c7978a812cfe4b6462e51a79e7a469a62ecb610922204ca808ac11bf6281c73995f9145a3d7c5498c5d13ee283c5149617151e456cb4e8a8922ba58749c38a9b25e2583ca378b5922be44ec8a7915322c251345928817104a1bac6f3849f101a122c2508c0f298630ec72d90231a162cd459d8b551f4e372cacd8dff2ca642cc85f91691ec645ac7bf882f210a547a7d3c34d2d0220ba685c823102600f485a8f3720520d34685882f1f4e40eaaa5ca370922204ca808ac1093e20344128a0709161284a618e5b26f637ec9ee8821166e00f485a8f3703da552c6ed8caf28263244b718dff19be5b647978e6b2a722a04b3f92d9141e35a4546881715364bc4af1915b1ea203dc814960f1cb25a74b0e936aaa97396c9ee954b1e5e46bc66693c6aa9720340f690b5007a396c9ee8f792cfe4b6440b963520525b8caa58dc6ac673b7c395851ca6d72034410803d166e30ec72d93dd03da554cb718b6120460d349b5546b902a434c72d909b27ba51ac787837d06de38d4412963310265ab49ca880d23c2147486085211046384c25096e1104207b47fd959121795b86a898824a8d720548698e5b21364f74a35955310462094b708d0d101a384c9ee87292a2620840f6933506ea453464893ff272a054440992cd21893246686880d1c26530c2488c91218951aea3593e91026513c85a8ec510415ab6b568e17272a204a869c8151cb646f4869909b2b02205c96c933921c634542da94c309224d6cab9906520d5560684d95812b42396c8de90d327ba56c44178f471dbe208c9d48521291e20848ce93f11d824f3c35988251d8e1d4c829519d9e1e4672a47d09b2b0256847a393a90a42396c8de95b1105e523c86988251ffa50bc2a992549ffb2094b408ffca753396c8de95b1105e2034a61849109161444a248fab10413d1e72d91bd2b6220bc84d95812b4220342918ff1298612447a39449104250bc41255a19a1a127c29155819cb646f4869909b27ba560478792d9102e56c4a478825105e56849d491e72402154c94393f729ce127c2928ffd0e764bec3c99052a9cf46f4ad8882f1c6a2094409880d01d25124a178820a893204c85a9448ab03396c8de90d321364f74ac0882f2b42345440b948f23ce48042a98c5f29ce3e7ca328cdf299e46cc40991ab07720f2441093cf1d8e48b482951b3a36634e2a32cf3d28ca3cbc3f08524a3674f749f44d39a7ba426c72d91bd21a6560441795a11a2a205ca4791e70aa63e7c69c91b319022094b4491df101a03a4a178821279e42d48f856899e7a5194b4485249f3f396c28a84a1104a3e7c83290949a2b152c87191e7092254044095581a37a434cad89581102e152c87191e70a26345466f55a19cb6568475b8f3d19be144c9c591f6a5b33c3c96c53a99cb63c3c96c8815102e523c69c4eb79d6e1ef4811509ba1363c3c9d490051cb62094417853b10263f5ca8086f10dd21d7c7ce8d711aea20549d294daa753433c84d8f0f27ba46f49d48eb725b2205c8be90231e7a337c8fb850927154ea686791bd21a6426c5408f0f1c6a4b644098fb1102e2a6ca808f792b624ea44178825111a2f3c7ce942f217a4c8c32087591876405caf386b1202225ac92f509b904a426c96c853b1026540486793991cb646f486993dd102e56c441793f12752205c7ce942f0eb2208485a9094a137433c9cc8e5b237a434c9ee95a12136205466f850921c6205cad8948f105e) (ReplayFast.packedGroup 4 0x2b048a38a9b1ec2208cb5b95712a955ade25085012d6d596e7879047257a169c40a85552ba2433c27092d9102e43a4ad8882f104a596c7f891f7101a384c2828f3d21be3eac41055d19e1e411c95e90e925b2205cad8882f102a2094b2d880d2ba215542d38ff123ee384c79e90df105e2094a178820aba33c3c82390e91c6a2094b2d880d257a138496c88172b6220bc40a919f2ba2128427d850128925adc41050e9a08e3c3c95e850321d2467a823ce35104a3c3c9ee90471f6240141bc882f23d23f5c41086f10dd23bac84d8ead2212454271acf0f1c69437e9ee90df1f3956c67878e351e1e396cad888132a0a2094b2d92bd237a4b6440a8f7927ba554c4118e6d2a4a467a736ce6d0b521ca485e52bda1364af487188231dbe532c29250e3902a4af48718817153651ac61d90d31cb6426c9bd8dfb14424f74b3f93c91e1e2a047bc8e35233e20944098a072a024e5495b8a372b421484b1989f729622d8450792f12c1e39b441795e72a9a40a461d93dd1cb63de44098e6d105e54045608a9b15024dec6fd8a071ce657e45488f132d3a4e5451b8a2d1ebe2a347a8961d228e3d848a9880d102e42d479b96811ad55536406803d2d02208285ad0b52d022082814d50115822a6c6fd9395146e205c95b89f7141e4bc4b078e5b27ba)) (q (ReplayFast.packedGroup 3 0x54e47ce8cdf28421d6c88492cb0a42530cb71511da08e5b2488e8fb0a08f411c72d95531dbe4f744118ec11c26204c95e91f70b4e368aaa9ce5b208e4f74aa98cdf1d82208a709d0471c2632a472d8cab278e2084aa9882305164f7479795131049384e8238e5b27ba554c4118ec119be384c8fb955319f2411c72d950127ba4af427f85a70b62518440a919f104a532464f5461a8c250843594cf99cb6411c67c92bd0a0e337a823d0471e1e4af4b2d919f09fe55a47878e351026411c95e88152cb6467c27f95d1219e13848748a8126f637ec5038e7328aa57e454892d9102e4adc4fb8a0f145e5274ad8882f2a02) (q (ReplayFast.packedGroup 2 0x3bbc40c95011026481c9ee93e91029481e77788192a02481c4094eef9dde2084823911d102a5b247eb511d8df22092777c8151dde44744064eefa08e2054b648eeea23b411c9ee96c9223a4014a888825105e208c7648fd703da51a48c18f071e121bc437c88132abe1e14a80901b22265b3c7758d091ae2) (ReplayFast.packedGroup 0 0x203c40a8eef105a55543be8e0c9ddf)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000201000000110020010010000000010001000000001110000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000201000000110020010010000000010001000000001110000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000201000000110020010010000000010001000000001110000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 52, 56, 60, 96, 112, 148, 160, 173, 184, 188, 216, 225, 256] 0x10000000201000000110020010010000000010001000000001110000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
